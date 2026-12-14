package jvm2lean;

import java.lang.classfile.CodeElement;
import java.lang.classfile.CodeModel;
import java.lang.classfile.Instruction;
import java.lang.classfile.Label;
import java.lang.classfile.Opcode;
import java.lang.classfile.TypeKind;
import java.lang.classfile.attribute.CodeAttribute;
import java.lang.classfile.constantpool.ClassEntry;
import java.lang.classfile.instruction.ArrayLoadInstruction;
import java.lang.classfile.instruction.ArrayStoreInstruction;
import java.lang.classfile.instruction.BranchInstruction;
import java.lang.classfile.instruction.ConstantInstruction;
import java.lang.classfile.instruction.ConvertInstruction;
import java.lang.classfile.instruction.ExceptionCatch;
import java.lang.classfile.instruction.FieldInstruction;
import java.lang.classfile.instruction.IncrementInstruction;
import java.lang.classfile.instruction.InvokeDynamicInstruction;
import java.lang.classfile.instruction.InvokeInstruction;
import java.lang.classfile.instruction.LabelTarget;
import java.lang.classfile.instruction.LineNumber;
import java.lang.classfile.instruction.LoadInstruction;
import java.lang.classfile.instruction.LocalVariable;
import java.lang.classfile.instruction.LookupSwitchInstruction;
import java.lang.classfile.instruction.MonitorInstruction;
import java.lang.classfile.instruction.NewMultiArrayInstruction;
import java.lang.classfile.instruction.NewObjectInstruction;
import java.lang.classfile.instruction.NewPrimitiveArrayInstruction;
import java.lang.classfile.instruction.NewReferenceArrayInstruction;
import java.lang.classfile.instruction.NopInstruction;
import java.lang.classfile.instruction.OperatorInstruction;
import java.lang.classfile.instruction.ReturnInstruction;
import java.lang.classfile.instruction.StackInstruction;
import java.lang.classfile.instruction.StoreInstruction;
import java.lang.classfile.instruction.SwitchCase;
import java.lang.classfile.instruction.TableSwitchInstruction;
import java.lang.classfile.instruction.ThrowInstruction;
import java.lang.classfile.instruction.TypeCheckInstruction;
import java.lang.constant.ClassDesc;
import java.lang.constant.ConstantDesc;
import java.lang.constant.MethodTypeDesc;
import java.lang.reflect.AccessFlag;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;

import jvm2lean.Classes.ClassInfo;
import jvm2lean.Classes.FieldInfo;
import jvm2lean.Classes.MethodInfo;
import jvm2lean.Ir.Ins;
import jvm2lean.Ir.MethodIr;
import jvm2lean.Ir.Op;

/**
 * Class files to IR.
 *
 * <p>Policy: an instruction is transcribed to a modelled {@code Instr} only if the Lean
 * model gives it exactly the JVMS meaning; anything else becomes {@code unsupported}
 * with a reason, so that execution reaching it is reported as unverified instead of
 * being approximated.
 *
 * <p>The program is closed under what its methods can reach: callees named by
 * {@code invokestatic}/{@code invokespecial}; for {@code invokevirtual}/{@code invokeinterface}
 * the methods selected for every class that some transcribed code instantiates; static
 * initialisers of the classes whose initialisation can be triggered.  JDK and library
 * methods are taken from their own class files.
 */
public final class Transcriber {

    /** Native methods implemented by {@code JVM.nativeCall} in the Lean model (same keys). */
    public static final Set<String> MODELED_NATIVES = Set.of(
        "java/lang/Float.floatToRawIntBits:(F)I", "java/lang/Float.intBitsToFloat:(I)F",
        "java/lang/Double.doubleToRawLongBits:(D)J", "java/lang/Double.longBitsToDouble:(J)D",
        "java/lang/Throwable.fillInStackTrace:(I)Ljava/lang/Throwable;",
        "java/lang/Shutdown.halt0:(I)V", "java/lang/Shutdown.beforeHalt:()V",
        "java/lang/ProcessHandleImpl.parent0:(JJ)J", "java/io/Console.istty:()Z",
        "java/lang/ProcessImpl.forkAndExec:(I[B[B[BI[BI[B[IZ)I", "java/lang/ProcessHandleImpl.waitForProcessExit0:(JZ)I",
        "java/lang/ProcessHandleImpl.destroy0:(JJZ)Z",
        // sockets (JVM/Native.lean: netCall; JVM/Threads.lean for those that may wait)
        "sun/nio/ch/Net.socket0:(ZZZZ)I", "sun/nio/ch/Net.bind0:(Ljava/io/FileDescriptor;ZZLjava/net/InetAddress;I)V",
        "sun/nio/ch/Net.listen:(Ljava/io/FileDescriptor;I)V", "sun/nio/ch/Net.connect0:(ZLjava/io/FileDescriptor;Ljava/net/InetAddress;I)I",
        "sun/nio/ch/Net.shutdown:(Ljava/io/FileDescriptor;I)V", "sun/nio/ch/Net.localPort:(Ljava/io/FileDescriptor;)I",
        "sun/nio/ch/Net.remotePort:(Ljava/io/FileDescriptor;)I", "sun/nio/ch/Net.setIntOption0:(Ljava/io/FileDescriptor;ZIIIZ)V",
        "sun/nio/ch/Net.getIntOption0:(Ljava/io/FileDescriptor;ZII)I", "sun/nio/ch/Net.pollConnect:(Ljava/io/FileDescriptor;J)Z",
        "sun/nio/ch/Net.available:(Ljava/io/FileDescriptor;)I", "sun/nio/ch/Net.poll:(Ljava/io/FileDescriptor;IJ)I",
        "sun/nio/ch/Net.sendOOB:(Ljava/io/FileDescriptor;B)I",
        "sun/nio/ch/SocketDispatcher.read0:(Ljava/io/FileDescriptor;JI)I", "sun/nio/ch/SocketDispatcher.write0:(Ljava/io/FileDescriptor;JI)I",
        "sun/nio/ch/UnixDispatcher.close0:(Ljava/io/FileDescriptor;)V", "sun/nio/ch/UnixDispatcher.preClose0:(Ljava/io/FileDescriptor;)V",
        "sun/nio/ch/IOUtil.makePipe:(Z)J", "sun/nio/ch/IOUtil.write1:(IB)I", "sun/nio/ch/IOUtil.drain:(I)Z", "sun/nio/ch/IOUtil.drain1:(I)I",
        "sun/nio/ch/PollSelectorImpl.poll:(JII)I",
        "sun/nio/ch/KQueue.keventSize:()I", "sun/nio/ch/KQueue.identOffset:()I", "sun/nio/ch/KQueue.filterOffset:()I",
        "sun/nio/ch/KQueue.flagsOffset:()I", "sun/nio/ch/KQueue.create:()I", "sun/nio/ch/KQueue.register:(IIII)I",
        "sun/nio/ch/KQueue.poll:(IJIJ)I", "sun/nio/ch/UnixAsynchronousSocketChannelImpl.checkConnect:(I)V",
        "java/net/Inet4AddressImpl.isReachable0:([BI[BI)Z", "java/net/Inet6AddressImpl.isReachable0:([BII[BII)Z",
        "sun/nio/ch/SocketDispatcher.readv0:(Ljava/io/FileDescriptor;JI)J", "sun/nio/ch/SocketDispatcher.writev0:(Ljava/io/FileDescriptor;JI)J",
        // datagram sockets
        "sun/nio/ch/NativeSocketAddress.AFINET:()I", "sun/nio/ch/NativeSocketAddress.AFINET6:()I",
        "sun/nio/ch/NativeSocketAddress.sizeofSockAddr4:()I", "sun/nio/ch/NativeSocketAddress.sizeofSockAddr6:()I",
        "sun/nio/ch/NativeSocketAddress.sizeofFamily:()I", "sun/nio/ch/NativeSocketAddress.offsetFamily:()I",
        "sun/nio/ch/NativeSocketAddress.offsetSin4Port:()I", "sun/nio/ch/NativeSocketAddress.offsetSin4Addr:()I",
        "sun/nio/ch/NativeSocketAddress.offsetSin6Port:()I", "sun/nio/ch/NativeSocketAddress.offsetSin6Addr:()I",
        "sun/nio/ch/NativeSocketAddress.offsetSin6ScopeId:()I", "sun/nio/ch/NativeSocketAddress.offsetSin6FlowInfo:()I",
        "sun/nio/ch/DatagramChannelImpl.send0:(Ljava/io/FileDescriptor;JIJI)I",
        "sun/nio/ch/DatagramChannelImpl.receive0:(Ljava/io/FileDescriptor;JIJZ)I",
        "sun/nio/ch/DatagramChannelImpl.disconnect0:(Ljava/io/FileDescriptor;Z)V",
        "sun/nio/ch/DatagramDispatcher.read0:(Ljava/io/FileDescriptor;JI)I", "sun/nio/ch/DatagramDispatcher.readv0:(Ljava/io/FileDescriptor;JI)J",
        "sun/nio/ch/DatagramDispatcher.write0:(Ljava/io/FileDescriptor;JI)I", "sun/nio/ch/DatagramDispatcher.writev0:(Ljava/io/FileDescriptor;JI)J",
        "sun/nio/ch/DatagramDispatcher.dup0:(Ljava/io/FileDescriptor;Ljava/io/FileDescriptor;)V",
        "sun/nio/ch/Net.joinOrDrop4:(ZLjava/io/FileDescriptor;III)I", "sun/nio/ch/Net.blockOrUnblock4:(ZLjava/io/FileDescriptor;III)I",
        "sun/nio/ch/Net.joinOrDrop6:(ZLjava/io/FileDescriptor;[BI[B)I", "sun/nio/ch/Net.blockOrUnblock6:(ZLjava/io/FileDescriptor;[BI[B)I",
        "sun/nio/ch/Net.setInterface4:(Ljava/io/FileDescriptor;I)V", "sun/nio/ch/Net.getInterface4:(Ljava/io/FileDescriptor;)I",
        "sun/nio/ch/Net.setInterface6:(Ljava/io/FileDescriptor;I)V", "sun/nio/ch/Net.getInterface6:(Ljava/io/FileDescriptor;)I",
        "jdk/net/MacOSXSocketOptions.setIpDontFragment0:(IZZ)V", "jdk/net/MacOSXSocketOptions.getIpDontFragment0:(IZ)Z",
        "jdk/net/LinuxSocketOptions.setIpDontFragment0:(IZZ)V", "jdk/net/LinuxSocketOptions.getIpDontFragment0:(IZ)Z",
        "sun/nio/ch/Net.pollinValue:()S", "sun/nio/ch/Net.polloutValue:()S", "sun/nio/ch/Net.pollerrValue:()S",
        "sun/nio/ch/Net.pollhupValue:()S", "sun/nio/ch/Net.pollnvalValue:()S", "sun/nio/ch/Net.pollconnValue:()S",
        "sun/nio/ch/Net.isIPv6Available0:()Z", "sun/nio/ch/Net.isReusePortAvailable0:()Z", "sun/nio/ch/Net.isExclusiveBindAvailable:()I",
        "sun/nio/ch/Net.shouldShutdownWriteBeforeClose0:()Z", "sun/nio/ch/Net.shouldSetBothIPv4AndIPv6Options0:()Z",
        "sun/nio/ch/Net.canIPv6SocketJoinIPv4Group0:()Z", "sun/nio/ch/Net.canJoin6WithIPv4Group0:()Z",
        "sun/nio/ch/Net.canUseIPv6OptionsWithIPv4LocalAddress0:()Z",
        "jdk/internal/loader/NativeLibraries.findBuiltinLib:(Ljava/lang/String;)Ljava/lang/String;",
        "jdk/internal/loader/NativeLibraries.load:(Ljdk/internal/loader/NativeLibraries$NativeLibraryImpl;Ljava/lang/String;ZZ)Z",
        "jdk/net/MacOSXSocketOptions.keepAliveOptionsSupported0:()Z", "jdk/net/MacOSXSocketOptions.ipDontFragmentSupported0:()Z",
        "jdk/net/LinuxSocketOptions.keepAliveOptionsSupported0:()Z", "jdk/net/LinuxSocketOptions.quickAckSupported0:()Z",
        "jdk/net/LinuxSocketOptions.incomingNapiIdSupported0:()Z",
        "java/net/NetworkInterface.boundInetAddress0:(Ljava/net/InetAddress;)Z", "java/net/NetworkInterface.isUp0:(Ljava/lang/String;I)Z",
        "java/net/NetworkInterface.isLoopback0:(Ljava/lang/String;I)Z", "java/net/NetworkInterface.supportsMulticast0:(Ljava/lang/String;I)Z",
        "java/net/NetworkInterface.isP2P0:(Ljava/lang/String;I)Z",
        "java/net/NetworkInterface.getMTU0:(Ljava/lang/String;I)I", "java/net/NetworkInterface.getMacAddr0:([BLjava/lang/String;I)[B",
        "jdk/net/MacOSXSocketOptions.setTcpKeepAliveTime0:(II)V", "jdk/net/MacOSXSocketOptions.setTcpKeepAliveIntvl0:(II)V",
        "jdk/net/MacOSXSocketOptions.setTcpKeepAliveProbes0:(II)V", "jdk/net/MacOSXSocketOptions.getTcpKeepAliveTime0:(I)I",
        "jdk/net/MacOSXSocketOptions.getTcpKeepAliveIntvl0:(I)I", "jdk/net/MacOSXSocketOptions.getTcpKeepAliveProbes0:(I)I",
        "sun/net/PortConfig.getLower0:()I", "sun/net/PortConfig.getUpper0:()I",
        "jdk/internal/misc/ScopedMemoryAccess.closeScope0:(Ljdk/internal/foreign/MemorySessionImpl;Ljdk/internal/misc/ScopedMemoryAccess$ScopedAccessError;)V", "jdk/internal/misc/Unsafe.getLoadAverage0:([DI)I",
        "sun/nio/ch/UnixFileDispatcherImpl.writev0:(Ljava/io/FileDescriptor;JI)J", "sun/nio/ch/UnixFileDispatcherImpl.readv0:(Ljava/io/FileDescriptor;JI)J",
        "sun/nio/fs/UnixNativeDispatcher.getpwnam0:(J)I", "sun/nio/fs/UnixNativeDispatcher.getgrnam0:(J)I",
        "sun/nio/ch/InheritedChannel.open0:(Ljava/lang/String;I)I", "sun/nio/ch/InheritedChannel.dup:(I)I",
        "sun/nio/ch/InheritedChannel.soType0:(I)I", "sun/nio/ch/InheritedChannel.close0:(I)V",
        "java/net/Inet6AddressImpl.getLocalHostName:()Ljava/lang/String;", "java/net/Inet4AddressImpl.getLocalHostName:()Ljava/lang/String;",
        "java/net/Inet6AddressImpl.getHostByAddr:([B)Ljava/lang/String;", "java/net/Inet4AddressImpl.getHostByAddr:([B)Ljava/lang/String;",
        "java/lang/StackTraceElement.initStackTraceElements:([Ljava/lang/StackTraceElement;Ljava/lang/Object;I)V",
        "java/lang/Object.getClass:()Ljava/lang/Class;", "java/lang/Object.clone:()Ljava/lang/Object;",
        "java/lang/Class.getPrimitiveClass:(Ljava/lang/String;)Ljava/lang/Class;",
        "java/lang/Class.isHidden:()Z", "java/lang/Class.getSuperclass:()Ljava/lang/Class;",
        "java/lang/Class.isInstance:(Ljava/lang/Object;)Z", "java/lang/Class.isAssignableFrom:(Ljava/lang/Class;)Z",
        "java/lang/reflect/Array.newArray:(Ljava/lang/Class;I)Ljava/lang/Object;",
        "java/lang/reflect/Array.multiNewArray:(Ljava/lang/Class;[I)Ljava/lang/Object;",
        "java/lang/NullPointerException.getExtendedNPEMessage:()Ljava/lang/String;",
        "java/io/ObjectStreamClass.hasStaticInitializer:(Ljava/lang/Class;)Z",
        "java/lang/StackStreamFactory.checkStackWalkModes:()Z",
        "java/lang/ref/Finalizer.isFinalizationEnabled:()Z",
        "java/lang/ref/Finalizer.reportComplete:(Ljava/lang/Object;)V",
        "java/net/InetAddress.isIPv4Available:()Z", "java/net/InetAddress.isIPv6Supported:()Z",
        "jdk/internal/loader/BootLoader.getSystemPackageLocation:(Ljava/lang/String;)Ljava/lang/String;",
        "java/lang/StackTraceElement.initStackTraceElement:(Ljava/lang/StackTraceElement;Ljava/lang/StackFrameInfo;)V",
        "java/lang/StackStreamFactory$AbstractStackWalker.callStackWalk:(IILjdk/internal/vm/ContinuationScope;Ljdk/internal/vm/Continuation;II[Ljava/lang/Object;)Ljava/lang/Object;",
        "java/lang/StackStreamFactory$AbstractStackWalker.fetchStackFrames:(IJIII[Ljava/lang/Object;)I",
        "jdk/internal/misc/VM.latestUserDefinedLoader0:()Ljava/lang/ClassLoader;",
        "java/lang/System.mapLibraryName:(Ljava/lang/String;)Ljava/lang/String;",
        "java/lang/ClassLoader.defineClass1:(Ljava/lang/ClassLoader;Ljava/lang/String;[BIILjava/security/ProtectionDomain;Ljava/lang/String;)Ljava/lang/Class;",
        "java/lang/reflect/Array.getLength:(Ljava/lang/Object;)I",
        "java/lang/reflect/Array.get:(Ljava/lang/Object;I)Ljava/lang/Object;",
        "java/lang/reflect/Array.getBoolean:(Ljava/lang/Object;I)Z", "java/lang/reflect/Array.getByte:(Ljava/lang/Object;I)B",
        "java/lang/reflect/Array.getChar:(Ljava/lang/Object;I)C", "java/lang/reflect/Array.getShort:(Ljava/lang/Object;I)S",
        "java/lang/reflect/Array.getInt:(Ljava/lang/Object;I)I", "java/lang/reflect/Array.getLong:(Ljava/lang/Object;I)J",
        "java/lang/reflect/Array.getFloat:(Ljava/lang/Object;I)F", "java/lang/reflect/Array.getDouble:(Ljava/lang/Object;I)D",
        "java/lang/reflect/Array.set:(Ljava/lang/Object;ILjava/lang/Object;)V",
        "java/lang/reflect/Array.setBoolean:(Ljava/lang/Object;IZ)V", "java/lang/reflect/Array.setByte:(Ljava/lang/Object;IB)V",
        "java/lang/reflect/Array.setChar:(Ljava/lang/Object;IC)V", "java/lang/reflect/Array.setShort:(Ljava/lang/Object;IS)V",
        "java/lang/reflect/Array.setInt:(Ljava/lang/Object;II)V", "java/lang/reflect/Array.setLong:(Ljava/lang/Object;IJ)V",
        "java/lang/reflect/Array.setFloat:(Ljava/lang/Object;IF)V", "java/lang/reflect/Array.setDouble:(Ljava/lang/Object;ID)V",
        "java/lang/Class.getInterfaces0:()[Ljava/lang/Class;", "java/lang/Class.isRecord0:()Z",
        "java/lang/Class.getRawAnnotations:()[B", "java/lang/Class.getRawTypeAnnotations:()[B",
        "java/lang/reflect/Field.getTypeAnnotationBytes0:()[B", "java/lang/reflect/Executable.getTypeAnnotationBytes0:()[B",
        "java/lang/reflect/Executable.getParameters0:()[Ljava/lang/reflect/Parameter;",
        "java/lang/Class.getConstantPool:()Ljdk/internal/reflect/ConstantPool;",
        "jdk/internal/reflect/ConstantPool.getUTF8At0:(Ljava/lang/Object;I)Ljava/lang/String;",
        "jdk/internal/reflect/ConstantPool.getIntAt0:(Ljava/lang/Object;I)I",
        "jdk/internal/reflect/ConstantPool.getLongAt0:(Ljava/lang/Object;I)J",
        "jdk/internal/reflect/ConstantPool.getFloatAt0:(Ljava/lang/Object;I)F",
        "jdk/internal/reflect/ConstantPool.getDoubleAt0:(Ljava/lang/Object;I)D",
        "java/lang/Class.getRecordComponents0:()[Ljava/lang/reflect/RecordComponent;",
        "java/lang/Class.getPermittedSubclasses0:()[Ljava/lang/Class;",
        "java/lang/Class.getNestHost0:()Ljava/lang/Class;", "java/lang/Class.getNestMembers0:()[Ljava/lang/Class;",
        "java/lang/Class.getDeclaredClasses0:()[Ljava/lang/Class;", "java/lang/Class.getGenericSignature0:()Ljava/lang/String;",
        "java/lang/Class.getClassFileVersion0:()I", "java/lang/Class.getClassAccessFlagsRaw0:()I",
        "java/lang/String.intern:()Ljava/lang/String;",
        "java/lang/StringUTF16.isBigEndian:()Z",
        "java/lang/Thread.currentThread:()Ljava/lang/Thread;",
        "java/lang/Thread.currentCarrierThread:()Ljava/lang/Thread;",
        "java/lang/Thread.getNextThreadIdOffset:()J", "java/lang/Thread.start0:()V", "java/lang/Thread.yield0:()V",
        "java/lang/Thread.getStackTrace0:()Ljava/lang/Object;",
        "jdk/internal/vm/ContinuationSupport.isSupported0:()Z",
        "jdk/internal/vm/ForeignLinkerSupport.isSupported0:()Z",
        "jdk/internal/reflect/Reflection.getCallerClass:()Ljava/lang/Class;",
        "jdk/internal/vm/vector/VectorSupport.registerNatives:()I",
        "jdk/internal/vm/vector/VectorSupport.getMaxLaneCount:(Ljava/lang/Class;)I",
        "jdk/internal/vm/vector/VectorSupport.getCPUFeatures:()Ljava/lang/String;",
        "java/lang/Thread.sleepNanos0:(J)V", "java/lang/Thread.interrupt0:()V", "java/lang/Object.wait0:(J)V",
        "jdk/internal/misc/Unsafe.park:(ZJ)V", "jdk/internal/misc/Unsafe.unpark:(Ljava/lang/Object;)V",
        "java/lang/Thread.scopedValueCache:()[Ljava/lang/Object;", "java/lang/Thread.setScopedValueCache:([Ljava/lang/Object;)V",
        "jdk/internal/misc/CDS.initializeFromArchive:(Ljava/lang/Class;)V", "jdk/internal/misc/CDS.getCDSConfigStatus:()I",
        "jdk/internal/misc/CDS.getRandomSeedForDumping:()J",
        "java/lang/System.arraycopy:(Ljava/lang/Object;ILjava/lang/Object;II)V",
        "java/lang/Class.initClassName:()Ljava/lang/String;",
        "java/lang/Class.getDeclaredFields0:(Z)[Ljava/lang/reflect/Field;",
        "jdk/internal/reflect/Reflection.getClassAccessFlags:(Ljava/lang/Class;)I",
        "java/lang/Module.defineModule0:(Ljava/lang/Module;ZLjava/lang/String;Ljava/lang/String;[Ljava/lang/Object;)V",
        "java/io/UnixFileSystem.canonicalize0:(Ljava/lang/String;)Ljava/lang/String;",
        "java/io/FileInputStream.open0:(Ljava/lang/String;)V", "java/io/FileInputStream.readBytes:([BII)I",
        "java/io/FileInputStream.read0:()I", "java/io/FileInputStream.available0:()I",
        "java/io/FileDescriptor.close0:()V",
        "java/lang/ClassLoader.findLoadedClass0:(Ljava/lang/String;)Ljava/lang/Class;",
        "java/lang/ClassLoader.findBootstrapClass:(Ljava/lang/String;)Ljava/lang/Class;",
        "java/io/UnixFileSystem.getBooleanAttributes0:(Ljava/io/File;)I",
        "java/lang/Runtime.gc:()V", "java/lang/ProcessEnvironment.environ:()[[B", "sun/rmi/transport/GC.maxObjectInspectionAge:()J",
        "sun/management/ThreadImpl.getThreadInfo1:([JI[Ljava/lang/management/ThreadInfo;)V",
        "sun/management/ThreadImpl.getThreads:()[Ljava/lang/Thread;",
        "sun/management/ThreadImpl.dumpThreads0:([JZZI)[Ljava/lang/management/ThreadInfo;",
        "sun/management/ThreadImpl.findMonitorDeadlockedThreads0:()[Ljava/lang/Thread;",
        "sun/management/ThreadImpl.findDeadlockedThreads0:()[Ljava/lang/Thread;",
        "sun/management/ThreadImpl.getThreadTotalCpuTime0:(J)J", "sun/management/ThreadImpl.getThreadUserCpuTime0:(J)J",
        "sun/management/ThreadImpl.getThreadAllocatedMemory0:(J)J", "sun/management/ThreadImpl.getThreadTotalCpuTime1:([J[J)V",
        "sun/management/ThreadImpl.getThreadUserCpuTime1:([J[J)V", "sun/management/ThreadImpl.getThreadAllocatedMemory1:([J[J)V",
        "sun/management/ThreadImpl.getTotalThreadAllocatedMemory:()J", "sun/management/ThreadImpl.setThreadCpuTimeEnabled0:(Z)V",
        "sun/management/ThreadImpl.setThreadAllocatedMemoryEnabled0:(Z)V",
        "sun/management/ThreadImpl.setThreadContentionMonitoringEnabled0:(Z)V",
        "sun/management/ThreadImpl.resetPeakThreadCount0:()V", "sun/management/ThreadImpl.resetContentionTimes0:(J)V",
        "java/util/TimeZone.getSystemTimeZoneID:(Ljava/lang/String;)Ljava/lang/String;",
        "java/util/TimeZone.getSystemGMTOffsetID:()Ljava/lang/String;", "jdk/internal/misc/VM.getNanoTimeAdjustment:(J)J",
        "java/lang/ProcessHandleImpl.getCurrentPid0:()J", "java/lang/ProcessHandleImpl.isAlive0:(J)J",
        "java/util/zip/CRC32.update:(II)I", "java/util/zip/CRC32.updateBytes0:(I[BII)I", "java/util/zip/CRC32.updateByteBuffer0:(IJII)I",
        "java/util/zip/Adler32.update:(II)I", "java/util/zip/Adler32.updateBytes:(I[BII)I", "java/util/zip/Adler32.updateByteBuffer:(IJII)I",
        // java.nio.file on Unix (JVM/Native.lean: nioCall)
        "sun/nio/fs/BsdFileSystem.directCopy0:(IIJ)I", "sun/nio/fs/LinuxFileSystem.directCopy0:(IIJ)I",
        "sun/nio/fs/LinuxNativeDispatcher.posix_fadvise:(IJJI)I", "sun/nio/fs/LinuxNativeDispatcher.init:()V",
        "sun/nio/fs/UnixNativeDispatcher.init:()I", "sun/nio/fs/UnixNativeDispatcher.fchmodatNoFollowSupported0:()Z",
        "sun/nio/fs/UnixNativeDispatcher.getcwd:()[B", "sun/nio/fs/UnixNativeDispatcher.strerror:(I)[B",
        "sun/nio/fs/UnixNativeDispatcher.stat0:(JLsun/nio/fs/UnixFileAttributes;)I", "sun/nio/fs/UnixNativeDispatcher.lstat0:(JLsun/nio/fs/UnixFileAttributes;)V",
        "sun/nio/fs/UnixNativeDispatcher.fstat0:(ILsun/nio/fs/UnixFileAttributes;)V", "sun/nio/fs/UnixNativeDispatcher.access0:(JI)I",
        "sun/nio/fs/UnixNativeDispatcher.chmod0:(JI)V",
        "sun/nio/fs/UnixNativeDispatcher.open0:(JII)I", "sun/nio/fs/UnixNativeDispatcher.close0:(I)V",
        "sun/nio/ch/UnixFileDispatcherImpl.closeIntFD:(I)V", "sun/nio/fs/UnixNativeDispatcher.dup:(I)I",
        "sun/nio/fs/UnixNativeDispatcher.mkdir0:(JI)V", "sun/nio/fs/UnixNativeDispatcher.rmdir0:(J)V",
        "sun/nio/fs/UnixNativeDispatcher.unlink0:(J)V", "sun/nio/fs/UnixNativeDispatcher.rename0:(JJ)V",
        // through a directory that is open (`openat` and its like; `Files.newDirectoryStream` gives a SecureDirectoryStream)
        "sun/nio/fs/UnixNativeDispatcher.openat0:(IJII)I", "sun/nio/fs/UnixNativeDispatcher.fdopendir:(I)J",
        "sun/nio/fs/UnixNativeDispatcher.fstatat0:(IJILsun/nio/fs/UnixFileAttributes;)V",
        "sun/nio/fs/UnixNativeDispatcher.unlinkat0:(IJI)V", "sun/nio/fs/UnixNativeDispatcher.renameat0:(IJIJ)V",
        "sun/nio/fs/UnixNativeDispatcher.fchmod0:(II)V", "sun/nio/fs/UnixNativeDispatcher.fchmodat0:(IJII)V",
        "sun/nio/fs/BsdNativeDispatcher.fsetattrlist0:(IIJJJJ)V",
        "sun/nio/fs/UnixNativeDispatcher.symlink0:(JJ)V", "sun/nio/fs/UnixNativeDispatcher.readlink0:(J)[B",
        "sun/nio/ch/UnixDomainSockets.init:()Z", "sun/nio/ch/UnixDomainSockets.socket0:()I",
        "sun/nio/ch/UnixDomainSockets.bind0:(Ljava/io/FileDescriptor;[B)V", "sun/nio/ch/UnixDomainSockets.connect0:(Ljava/io/FileDescriptor;[B)I",
        "sun/nio/ch/UnixDomainSockets.localAddress0:(Ljava/io/FileDescriptor;)[B",
        "sun/nio/fs/UnixNativeDispatcher.chown0:(JII)V", "sun/nio/fs/UnixNativeDispatcher.lchown0:(JII)V",
        "sun/nio/fs/UnixNativeDispatcher.fchown0:(III)V",
        "sun/nio/fs/UnixNativeDispatcher.link0:(JJ)V", "sun/nio/fs/UnixNativeDispatcher.futimens0:(IJJ)V",
        "sun/nio/fs/UnixNativeDispatcher.utimensat0:(IJJJI)V", "sun/nio/fs/UnixNativeDispatcher.fsetxattr0:(IJJI)V",
        "sun/nio/fs/UnixNativeDispatcher.fgetxattr0:(IJJI)I", "sun/nio/fs/UnixNativeDispatcher.fremovexattr0:(IJ)V",
        "sun/nio/fs/UnixNativeDispatcher.flistxattr:(IJI)I",
        "sun/nio/ch/UnixFileDispatcherImpl.lock0:(Ljava/io/FileDescriptor;ZJJZ)I",
        "sun/nio/ch/UnixFileDispatcherImpl.release0:(Ljava/io/FileDescriptor;JJ)V",
        "java/lang/ProcessHandleImpl$Info.info0:(J)V", "java/lang/Thread.getThreads:()[Ljava/lang/Thread;",
        "java/lang/ProcessHandleImpl.getProcessPids0:(J[J[J[J)I", "sun/awt/PlatformGraphicsInfo.isInAquaSession:()Z",
        "sun/nio/fs/BsdNativeDispatcher.getmntonname0:(J)[B", "sun/nio/fs/BsdNativeDispatcher.getfsstat:()J",
        "sun/nio/fs/BsdNativeDispatcher.fsstatEntry:(JLsun/nio/fs/UnixMountEntry;)I", "sun/nio/fs/BsdNativeDispatcher.endfsstat:(J)V",
        "sun/nio/fs/UnixNativeDispatcher.statvfs0:(JLsun/nio/fs/UnixFileStoreAttributes;)V",
        "sun/nio/fs/UnixNativeDispatcher.getpwuid:(I)[B", "sun/nio/fs/UnixNativeDispatcher.getgrgid:(I)[B",
        "sun/nio/fs/UTIFileTypeDetector.probe0:(Ljava/lang/String;)Ljava/lang/String;",
        "java/lang/Thread.dumpThreads:([Ljava/lang/Thread;)[[Ljava/lang/StackTraceElement;",
        "sun/nio/fs/UnixNativeDispatcher.realpath0:(J)[B", "sun/nio/fs/UnixNativeDispatcher.opendir0:(J)J",
        "sun/nio/fs/UnixNativeDispatcher.readdir0:(J)[B", "sun/nio/fs/UnixNativeDispatcher.closedir:(J)V",
        "sun/nio/fs/UnixFileSystem.bufferedCopy0:(IIJIJ)V", "sun/nio/fs/BsdNativeDispatcher.clonefile0:(JJI)I",
        "sun/nio/ch/IOUtil.fdVal:(Ljava/io/FileDescriptor;)I", "sun/nio/ch/IOUtil.setfdVal:(Ljava/io/FileDescriptor;I)V",
        "sun/nio/ch/IOUtil.iovMax:()I", "sun/nio/ch/IOUtil.writevMax:()J",
        "sun/nio/ch/IOUtil.fdLimit:()I", "sun/nio/ch/IOUtil.configureBlocking:(Ljava/io/FileDescriptor;Z)V",
        "sun/nio/ch/NativeThread.init:()V", "sun/nio/ch/NativeThread.supportPendingSignals0:()Z",
        "sun/nio/ch/NativeThread.current0:()J", "sun/nio/ch/NativeThread.signal0:(J)V",
        "sun/nio/ch/UnixFileDispatcherImpl.allocationGranularity0:()J", "sun/nio/ch/UnixFileDispatcherImpl.isOther0:(Ljava/io/FileDescriptor;)Z",
        "sun/nio/ch/UnixFileDispatcherImpl.force0:(Ljava/io/FileDescriptor;Z)I", "sun/nio/ch/FileDispatcherImpl.force0:(Ljava/io/FileDescriptor;Z)I",
        "sun/nio/ch/UnixFileDispatcherImpl.map0:(Ljava/io/FileDescriptor;IJJZ)J", "sun/nio/ch/UnixFileDispatcherImpl.unmap0:(JJ)I",
        "java/nio/MappedMemoryUtils.force0:(Ljava/io/FileDescriptor;JJ)V", "java/nio/MappedMemoryUtils.load0:(JJ)V",
        "java/nio/MappedMemoryUtils.unload0:(JJ)V", "java/nio/MappedMemoryUtils.isLoaded0:(JJJ)Z",
        "sun/nio/ch/UnixFileDispatcherImpl.size0:(Ljava/io/FileDescriptor;)J", "sun/nio/ch/UnixFileDispatcherImpl.available0:(Ljava/io/FileDescriptor;)I",
        "sun/nio/ch/UnixFileDispatcherImpl.seek0:(Ljava/io/FileDescriptor;J)J", "sun/nio/ch/UnixFileDispatcherImpl.truncate0:(Ljava/io/FileDescriptor;J)I",
        "sun/nio/ch/UnixFileDispatcherImpl.read0:(Ljava/io/FileDescriptor;JI)I", "sun/nio/ch/UnixFileDispatcherImpl.pread0:(Ljava/io/FileDescriptor;JIJ)I",
        "sun/nio/ch/UnixFileDispatcherImpl.write0:(Ljava/io/FileDescriptor;JI)I", "sun/nio/ch/UnixFileDispatcherImpl.pwrite0:(Ljava/io/FileDescriptor;JIJ)I",
        "sun/nio/ch/FileDispatcherImpl.transferTo0:(Ljava/io/FileDescriptor;JJLjava/io/FileDescriptor;Z)J", "sun/nio/ch/FileKey.init:(Ljava/io/FileDescriptor;[J)V",
        // the file system (JVM/Native.lean: files the program creates, writes and removes)
        "java/io/FileOutputStream.open0:(Ljava/lang/String;Z)V", "java/io/RandomAccessFile.open0:(Ljava/lang/String;I)V",
        "java/io/RandomAccessFile.readBytes0:([BII)I", "java/io/RandomAccessFile.read0:()I",
        "java/io/RandomAccessFile.writeBytes0:([BII)V", "java/io/RandomAccessFile.write0:(I)V",
        "java/io/RandomAccessFile.getFilePointer:()J", "java/io/RandomAccessFile.length0:()J",
        "java/io/RandomAccessFile.seek0:(J)V", "java/io/RandomAccessFile.setLength0:(J)V",
        "java/io/FileInputStream.position0:()J", "java/io/FileInputStream.length0:()J", "java/io/FileInputStream.skip0:(J)J",
        "java/io/FileInputStream.isRegularFile0:(Ljava/io/FileDescriptor;)Z", "java/io/FileDescriptor.sync0:()V",
        "java/io/UnixFileSystem.getLength0:(Ljava/io/File;)J", "java/io/UnixFileSystem.getLastModifiedTime0:(Ljava/io/File;)J",
        "java/io/UnixFileSystem.checkAccess0:(Ljava/io/File;I)Z", "java/io/UnixFileSystem.createFileExclusively0:(Ljava/lang/String;)Z",
        "java/io/UnixFileSystem.delete0:(Ljava/io/File;)Z", "java/io/UnixFileSystem.createDirectory0:(Ljava/io/File;)Z",
        "java/io/UnixFileSystem.list0:(Ljava/io/File;)[Ljava/lang/String;",
        "java/io/UnixFileSystem.rename0:(Ljava/io/File;Ljava/io/File;)Z",
        "java/io/UnixFileSystem.setLastModifiedTime0:(Ljava/io/File;J)Z", "java/io/UnixFileSystem.setReadOnly0:(Ljava/io/File;)Z",
        "java/io/UnixFileSystem.setPermission0:(Ljava/io/File;IZZ)Z", "java/io/UnixFileSystem.getSpace0:(Ljava/io/File;I)J",
        "java/io/UnixFileSystem.getNameMax0:(Ljava/lang/String;)J",
        "java/lang/invoke/MethodHandleNatives.resolve:(Ljava/lang/invoke/MemberName;Ljava/lang/Class;IZ)Ljava/lang/invoke/MemberName;",
        "java/lang/invoke/MethodHandleNatives.init:(Ljava/lang/invoke/MemberName;Ljava/lang/Object;)V",
        "java/lang/invoke/MethodHandleNatives.setCallSiteTargetNormal:(Ljava/lang/invoke/CallSite;Ljava/lang/invoke/MethodHandle;)V",
        "java/lang/invoke/MethodHandleNatives.setCallSiteTargetVolatile:(Ljava/lang/invoke/CallSite;Ljava/lang/invoke/MethodHandle;)V",
        "jdk/internal/reflect/Reflection.areNestMates:(Ljava/lang/Class;Ljava/lang/Class;)Z",
        "java/lang/ClassLoader.defineClass0:(Ljava/lang/ClassLoader;Ljava/lang/Class;Ljava/lang/String;[BIILjava/security/ProtectionDomain;ZILjava/lang/Object;)Ljava/lang/Class;",
        "java/lang/invoke/MethodHandleNatives.objectFieldOffset:(Ljava/lang/invoke/MemberName;)J",
        "java/lang/invoke/MethodHandleNatives.staticFieldOffset:(Ljava/lang/invoke/MemberName;)J",
        "java/lang/invoke/MethodHandleNatives.staticFieldBase:(Ljava/lang/invoke/MemberName;)Ljava/lang/Object;",
        "java/lang/ref/Reference.refersTo0:(Ljava/lang/Object;)Z",
        "java/lang/ref/Reference.clear0:()V", "java/lang/ref/PhantomReference.clear0:()V",
        "java/lang/ref/PhantomReference.refersTo0:(Ljava/lang/Object;)Z",
        "java/lang/Class.getDeclaredConstructors0:(Z)[Ljava/lang/reflect/Constructor;",
        "java/lang/Class.getDeclaredMethods0:(Z)[Ljava/lang/reflect/Method;",
        "java/lang/Class.getDeclaringClass0:()Ljava/lang/Class;",
        "java/lang/Class.getSimpleBinaryName0:()Ljava/lang/String;",
        "java/lang/Class.getEnclosingMethod0:()[Ljava/lang/Object;",
        "java/lang/Thread.holdsLock:(Ljava/lang/Object;)Z",
        "java/lang/Object.notify:()V", "java/lang/Object.notifyAll:()V",
        "java/lang/System.nanoTime:()J", "java/lang/System.currentTimeMillis:()J",
        "java/lang/Object.hashCode:()I", "java/lang/System.identityHashCode:(Ljava/lang/Object;)I",
        "java/lang/Runtime.availableProcessors:()I", "java/lang/Runtime.maxMemory:()J",
        "java/lang/Runtime.totalMemory:()J", "java/lang/Runtime.freeMemory:()J",
        "jdk/internal/util/SystemProps$Raw.vmProperties:()[Ljava/lang/String;",
        "jdk/internal/util/SystemProps$Raw.platformProperties:()[Ljava/lang/String;",
        "java/io/FileDescriptor.getHandle:(I)J", "java/io/FileDescriptor.getAppend:(I)Z",
        "java/io/FileOutputStream.writeBytes:([BIIZ)V", "java/io/FileOutputStream.write:(IZ)V");

    /** Mirror of {@code JVM.isLinkageOnly}: native methods without any effect a program can observe. */
    public static boolean linkageOnly(String key) {
        return key.endsWith(".registerNatives:()V") || key.endsWith(".initIDs:()V")
            || key.equals("java/lang/ProcessImpl.init:()V") || key.equals("java/lang/ProcessHandleImpl.initNative:()V")
            || key.equals("java/io/ObjectStreamClass.initNative:()V")
            || key.equals("java/net/InetAddress.init:()V") || key.equals("java/net/Inet4Address.init:()V")
            || key.equals("java/net/Inet6Address.init:()V") || key.equals("java/net/NetworkInterface.init:()V")
            || key.equals("sun/nio/ch/UnixDispatcher.init:()V")
            || key.equals("jdk/internal/misc/VM.initialize:()V")
            || key.equals("jdk/internal/loader/BootLoader.setBootLoaderUnnamedModule0:(Ljava/lang/Module;)V")
            || key.startsWith("java/lang/Module.addReads0:") || key.startsWith("java/lang/Module.addExports0:")
            || key.startsWith("java/lang/Module.addExportsToAll0:") || key.startsWith("java/lang/Module.addExportsToAllUnnamed0:")
            || key.equals("java/lang/Thread.setPriority0:(I)V") || key.equals("java/lang/Thread.setNativeName:(Ljava/lang/String;)V")
            || key.equals("java/lang/Thread.ensureMaterializedForStackWalk:(Ljava/lang/Object;)V")
            || key.equals("java/lang/Thread.clearInterruptEvent:()V")
            || key.equals("jdk/internal/vm/Continuation.pin:()V") || key.equals("jdk/internal/vm/Continuation.unpin:()V");
    }

    private static final java.util.regex.Pattern UNSAFE_MODELLED = java.util.regex.Pattern.compile(
        "jdk/internal/misc/Unsafe\\.((get|put)(Int|Long|Reference|Boolean|Byte|Short|Char|Float|Double)(Volatile)?:\\(Ljava/lang/Object;J.*"
        + "|compareAnd(Set|Exchange)(Int|Long|Reference):.*|arrayBaseOffset0:.*|arrayIndexScale0:.*|objectFieldOffset1:.*"
        + "|fullFence:.*"
        + "|ensureClassInitialized0:.*|shouldBeInitialized0:.*|objectFieldOffset0:.*|staticFieldBase0:.*|staticFieldOffset0:.*"
        + "|allocateMemory0:.*|freeMemory0:.*|reallocateMemory0:.*|setMemory0:.*|copyMemory0:.*|copySwapMemory0:.*)");

    /** The natives of java.util.zip.Inflater and Deflater (JVM/Native.lean: zipCall). */
    private static final java.util.regex.Pattern ZIP_MODELLED = java.util.regex.Pattern.compile(
        "java/util/zip/(Inflater|Deflater)\\.(init|inflate(Bytes|Buffer)(Bytes|Buffer)|deflate(Bytes|Buffer)(Bytes|Buffer)"
        + "|setDictionary|setDictionaryBuffer|getAdler|reset|end):.*");

    /** True if {@code JVM.nativeCall} implements the native method with this key. */
    public static boolean modelledNative(String key) {
        return MODELED_NATIVES.contains(key) || linkageOnly(key) || UNSAFE_MODELLED.matcher(key).matches()
            || ZIP_MODELLED.matcher(key).matches() || key.startsWith(MODEL_HANDLES + ".") || key.startsWith(MODEL_INIT + ".")
            || key.startsWith(MODEL_NET + ".") || key.startsWith(MODEL_ENV + ".") || key.startsWith(MODEL_DOMAINS + ".")
            || key.startsWith(MODEL_LOADING + ".")
            || MANAGEMENT_MODELLED.matcher(key).matches()
            || key.startsWith(Boot.CLASS + ".") || key.contains(".$linked:");
    }

    /**
     * State that JVM start-up sets up and the model reproduces: when the class is initialised,
     * the model also calls the listed static method (as start-up does), so the field named in
     * {@link #REPRODUCED} holds what it holds in a running JVM.
     */
    public static final Map<String, String[]> START_UP = Map.of();
    /**
     * Constants the JVM injects into static fields at start-up, with the values the model
     * assumes: a 64-bit little-endian platform that allows unaligned access (x86-64, AArch64).
     */
    public static final Map<String, Object[][]> INJECTED = Map.of(
        "jdk/internal/misc/UnsafeConstants", new Object[][] {
            {"ADDRESS_SIZE0", "I", 8}, {"BIG_ENDIAN", "Z", 0}, {"UNALIGNED_ACCESS", "Z", 1}});
    /**
     * Static fields of the JDK that are written outside their class's static initialiser and
     * still have a known value when the program starts, because every write before that
     * happens in code the model's start-up runs too ({@link Boot}).
     */
    public static final Set<String> REPRODUCED = Set.of(
        "jdk/internal/misc/UnsafeConstants.ADDRESS_SIZE0", "jdk/internal/misc/UnsafeConstants.BIG_ENDIAN",
        "jdk/internal/misc/UnsafeConstants.UNALIGNED_ACCESS",
        // System.initPhase1
        "java/lang/System.props", "java/lang/System.lineSeparator", "java/lang/System.in", "java/lang/System.out",
        "java/lang/System.err", "java/lang/System.initialIn", "java/lang/System.initialErr",
        "java/lang/System.notSupportedJnuEncoding",
        "jdk/internal/misc/VM.savedProps", "jdk/internal/misc/VM.directMemory", "jdk/internal/misc/VM.pageAlignDirectMemory",
        "jdk/internal/util/SystemProps.customTmpdir",
        // phases 2 and 3 (Boot.boot)
        "jdk/internal/misc/VM.initLevel", "java/lang/ClassLoader.scl", "java/lang/System.bootLayer",
        // what nothing writes before the program does: no handler for the exceptions that
        // nobody catches, no generator for Collections.shuffle yet, nothing read yet about how a
        // failed setAccessible is reported
        "java/lang/Thread.defaultUncaughtExceptionHandler", "java/util/Collections.r",
        "java/lang/reflect/AccessibleObject.printStackPropertiesSet",
        // the objects that wait for a finalizer: none when the program starts (no class of
        // java.base has a finalizer, and the start-up makes objects of no other module's classes)
        "java/lang/ref/Finalizer.unfinalized", "jdk/internal/misc/VM.finalRefCount", "jdk/internal/misc/VM.peakFinalRefCount",
        // tables the library makes when first asked (nothing before the program asks)
        "java/util/Locale.isoLanguages", "java/util/Locale.isoCountries");

    /**
     * Static fields of the JDK that are written outside a static initialiser but whose value
     * never changes what a program observes, whatever the JVM's start-up left in them:
     * <ul>
     *   <li>jdk.internal.access.SharedSecrets.*: each is set once, by the static initialiser of
     *       the class it gives access to, and its getter triggers that initialiser if it has
     *       not run;
     *   <li>the fields of the class-data archive (the model's JVM runs without one);
     *   <li>caches that are filled with the value a lookup computes, and that a lookup would
     *       compute again.
     * </ul>
     * Reading them is modelled like any field; the model's own start-up leaves them as it
     * leaves them.
     */
    public static boolean transparent(String owner, String field) {
        if (owner.equals("jdk/internal/access/SharedSecrets")) return true;
        // fields a class-data archive (CDS) restores: written only when an archive is dumped;
        // without an archive they are null and the code computes what the archive would hold
        if (field.startsWith("archived") || owner.endsWith("$ArchivedData")) return true;
        // the species of a bound method handle's class: stored by the JDK when it first uses the
        // class (ClassSpecializer.linkCodeToSpeciesData), before anything reads it
        if ((owner.startsWith("java/lang/invoke/BoundMethodHandle$Species_") || owner.equals("java/lang/invoke/SimpleMethodHandle"))
            && field.equals("BMH_SPECIES")) return true;
        return TRANSPARENT.contains(owner + "." + field);
    }

    private static final Set<String> TRANSPARENT = Set.of(
        // Charset.lookup: the two most recently looked-up charsets (name -> the singleton)
        "java/nio/charset/Charset.cache1", "java/nio/charset/Charset.cache2",
        // Charset.defaultCharset(): computed from the property file.encoding when first asked for
        "java/nio/charset/Charset.defaultCharset",
        // Locale.getDefault: computed from the system properties when first asked for
        "java/util/Locale.defaultLocale", "java/util/Locale.defaultDisplayLocale", "java/util/Locale.defaultFormatLocale",
        // set by the static initialiser of ConstantDescs ("avoid circular initialization"); the
        // code that reads it runs only after java.lang.constant.ConstantDescs is initialised
        "jdk/internal/constant/ConstantUtils.CD_Object_array",
        // members hidden from reflection: set by Reflection's own static initialiser and extended
        // only by the static initialiser of a class that hides members of itself (sun.misc.Unsafe)
        "jdk/internal/reflect/Reflection.fieldFilterMap", "jdk/internal/reflect/Reflection.methodFilterMap",
        // Class.getReflectionFactory(): the one ReflectionFactory, remembered when first asked for
        "java/lang/Class.reflectionFactory",
        // "java.lang.invoke is initialised": chooses between two implementations of the same
        // behaviour in reflection, the bootstrapping one (without method handles) and the regular
        // one (the model's reflection always takes the first, see Boot.PATCHES)
        "jdk/internal/misc/VM.javaLangInvokeInited",
        // module descriptors of the run-time image: the Version parsed last, kept to share one
        // object among the modules with the same version
        "jdk/internal/module/Builder.cachedVersion",
        // Scanner: its compiled patterns, made when first needed (never handed out)
        "java/util/Scanner.boolPattern", "java/util/Scanner.separatorPattern", "java/util/Scanner.linePattern",
        // Formatter: the DecimalFormatSymbols of the locale used last (never handed out)
        "java/util/Formatter.DFS",
        // tables of powers that grow on demand; their contents are fixed
        "java/math/BigDecimal.BIG_TEN_POWERS_TABLE", "java/math/BigInteger.powerCache",
        // set by the static initialiser of java.lang.ref.Cleaner; read to get at the
        // implementation of a Cleaner object, which exists only after that initialiser has run
        "jdk/internal/ref/CleanerImpl.cleanerImplAccess",
        // the page size, asked for when first needed (never changes)
        "java/nio/Bits.PAGE_SIZE",
        // the limit on memory outside the heap for direct buffers, read from the JVM's settings
        // when a direct buffer is first allocated
        "java/nio/Bits.MEMORY_LIMIT_SET", "java/nio/Bits.MAX_MEMORY",
        // the list of the cleaners of direct buffers (never handed out; what is in it when the
        // program starts only matters to the garbage collector)
        "jdk/internal/ref/Cleaner.first",
        // the default time zone: computed from the settings and the environment when first asked for
        "java/util/TimeZone.defaultTimeZone",
        // which shutdown hook is running: none before the JVM shuts down
        "java/lang/Shutdown.currentRunningHook",
        // the next key of a ScopedValue (keys only spread the values over a cache)
        "java/lang/ScopedValue.nextKey",
        // factories a program may install; none unless it does
        "java/net/ServerSocket.factory", "java/net/URL.factory", "java/net/Socket.factory",
        // Runtime.version(): parsed from the JDK's version properties when first asked for
        "java/lang/Runtime.version",
        // the console: looked up when System.console() is first called
        "java/lang/System.cons",
        // the filter and the filter factory of deserialization: set by the class's initialiser
        // from the properties jdk.serialFilter and jdk.serialFilterFactory, changed only by
        // ObjectInputFilter.Config.setSerialFilter / setSerialFilterFactory
        "java/io/ObjectInputFilter$Config.serialFilter", "java/io/ObjectInputFilter$Config.serialFilterFactory",
        // the layer on top of the boot layer: there is none unless the program makes one
        "jdk/internal/module/Modules.topLayer",
        // the settings of reflection (from system properties), read when first asked for
        "jdk/internal/reflect/ReflectionFactory.config",
        // the method handle that wraps what the default method of a proxy throws: looked up when first needed
        "java/lang/reflect/Proxy$InvocationException.wrapMethodHandle",
        // Clock: the offset used last (a cache of the JVM's clock arithmetic)
        "java/time/Clock.offset",
        // where the security properties were loaded from: set while java.security.Security is
        // initialised, by the class that loads them for it
        "java/security/Security$SecPropLoader.currentPath",
        // the shutdown hooks of the application: made by the class's initialiser, taken away
        // when the JVM shuts down
        "java/lang/ApplicationShutdownHooks.hooks",
        // how many threads use a provider list of their own (none, unless the program's code does)
        "sun/security/jca/Providers.threadListsUsed",
        // the list of security providers: read from the security properties by the class's
        // initialiser; replaced when a provider is first used (by its loaded form) or when the
        // program installs or removes one
        "sun/security/jca/Providers.providerList",
        // the providers the security properties prefer for some algorithms: parsed with the list
        "sun/security/jca/ProviderList.preferredPropList",
        // log events waiting for the logging system to be ready: none once the JVM has started
        "jdk/internal/logger/BootstrapLogger$BootstrapExecutors.head",
        "jdk/internal/logger/BootstrapLogger$BootstrapExecutors.tail",
        "jdk/internal/logger/BootstrapLogger$BootstrapExecutors.executor",
        // "is the LogManager configured?", found out when first asked
        "jdk/internal/logger/BootstrapLogger.logManagerConfigured",
        // "this file system cannot copy a file directly": false until a first attempt fails
        "sun/nio/fs/UnixFileSystem.directCopyNotSupported");

    /** class -> key of the synthetic initialiser that stands for its {@code <clinit>} plus start-up actions. */
    public final Map<String, String> clinitOverride = new HashMap<>();

    /** Key of the method the class table names as the static initialiser of {@code c}, or null. */
    public String clinitKey(ClassInfo c) {
        String o = clinitOverride.get(c.name);
        if (o != null) return o;
        MethodInfo cl = c.clinit();
        return cl != null && methods.containsKey(cl.key()) ? cl.key() : null;
    }

    /**
     * Methods that have bytecode but are implemented by {@code JVM.nativeCall} instead: their
     * Javadoc fixes the result exactly, and their bytecode asks the JVM for something the model
     * does not have (the bit pattern of a NaN; the fields of a java.lang.Class object; the class
     * loader's assertion status).
     */
    public static final Set<String> INTRINSICS = Set.of(
        "java/lang/Math.abs:(F)F", "java/lang/Math.abs:(D)D", "java/lang/Class.desiredAssertionStatus:()Z",
        "java/lang/Math.sqrt:(D)D", "java/lang/Math.floor:(D)D", "java/lang/Math.ceil:(D)D", "java/lang/Math.rint:(D)D",
        "java/lang/Math.round:(D)J", "java/lang/Math.round:(F)I", "java/lang/Math.fma:(DDD)D", "java/lang/Math.fma:(FFF)F",
        "java/lang/Math.pow:(DD)D");

    /**
     * {@code java.lang.Math} methods whose result the JDK specifies only up to an error bound
     * ("within 1 ulp", "within 2 ulps"): HotSpot replaces them by platform intrinsics that need not
     * agree with the bytecode in {@code java.base}.  The model answers with the cases the Javadoc
     * fixes exactly and otherwise with a value its environment chooses ({@code JVM.libmExact}).
     * ({@code StrictMath} is exact and is transcribed like any other method.)
     */
    public static final Set<String> INEXACT_MATH = Set.of(
        "java/lang/Math.sin:(D)D", "java/lang/Math.cos:(D)D", "java/lang/Math.tan:(D)D",
        "java/lang/Math.asin:(D)D", "java/lang/Math.acos:(D)D", "java/lang/Math.atan:(D)D",
        "java/lang/Math.exp:(D)D", "java/lang/Math.log:(D)D", "java/lang/Math.log10:(D)D",
        "java/lang/Math.cbrt:(D)D", "java/lang/Math.atan2:(DD)D",
        "java/lang/Math.sinh:(D)D", "java/lang/Math.cosh:(D)D", "java/lang/Math.tanh:(D)D",
        "java/lang/Math.hypot:(DD)D", "java/lang/Math.expm1:(D)D", "java/lang/Math.log1p:(D)D");

    /** Classes of the exceptions the JVM raises by itself, by {@code JVM.SysExn} constructor name. */
    public static final Map<String, String> SYS_EXN = new LinkedHashMap<>();
    static {
        SYS_EXN.put("arithmetic", "java/lang/ArithmeticException");
        SYS_EXN.put("nullPointer", "java/lang/NullPointerException");
        SYS_EXN.put("arrayIndex", "java/lang/ArrayIndexOutOfBoundsException");
        SYS_EXN.put("negativeArraySize", "java/lang/NegativeArraySizeException");
        SYS_EXN.put("classCast", "java/lang/ClassCastException");
        SYS_EXN.put("arrayStore", "java/lang/ArrayStoreException");
        SYS_EXN.put("illegalMonitorState", "java/lang/IllegalMonitorStateException");
        SYS_EXN.put("cloneNotSupported", "java/lang/CloneNotSupportedException");
    }

    public final Classes classes = new Classes();
    /** Every method that has an id: transcribed ones, and ones only referred to. */
    public final Map<String, MethodIr> methods = new TreeMap<>();
    private final Map<String, MethodInfo> infos = new HashMap<>();
    private final Deque<MethodInfo> pending = new ArrayDeque<>();
    private final Set<String> queued = new LinkedHashSet<>();
    /** Classes with an entry in the class table. */
    public final Set<String> programClasses = new TreeSet<>();
    private final Set<String> instantiated = new LinkedHashSet<>();
    private final Set<String> initSeen = new LinkedHashSet<>();
    /** Resolved methods of the virtual and interface call sites seen so far. */
    private final Map<String, MethodInfo> virtualRoots = new LinkedHashMap<>();
    /** class -> (resolved method key -> selected method key). */
    public final Map<String, Map<String, String>> vtables = new TreeMap<>();
    /** JDK/library methods transcribed beyond this number are left out (calling one is unsupported). */
    public int libraryBudget = Integer.MAX_VALUE;
    private int libraryCount;
    public int libraryOmitted;

    // ---- the closure ----------------------------------------------------------------

    /** Make sure the class has an entry in the class table; null if it cannot be found. */
    private boolean whyShown;
    /** The method being transcribed (for diagnosis). */
    private String transcribing = "-";

    public ClassInfo useClass(String internalName) {
        ClassInfo c = classes.get(internalName);
        if (c == null) return null;
        if (programClasses.add(internalName)) {
            // -Djvm2lean.why=<prefix>: say what makes the first class with this prefix part of the program
            String why = System.getProperty("jvm2lean.why");
            if (why != null && internalName.startsWith(why) && !whyShown) {
                whyShown = true;
                System.err.println("jvm2lean: " + internalName + " becomes part of the program while transcribing " + transcribing);
                new Throwable().printStackTrace();
            }
            for (String s : c.supers()) {
                if (classes.get(s) != null) programClasses.add(s);
            }
            if (internalName.equals("sun/util/resources/Bundles")) pendingFamilies.add("locale data");
            // the classes its Class object can name: Class.getDeclaringClass, getEnclosingMethod
            if (!c.hidden) {
                try {
                    String d = c.declaringClass();
                    if (d != null) useClass(d);
                } catch (IllegalStateException e) {
                    // reported when the class table is written (Emit.nesting)
                }
                String[] em = c.enclosingMethod();
                if (em != null) useClass(em[0]);
                // ... and, for a class of the subject: getPermittedSubclasses, getNestMembers,
                // getDeclaredClasses, the types of the components of a record (the JDK's own
                // classes name many classes there that the subject never uses; if one is asked
                // for and is not part of the program, the model says so)
                if (!c.fromJdk) {
                    if (c.permittedSubclasses() != null) for (String s : c.permittedSubclasses()) useClass(s);
                    for (String s : c.memberClasses()) useClass(s);
                    for (String s : c.nestMembers()) useClass(s);
                    if (c.recordComponents() != null) {
                        for (String[] rc : c.recordComponents()) {
                            String base = Ir.baseClass(rc[1]);
                            if (base != null) useClass(base);
                        }
                    }
                }
            }
            if (c.isInterface && (internalName.endsWith("MXBean") || internalName.endsWith("MBean"))) managedTypes(c, 4);
            // (... and the interfaces of a bean's class, which are part of the program with it)
            for (String s : c.supers()) {
                ClassInfo sc = classes.get(s);
                if (sc != null && sc.isInterface && (s.endsWith("MXBean") || s.endsWith("MBean"))) managedTypes(sc, 4);
            }
            // (the bean of java.util.logging is found by name, like the method that gives it, and
            // called through java.lang.reflect: java.management does not require java.logging)
            if (internalName.equals("sun/management/ManagementFactoryHelper$LoggingMXBeanAccess")) {
                ClassInfo lm = useClass("java/util/logging/LogManager");
                MethodInfo get = lm == null ? null : lm.declared("getLoggingMXBean", "()Ljava/util/logging/LoggingMXBean;");
                if (get != null) need(get);
                useClass("java/util/logging/LoggingMXBean");
            }
        }
        return c;
    }

    /**
     * The class files of the run-time image that a run read as resources — {module, name}, in
     * the directory the system property {@code jvm2lean.defined} names (scripts/learn.py:
     * <hash>.resource) —, in a fixed order.
     */
    public static List<String[]> learnedResources() {
        List<String[]> out = new ArrayList<>();
        String dir = System.getProperty("jvm2lean.defined");
        if (dir == null || !java.nio.file.Files.isDirectory(java.nio.file.Path.of(dir))) return out;
        try (var st = java.nio.file.Files.list(java.nio.file.Path.of(dir))) {
            for (java.nio.file.Path f : (Iterable<java.nio.file.Path>) st::iterator) {
                if (!f.getFileName().toString().endsWith(".resource")) continue;
                String[] mn = java.nio.file.Files.readString(f).trim().split("\\s+");
                if (mn.length == 2) out.add(mn);
            }
        } catch (java.io.IOException e) {
            throw new java.io.UncheckedIOException(e);
        }
        out.sort(java.util.Comparator.comparing((String[] r) -> r[0] + " " + r[1]));
        return out;
    }

    private final Set<String> managedDone = new java.util.HashSet<>();

    /**
     * The interface of a managed bean is looked at by reflection (JMX: Introspector; for an
     * MXBean, DefaultMXBeanMappingFactory): the types its methods name are classes the program
     * has, its methods can be called through {@code Method.invoke} — and so the getters of the
     * types they name (the attributes of a composite type, and the static method {@code from}
     * that makes one of them from its open form), to a depth.
     */
    private void managedTypes(ClassInfo c, int depth) {
        if (!managedDone.add(c.name)) return;
        // (Class.getMethods: with the methods of the interfaces it extends)
        for (String s : c.supers()) {
            ClassInfo sc = classes.get(s);
            if (sc != null && sc.isInterface) managedTypes(sc, depth);
        }
        for (MethodInfo m : new ArrayList<>(c.methods.values())) {
            if (m.name.startsWith("<") || !m.is(AccessFlag.PUBLIC)) continue;
            if (!m.isStatic()) virtualSite(m);
            else if (m.name.equals("from")) need(m);
            java.util.regex.Matcher named = java.util.regex.Pattern.compile("L([^;<]+)[;<]").matcher(
                m.desc + m.mm.findAttribute(java.lang.classfile.Attributes.signature()).map(a -> a.signature().stringValue()).orElse(""));
            while (named.find()) {
                String n = named.group(1);
                ClassInfo t = useClass(n);
                if (t == null || depth == 0 || n.matches("java/lang/[^/]+") || n.startsWith("java/util/") || n.startsWith("java/io/")
                    || n.startsWith("java/math/")) continue;
                managedTypes(t, depth - 1);
            }
        }
    }

    /** The class of the innermost element type of a descriptor is usable (or the type is primitive). */
    private boolean useType(String desc) {
        String base = Ir.baseClass(desc);
        return base == null || useClass(base) != null;
    }

    public MethodIr ir(MethodInfo m) {
        return methods.computeIfAbsent(m.key(), k -> {
            infos.put(k, m);
            useClass(m.owner.name);
            MethodIr r = new MethodIr(m.owner.name, m.name, m.desc, m.owner.fromJdk);
            r.isStatic = m.isStatic();
            r.isAbstract = m.isAbstract();
            r.isPrivate = m.isPrivate();
            return r;
        });
    }

    public MethodInfo info(String key) {
        return infos.get(key);
    }

    /** The method may run: transcribe it. */
    public void need(MethodInfo m) {
        ir(m);
        if (queued.add(m.key())) pending.add(m);
    }

    /** The class may be initialised (JVMS §5.5): its static initialiser and those it requires may run. */
    private void needInit(ClassInfo c) {
        if (!initSeen.add(c.name)) return;
        useClass(c.name);
        MethodInfo cl = c.clinit();
        if (cl != null) need(cl);
        // Class.getEnumConstantsShared calls values() of an enum class (see Boot.PATCHES)
        MethodInfo values = c.declared("values", "()[L" + c.name + ";");
        if (values != null && values.isStatic() && c.cm.flags().has(AccessFlag.ENUM)) need(values);
        String[] hook = START_UP.get(c.name);
        Object[][] injected = INJECTED.get(c.name);
        if (hook != null || injected != null) {
            // a synthetic initialiser: the class's own, then the start-up action
            MethodIr syn = new MethodIr(c.name, "<clinit>$startup", "()V", c.fromJdk);
            syn.isStatic = true;
            syn.inProgram = true;
            methods.put(syn.key(), syn);
            clinitOverride.put(c.name, syn.key());
            if (cl != null) syn.code.add(invokeRef(Opcode.INVOKESTATIC, c.name, "<clinit>", "()V", false, c));
            if (hook != null) syn.code.add(invokeRef(Opcode.INVOKESTATIC, hook[0], hook[1], hook[2], false, c));
            if (injected != null) {
                for (Object[] f : injected) {
                    Ins k = Ins.of(Op.iconst);
                    k.imm = (Integer) f[2];
                    syn.code.add(k);
                    syn.code.add(fieldRef(Opcode.PUTSTATIC, c.name, (String) f[0], (String) f[1]));
                }
            }
            syn.code.add(Ins.of(Op.return_));
        }
        for (String s : c.initFirst()) {
            ClassInfo sc = useClass(s);
            if (sc != null) needInit(sc);
        }
    }

    /** Can the program serialize objects (is java.io.ObjectStreamClass part of it)? */
    private boolean serialization;

    /**
     * What serialization calls on an object of a serializable class without an instruction
     * that names it (java.io.ObjectStreamClass looks these up by name): in the class and each
     * of its superclasses, the private writeObject, readObject and readObjectNoData, and
     * writeReplace and readResolve; the constructor without parameters (of the first superclass
     * that is not serializable, of an Externalizable class).
     */
    private void serialHooks(ClassInfo c) {
        if (c.isInterface || !c.isSubOf("java/io/Serializable")) return;
        for (ClassInfo k = c; k != null; k = k.superClass()) {
            for (String[] nd : new String[][] {{"writeObject", "(Ljava/io/ObjectOutputStream;)V"}, {"readObject", "(Ljava/io/ObjectInputStream;)V"},
                                               {"readObjectNoData", "()V"}, {"writeReplace", "()Ljava/lang/Object;"},
                                               {"readResolve", "()Ljava/lang/Object;"}, {"<init>", "()V"}}) {
                MethodInfo m = k.declared(nd[0], nd[1]);
                if (m == null || m.isStatic() || m.isAbstract()) continue;
                useClass(k.name);
                need(m);
                if (!m.isPrivate() && !m.name.startsWith("<")) virtualSite(m);
            }
        }
    }

    /** Objects of this class may exist: it serves as a receiver class for every virtual call. */
    private void instantiate(ClassInfo c) {
        useClass(c.name);
        if (!instantiated.add(c.name)) return;
        if (serialization) serialHooks(c);
        if (linkersDone) linkers();
        for (MethodInfo mR : new ArrayList<>(virtualRoots.values())) {
            if (c.isSubOf(mR.owner.name)) addSelection(c, mR);
        }
        remoteCompanions(c);
    }

    /**
     * RMI finds the stub and the skeleton of a remote object's class by name — the class's
     * with "_Stub" and "_Skel" (sun.rmi.server.Util.createStub, createSkeleton: the JDK's own
     * registry and its distributed collector have them) — and makes them by reflection.
     */
    private void remoteCompanions(ClassInfo c) {
        if (c.isInterface || !c.isSubOf("java/rmi/Remote")) return;
        // (the stub is that of the class that implements a remote interface itself, which may
        // be a superclass: sun.rmi.server.Util.getRemoteClass — the JMX connector server's is
        // RMIServerImpl_Stub, for its subclass that is made)
        for (ClassInfo r = c; r != null && r.isSubOf("java/rmi/Remote"); r = r.superName == null ? null : classes.get(r.superName)) {
            for (String suffix : new String[] {"_Stub", "_Skel"}) {
                ClassInfo k = classes.get(r.name + suffix);
                if (k == null || k.isInterface || k.isAbstract) continue;
                useClass(k.name);
                needInit(k);
                instantiate(k);
                for (String desc : new String[] {"()V", "(Ljava/rmi/server/RemoteRef;)V"}) {
                    MethodInfo init = k.declared("<init>", desc);
                    if (init != null) need(init);
                }
            }
        }
    }

    /** Is the method one for which every class that may be instantiated has its selection (JVM.Class.vtable)? */
    public boolean isVirtualRoot(String key) {
        return virtualRoots.containsKey(key);
    }

    private void virtualSite(MethodInfo mR) {
        ir(mR);
        if (virtualRoots.putIfAbsent(mR.key(), mR) != null) return;
        for (String cn : new ArrayList<>(instantiated)) {
            ClassInfo c = classes.get(cn);
            if (c.isSubOf(mR.owner.name)) addSelection(c, mR);
        }
    }

    private void addSelection(ClassInfo c, MethodInfo mR) {
        MethodInfo sel = classes.select(c, mR);
        if (sel == null) return;
        vtables.computeIfAbsent(c.name, k -> new TreeMap<>()).put(mR.key(), sel.key());
        need(sel);
    }

    /** What the JVM itself needs, whatever the subject does. */
    private void bootstrap() {
        for (String w : Classes.WELL_KNOWN) {
            if (useClass(w) == null) throw new IllegalStateException("JDK class not found: " + w);
        }
        ClassInfo str = classes.get("java/lang/String");
        List<String> layout = new ArrayList<>();
        for (FieldInfo f : str.layout()) layout.add(f.name + ":" + f.desc);
        if (!layout.equals(List.of("value:[B", "coder:B", "hash:I", "hashIsZero:Z"))) {
            throw new IllegalStateException("java.lang.String has an unexpected layout in this JDK: " + layout);
        }
        // the JVM's start-up
        ClassInfo boot = classes.addSynthetic(Boot.classBytes(), true);
        boot.hidden = false;
        useClass(boot.name);
        need(boot.declared(Boot.METHOD, "()V"));
        for (Map.Entry<String, String> hm : Boot.HELPERS.entrySet()) need(boot.declared(hm.getKey(), hm.getValue()));
        // arrays dispatch through Object; strings and class objects are created by the JVM
        instantiate(classes.get(Classes.OBJECT));
        instantiate(str);
        instantiate(classes.get("java/lang/Class"));
        for (String cn : SYS_EXN.values()) {
            ClassInfo c = useClass(cn);
            if (c == null) throw new IllegalStateException("JDK class not found: " + cn);
            instantiate(c);
            needInit(c);
            need(c.declared("<init>", "()V"));
            need(c.declared("<init>", "(Ljava/lang/String;)V"));
        }
    }

    /** Transcribe every method of every subject class, and everything they can reach. */
    public void transcribeAll() {
        bootstrap();
        initFailures();
        for (String cn : classes.subjectClassNames()) {
            ClassInfo c = useClass(cn);
            if (!c.isInterface && !c.isAbstract) instantiate(c);
            for (MethodInfo m : c.methods.values()) need(m);
        }
        boolean more;
        do {
            while (!pending.isEmpty() || !pendingSpecs.isEmpty() || !pendingFamilies.isEmpty()) {
                if (!pending.isEmpty()) {
                    transcribe(pending.poll());
                } else if (!pendingFamilies.isEmpty()) {
                    families();
                } else {
                    MethodIr sm = pendingSpecs.poll();
                    Object[] spec = specs.get(sm.key());
                    transcribeBody(sm, (MethodInfo) spec[0], (String) spec[1]);
                }
            }
            // the classes annotations name, until no class is new
            more = readsAnnotations && annotationClasses();
            more |= netModel();
            more |= loadingModel();
            more |= refsModel();
            more |= finalizersModel();
            more |= introspectedMembers();
            more |= managementModel();
            // every class of the subject can be initialised without an instruction that shows
            // it (reflection, a class looked up by a computed name)
            for (String cn : classes.subjectClassNames()) {
                ClassInfo c = classes.get(cn);
                if (c != null && programClasses.contains(cn)) needInit(c);
            }
        } while (more || !pending.isEmpty() || !pendingSpecs.isEmpty() || !pendingFamilies.isEmpty());
        // A static initialiser that has not become part of the program is still there: the model
        // must know that the class has one (initialising the class is then outside the model,
        // not without effect).
        for (String cn : new ArrayList<>(programClasses)) {
            ClassInfo c = classes.get(cn);
            MethodInfo cl = c == null ? null : c.clinit();
            if (cl != null && !methods.containsKey(cl.key())) ir(cl);
        }
    }

    // ---- reflection -----------------------------------------------------------------

    /** The program can list the methods of a class and call them reflectively. */
    private boolean reflection;
    private final Set<String> reflectiveDone = new java.util.HashSet<>();

    /**
     * What a reflective call can reach is not visible in the code.  The model lets reflection
     * call the methods the program contains; so that this covers the subject, every method of a
     * subject class is a possible target of a virtual call (they are in the program already).
     */
    private void reflectiveRoots() {
        for (String cn : classes.subjectClassNames()) {
            if (!reflectiveDone.add(cn)) continue;
            ClassInfo c = classes.get(cn);
            for (MethodInfo m : c.methods.values()) {
                if (!m.isStatic() && !m.isPrivate() && !m.name.startsWith("<")) virtualSite(m);
            }
        }
    }

    // ---- proxy classes (see Proxies) ---------------------------------------------------

    public final Proxies proxies = new Proxies(classes);
    /** Is ClassLoader.defineClass1 part of the program (can the program define a class at run time)? */
    private boolean definesClasses;
    /** Is there a call of Proxy.newProxyInstance / getProxyClass in the subject whose interfaces are not known here? */
    private boolean openProxySite;
    private boolean openProxyDone;

    /**
     * The proxy classes the program may ask for become part of it: for each call of
     * {@code Proxy.newProxyInstance} / {@code getProxyClass} whose array of interfaces is
     * written at the call ({@code new Class<?>[] {A.class, B.class}}), the class for that list.
     * If the subject has a call with interfaces that are computed, the candidates are every
     * interface of the subject on its own and the interfaces of each class of the subject
     * ({@code obj.getClass().getInterfaces()}).  Asking for any other proxy class is reported
     * by the model as unsupported.
     */
    private void proxySites(CodeModel code, ClassInfo owner) {
        List<java.lang.classfile.Instruction> ins = new ArrayList<>();
        for (CodeElement e : code.elementList()) if (e instanceof java.lang.classfile.Instruction i) ins.add(i);
        for (int k = 0; k < ins.size(); k++) {
            if (!(ins.get(k) instanceof InvokeInstruction x) || !x.owner().asInternalName().equals("java/lang/reflect/Proxy")) continue;
            String n = x.name().stringValue();
            if (!n.equals("newProxyInstance") && !n.equals("getProxyClass")) continue;
            List<String> ifs = classArrayBefore(ins, k);
            if (ifs != null) proxies.proxyFor(ifs);
            else if (!owner.fromJdk) openProxySite = true;
        }
        if (definesClasses) proxyClasses();
    }

    /**
     * The classes of the last {@code new Class[] {X.class, ...}} before instruction {@code at}
     * (javac: the length, anewarray, then for each element dup, the index, ldc, aastore);
     * null if there is no such array or it is not written out like this.
     */
    private static List<String> classArrayBefore(List<java.lang.classfile.Instruction> ins, int at) {
        for (int k = at - 1; k >= 1; k--) {
            if (!(ins.get(k) instanceof java.lang.classfile.instruction.NewReferenceArrayInstruction a)
                || !a.componentType().asInternalName().equals("java/lang/Class")) continue;
            Integer len = intConstant(ins.get(k - 1));
            if (len == null) return null;
            List<String> out = new ArrayList<>();
            int p = k + 1;
            for (int e = 0; e < len; e++, p += 4) {
                if (p + 3 >= at || ins.get(p).opcode() != Opcode.DUP) return null;
                Integer idx = intConstant(ins.get(p + 1));
                if (idx == null || idx != e || ins.get(p + 3).opcode() != Opcode.AASTORE) return null;
                if (!(ins.get(p + 2) instanceof java.lang.classfile.instruction.ConstantInstruction.LoadConstantInstruction lc)
                    || !(lc.constantEntry() instanceof java.lang.classfile.constantpool.ClassEntry ce)
                    || ce.asSymbol().isArray()) return null;
                out.add(ce.asInternalName());
            }
            return out;
        }
        return null;
    }

    private static Integer intConstant(java.lang.classfile.Instruction i) {
        if (i instanceof java.lang.classfile.instruction.ConstantInstruction c && c.constantValue() instanceof Integer v) return v;
        return null;
    }

    /** Can the program read annotations (is sun.reflect.annotation.AnnotationParser.annotationForMap part of it)? */
    private boolean readsAnnotations;
    private final Set<String> annotationsSeen = new java.util.HashSet<>();

    /**
     * The classes the run-time visible annotations of the program's classes name become part of
     * the program (the parser of annotations looks them up by name): the annotation interfaces,
     * each with its proxy class (an annotation is an instance of the proxy class of its
     * interface: AnnotationParser.annotationForMap), the enum classes of enum-valued elements,
     * the classes of class-valued ones.  Returns whether anything was added.
     */
    private boolean annotationClasses() {
        boolean added = false;
        for (String cn : new ArrayList<>(programClasses)) {
            if (!annotationsSeen.add(cn)) continue;
            ClassInfo c = classes.get(cn);
            if (c == null || c.hidden || c.runtime) continue;
            RawAttrs ra = c.rawAttrs();
            var cp = c.cm.constantPool();
            for (int i : ra.refs) {
                if (i <= 0 || i >= cp.size() || !(cp.entryByIndex(i) instanceof java.lang.classfile.constantpool.Utf8Entry u)) continue;
                // (a descriptor of a class or of an array of one; other strings name no class)
                String d = u.stringValue();
                int k = 0;
                while (k < d.length() && d.charAt(k) == '[') k++;
                if (k >= d.length() || d.charAt(k) != 'L' || !d.endsWith(";")) continue;
                String base = d.substring(k + 1, d.length() - 1);
                if (base.isEmpty() || base.indexOf(';') >= 0 || base.indexOf('<') >= 0 || base.indexOf('.') >= 0) continue;
                ClassInfo ac = classes.get(base);
                if (ac == null) continue;
                added |= !programClasses.contains(base);
                useClass(base);
                if (ac.cm.flags().has(AccessFlag.ANNOTATION)) {
                    if (proxies.proxyFor(List.of(base)) != null) added = true;
                } else {
                    needInit(ac);
                }
            }
        }
        proxyClasses();
        return added;
    }

    private boolean definedDone;

    /**
     * The classes a run of the program made at run time and the model reported, bytes and all,
     * as not part of the program (JVM/Native.lean: {@code defineClass}): the class files in the
     * directory the system property {@code jvm2lean.defined} names, each as often as the file
     * {@code <name>.copies} beside it says (once without it).  Each becomes a class of the
     * program that the program may define at run time — with exactly these bytes, under the name
     * in them — like a proxy class the converter generates itself.  It is translated under a
     * name of the converter's own (a copy of the file in which the class is renamed): two class
     * files with one name, and two definitions of one class file by two loaders, are different
     * classes.
     */
    private void definedClasses() {
        if (definedDone) return;
        definedDone = true;
        String dir = System.getProperty("jvm2lean.defined");
        if (dir == null || !java.nio.file.Files.isDirectory(java.nio.file.Path.of(dir))) return;
        // (a class file is written again with frames for the verifier, for which the library
        // must know what the classes it names extend)
        java.lang.classfile.ClassHierarchyResolver known = cd -> {
            String d = cd.descriptorString();
            ClassInfo ci = d.startsWith("L") ? classes.get(d.substring(1, d.length() - 1)) : null;
            if (ci == null) return null;
            return ci.isInterface ? java.lang.classfile.ClassHierarchyResolver.ClassHierarchyInfo.ofInterface()
                : java.lang.classfile.ClassHierarchyResolver.ClassHierarchyInfo.ofClass(
                    ci.superName == null ? null : java.lang.constant.ClassDesc.ofInternalName(ci.superName));
        };
        java.lang.classfile.ClassFile cf = java.lang.classfile.ClassFile.of(
            java.lang.classfile.ClassFile.ClassHierarchyResolverOption.of(
                known.orElse(java.lang.classfile.ClassHierarchyResolver.defaultResolver())));
        try {
            java.util.TreeMap<String, byte[]> files = new java.util.TreeMap<>();
            java.util.TreeMap<String, List<String>> groups = new java.util.TreeMap<>();
            java.util.TreeMap<String, List<String>> proxyLists = new java.util.TreeMap<>();
            try (var st = java.nio.file.Files.list(java.nio.file.Path.of(dir))) {
                for (java.nio.file.Path f : (Iterable<java.nio.file.Path>) st::iterator) {
                    String n = f.getFileName().toString();
                    if (n.endsWith(".class")) files.put(n.substring(0, n.length() - 6), java.nio.file.Files.readAllBytes(f));
                    // (a list of interfaces the program asked a proxy class for: one name to a line)
                    if (n.endsWith(".proxy")) {
                        List<String> names = new ArrayList<>();
                        for (String line : java.nio.file.Files.readAllLines(f)) if (!line.isBlank()) names.add(line.trim());
                        proxyLists.put(n, names);
                    }
                    // (the classes one loader of the program's defined in a run, by the names of their files)
                    if (n.endsWith(".group")) groups.put(n.substring(0, n.length() - 6), List.of(java.nio.file.Files.readString(f).trim().split("\\s+")));
                }
            }
            // (in the order of the files' names: what is generated must not depend on the run;
            // a list with a class that is not the program's is no list of the program's)
            for (List<String> names : proxyLists.values()) {
                if (names.stream().allMatch(x -> classes.get(x) != null)) proxies.proxyFor(names);
            }
            // (a program may give a loader anything: what is no class file — the class-file library
            // cannot read it — is no class of the program, and the model keeps saying so)
            files.values().removeIf(b -> {
                try {
                    cf.transformClass(cf.parse(b), java.lang.classfile.ClassTransform.ACCEPT_ALL);
                    return false;
                } catch (RuntimeException e) {
                    return true;
                }
            });
            int index = 0;
            // the groups, the larger first (a loader's first class is taken from the first group that has it)
            List<String> order = new ArrayList<>(groups.keySet());
            order.sort(java.util.Comparator.comparing((String g) -> -groups.get(g).size()).thenComparing(g -> g));
            int number = 0;
            for (String g : order) {
                List<String> members = groups.get(g);
                Map<java.lang.constant.ClassDesc, java.lang.constant.ClassDesc> rename = new HashMap<>();
                boolean whole = true;
                for (String key : members) {
                    if (!files.containsKey(key)) { whole = false; break; }
                    java.lang.constant.ClassDesc name = cf.parse(files.get(key)).thisClass().asSymbol();
                    if (rename.containsKey(name)) { whole = false; break; }
                    rename.put(name, java.lang.constant.ClassDesc.ofDescriptor(
                        name.descriptorString().replace(";", "$jvm2lean$g" + (number + 1) + ";")));
                }
                // (a group with a file that is not there, or with two classes of one name: no loader's)
                if (!whole) continue;
                number++;
                for (String key : members) learned(cf, java.nio.file.Path.of(dir), key, files.get(key), rename, number);
            }
            for (Map.Entry<String, byte[]> e : files.entrySet()) {
                java.nio.file.Path count = java.nio.file.Path.of(dir, e.getKey() + ".copies");
                int copies = java.nio.file.Files.exists(count) ? Integer.parseInt(java.nio.file.Files.readString(count).trim()) : 1;
                java.lang.constant.ClassDesc name = cf.parse(e.getValue()).thisClass().asSymbol();
                for (int k = 0; k < copies; k++) {
                    learned(cf, java.nio.file.Path.of(dir), e.getKey(), e.getValue(), Map.of(name, java.lang.constant.ClassDesc.ofDescriptor(
                        name.descriptorString().replace(";", "$jvm2lean$" + index++ + ";"))), 0);
                }
            }
        } catch (java.io.IOException e) {
            throw new java.io.UncheckedIOException(e);
        }
    }

    /** One learned class file as a class of the program: with its constants and what it asks its loader for written out, and the classes of {@code rename} under their new names. */
    private void learned(java.lang.classfile.ClassFile cf, java.nio.file.Path dir, String key, byte[] original,
                         Map<java.lang.constant.ClassDesc, java.lang.constant.ClassDesc> rename, int group) throws java.io.IOException {
        // (how it was defined: "hidden", "nestmate=<internal name of the lookup class>", "loader=<n>", "module=<name>")
        java.nio.file.Path howFile = dir.resolve(key + ".how");
        String[] how = java.nio.file.Files.exists(howFile) ? java.nio.file.Files.readString(howFile).trim().split("\\s+") : new String[0];
        boolean ownLoader = java.util.Arrays.asList(how).contains("loader=3");
        java.lang.classfile.ClassModel cm = cf.parse(classDataConstants(cf, cf.parse(original)));
        if (ownLoader) cm = cf.parse(loaderAsked(cf, cm));
        String name = cm.thisClass().asInternalName();
        byte[] renamed = jdk.internal.classfile.components.ClassRemapper.of(rename).remapClass(cf, cm);
        ClassInfo c = classes.addRuntime(renamed);
        c.definePieces = Proxies.pieces(original, name);
        c.definedAs = name;
        c.definedGroup = group;
        c.definedKey = key;
        for (String word : how) {
            if (word.equals("hidden")) c.definedHidden = true;
            else if (word.startsWith("nestmate=")) c.definedHost = word.substring(9);
            else if (word.startsWith("module=")) c.module = word.substring(7);
            else if (word.startsWith("loader=")) c.definedLoader = Integer.parseInt(word.substring(7));
        }
        useClass(c.name);
        if (!c.isInterface && !c.isAbstract) instantiate(c);
        needInit(c);
        for (MethodInfo m : c.methods.values()) {
            need(m);
            if (!m.isAbstract() && !m.isStatic() && !m.isPrivate() && !m.name.startsWith("<")) virtualSite(m);
        }
    }

    /**
     * The class file of a class of a loader of the program's, with a call of
     * {@code ModelLoading.resolve} before every instruction that names another class: a JVM
     * asks the loader for that class when the instruction is first executed (tools/rt).
     */
    private static byte[] loaderAsked(java.lang.classfile.ClassFile cf, java.lang.classfile.ClassModel cm) {
        java.lang.constant.ClassDesc self = cm.thisClass().asSymbol();
        java.lang.constant.ClassDesc helper = java.lang.constant.ClassDesc.ofInternalName(MODEL_LOADING);
        java.lang.classfile.CodeTransform ct = (cb, e) -> {
            java.lang.constant.ClassDesc named = switch (e) {
                case java.lang.classfile.instruction.FieldInstruction f -> f.owner().asSymbol();
                case InvokeInstruction i -> i.owner().asSymbol();
                case java.lang.classfile.instruction.NewObjectInstruction n -> n.className().asSymbol();
                case java.lang.classfile.instruction.NewReferenceArrayInstruction a -> a.componentType().asSymbol();
                case java.lang.classfile.instruction.NewMultiArrayInstruction m -> m.arrayType().asSymbol();
                case java.lang.classfile.instruction.TypeCheckInstruction t -> t.type().asSymbol();
                case java.lang.classfile.instruction.ConstantInstruction.LoadConstantInstruction lc
                    when lc.constantValue() instanceof java.lang.constant.ClassDesc cd -> cd;
                default -> null;
            };
            while (named != null && named.isArray()) named = named.componentType();
            if (named != null && !named.isPrimitive() && !named.equals(self)) {
                String d = named.descriptorString();
                cb.ldc(self).ldc(d.substring(1, d.length() - 1).replace('/', '.'))
                    .invokestatic(helper, "resolve", java.lang.constant.MethodTypeDesc.of(java.lang.constant.ConstantDescs.CD_void,
                        java.lang.constant.ConstantDescs.CD_Class, java.lang.constant.ConstantDescs.CD_String));
            }
            cb.with(e);
        };
        return cf.transformClass(cm, java.lang.classfile.ClassTransform.transformingMethodBodies(ct));
    }

    /**
     * The class file with every {@code ldc} of a method type, a method handle or a dynamic
     * constant written out as the calls by which a JVM resolves it (tools/rt:
     * java.lang.invoke.ModelConstants).
     */
    private static byte[] classDataConstants(java.lang.classfile.ClassFile cf, java.lang.classfile.ClassModel cm) {
        java.lang.constant.ClassDesc self = cm.thisClass().asSymbol();
        Map<java.lang.constant.DynamicConstantDesc<?>, Integer> numbers = new HashMap<>();
        java.lang.classfile.CodeTransform ct = (cb, e) -> {
            if (e instanceof java.lang.classfile.instruction.ConstantInstruction.LoadConstantInstruction lc
                    && (lc.constantValue() instanceof java.lang.constant.DynamicConstantDesc<?>
                        || lc.constantValue() instanceof java.lang.constant.MethodTypeDesc
                        || lc.constantValue() instanceof java.lang.constant.DirectMethodHandleDesc)) {
                constantCode(cb, self, lc.constantValue(), numbers, false);
                return;
            }
            cb.with(e);
        };
        return cf.transformClass(cm, java.lang.classfile.ClassTransform.transformingMethodBodies(ct));
    }

    /** Code that leaves the constant on the stack ({@code boxed}: as an object, a number in its wrapper). */
    private static void constantCode(java.lang.classfile.CodeBuilder cb, java.lang.constant.ClassDesc self, java.lang.constant.ConstantDesc v,
                                     Map<java.lang.constant.DynamicConstantDesc<?>, Integer> numbers, boolean boxed) {
        java.lang.constant.ClassDesc helper = java.lang.constant.ClassDesc.ofInternalName(MODEL_CONSTANTS);
        java.lang.constant.ClassDesc cls = java.lang.constant.ConstantDescs.CD_Class;
        java.lang.constant.ClassDesc str = java.lang.constant.ConstantDescs.CD_String;
        java.lang.constant.ClassDesc obj = java.lang.constant.ConstantDescs.CD_Object;
        java.lang.constant.ClassDesc mh = java.lang.constant.ConstantDescs.CD_MethodHandle;
        java.lang.constant.ClassDesc mt = java.lang.constant.ConstantDescs.CD_MethodType;
        java.lang.constant.ClassDesc cdInt = java.lang.constant.ConstantDescs.CD_int;
        switch (v) {
            case java.lang.constant.ClassDesc c -> {
                if (c.isPrimitive()) {
                    cb.getstatic(wrapper(c), "TYPE", cls);
                } else {
                    cb.ldc(c);
                }
            }
            case java.lang.constant.MethodTypeDesc t ->
                cb.ldc(self).ldc(t.descriptorString()).invokestatic(helper, "methodType", java.lang.constant.MethodTypeDesc.of(mt, cls, str));
            case java.lang.constant.DirectMethodHandleDesc h -> {
                cb.ldc(self).loadConstant(h.refKind());
                constantCode(cb, self, h.owner(), numbers, true);
                cb.ldc(h.methodName());
                // (a field's type, or a method's descriptor)
                String d = h.lookupDescriptor();
                if (d.startsWith("(")) constantCode(cb, self, java.lang.constant.MethodTypeDesc.ofDescriptor(d), numbers, true);
                else constantCode(cb, self, java.lang.constant.ClassDesc.ofDescriptor(d), numbers, true);
                cb.invokestatic(helper, "methodHandle", java.lang.constant.MethodTypeDesc.of(mh, cls, cdInt, cls, str, obj));
            }
            case java.lang.constant.DynamicConstantDesc<?> d -> {
                int index = numbers.computeIfAbsent(d, k -> numbers.size());
                cb.ldc(self).loadConstant(index);
                constantCode(cb, self, d.bootstrapMethod(), numbers, true);
                cb.ldc(d.constantName());
                constantCode(cb, self, d.constantType(), numbers, true);
                cb.loadConstant(d.bootstrapArgs().length).anewarray(obj);
                for (int a = 0; a < d.bootstrapArgs().length; a++) {
                    cb.dup().loadConstant(a);
                    constantCode(cb, self, d.bootstrapArgs()[a], numbers, true);
                    cb.aastore();
                }
                cb.invokestatic(helper, "dynamic", java.lang.constant.MethodTypeDesc.of(obj, cls, cdInt, mh, str, cls, obj.arrayType()));
                java.lang.constant.ClassDesc type = d.constantType();
                if (!type.isPrimitive()) {
                    cb.checkcast(type);
                } else {
                    // (the wrapper's value; boxed again below if an object is wanted)
                    java.lang.constant.ClassDesc w = wrapper(type);
                    cb.checkcast(w);
                    if (!boxed) {
                        cb.invokevirtual(w, type.displayName() + "Value", java.lang.constant.MethodTypeDesc.of(type));
                    }
                }
            }
            case Integer n -> { cb.loadConstant(n); if (boxed) box(cb, java.lang.constant.ConstantDescs.CD_int); }
            case Long n -> { cb.loadConstant(n); if (boxed) box(cb, java.lang.constant.ConstantDescs.CD_long); }
            case Float n -> { cb.loadConstant(n); if (boxed) box(cb, java.lang.constant.ConstantDescs.CD_float); }
            case Double n -> { cb.loadConstant(n); if (boxed) box(cb, java.lang.constant.ConstantDescs.CD_double); }
            case String t -> cb.ldc(t);
            default -> throw new IllegalStateException("a constant of an unknown kind: " + v);
        }
    }

    private static java.lang.constant.ClassDesc wrapper(java.lang.constant.ClassDesc primitive) {
        return java.lang.constant.ClassDesc.of("java.lang." + switch (primitive.descriptorString()) {
            case "I" -> "Integer"; case "J" -> "Long"; case "F" -> "Float"; case "D" -> "Double"; case "Z" -> "Boolean";
            case "B" -> "Byte"; case "S" -> "Short"; case "C" -> "Character"; default -> "Void";
        });
    }

    private static void box(java.lang.classfile.CodeBuilder cb, java.lang.constant.ClassDesc primitive) {
        java.lang.constant.ClassDesc w = wrapper(primitive);
        cb.invokestatic(w, "valueOf", java.lang.constant.MethodTypeDesc.of(w, primitive));
    }

    /** Make the proxy classes generated so far part of the program. */
    private void proxyClasses() {
        definedClasses();
        if (openProxySite && !openProxyDone) {
            openProxyDone = true;
            Set<String> seen = new java.util.LinkedHashSet<>();
            for (String cn : classes.subjectClassNames()) {
                ClassInfo c = classes.get(cn);
                if (c.isInterface && !c.cm.flags().has(AccessFlag.ANNOTATION)) seen.add(cn);
                else if (!c.isInterface && !c.interfaceNames.isEmpty()) seen.add(String.join(",", c.interfaceNames));
            }
            for (String key : seen) proxies.proxyFor(List.of(key.split(",")));
        }
        for (ClassInfo pc : proxies.takeFresh()) {
            useClass(pc.name);
            instantiate(pc);
            needInit(pc);
            for (MethodInfo m : pc.methods.values()) need(m);
        }
    }

    /** While a method is transcribed: do its string constants count as names of classes it may load? */
    private boolean namesClasses;

    /**
     * Classes of the JDK whose string constants name the classes that implement a service: the
     * tables of the security providers (algorithm -> implementation class), from which
     * {@code Provider.Service.newInstance} loads a class by name when the algorithm is asked for.
     */
    private static final Set<String> NAMING = Set.of();

    /** The tables of the security providers: their string constants are all the algorithms there are. */
    private static final Set<String> PROVIDER_TABLES = Set.of("sun/security/provider/SunEntries", "com/sun/crypto/provider/SunJCE",
        "sun/security/rsa/SunRsaSignEntries", "sun/security/ec/SunEC", "sun/security/ssl/SunJSSE");

    private Map<String, List<String>> servicesByName;
    private final Map<String, String> providerOfImpl = new HashMap<>();
    private final Set<String> providersSeen = new java.util.HashSet<>();
    private final Set<String> algorithmsSeen = new java.util.HashSet<>();

    /**
     * A string constant given to a {@code getInstance} that names an algorithm of a security
     * provider of this JDK
     * ({@code MessageDigest.getInstance("SHA-256")}, {@code Cipher.getInstance("AES/CBC/PKCS5Padding")}):
     * the provider finds the implementation in its table of names, by the class's name
     * ({@code Provider.Service.newInstance}).  The classes that implement an algorithm of that
     * name for that kind of service (the class whose {@code getInstance} it is: in any provider,
     * under the name or an alias) become part of the program, with their public constructors.  The providers' own tables do not count: they name every algorithm.
     * An algorithm whose name the program computes is reported by the model as a class that is
     * not part of the translated program.
     */
    private void algorithmNamedBy(String s, String type, ClassInfo owner) {
        if (s.isEmpty() || s.length() > 60 || PROVIDER_TABLES.contains(owner.name) || !algorithmsSeen.add(type + " " + s)) return;
        if (servicesByName == null) {
            servicesByName = new HashMap<>();
            for (java.security.Provider p : java.security.Security.getProviders()) {
                for (java.security.Provider.Service sv : p.getServices()) {
                    providerOfImpl.put(sv.getClassName(), p.getClass().getName().replace('.', '/'));
                    servicesByName.computeIfAbsent(sv.getType() + " " + sv.getAlgorithm().toUpperCase(java.util.Locale.ROOT), k -> new ArrayList<>())
                        .add(sv.getClassName());
                    // (the aliases are entries "Alg.Alias.<type>.<alias>" of the provider)
                    for (Map.Entry<Object, Object> e : p.entrySet()) {
                        String key = String.valueOf(e.getKey());
                        String prefix = "Alg.Alias." + sv.getType() + ".";
                        if (key.startsWith(prefix) && String.valueOf(e.getValue()).equalsIgnoreCase(sv.getAlgorithm())) {
                            servicesByName.computeIfAbsent(sv.getType() + " " + key.substring(prefix.length()).toUpperCase(java.util.Locale.ROOT),
                                k -> new ArrayList<>()).add(sv.getClassName());
                        }
                    }
                }
            }
        }
        // (a transformation names the algorithm first: AES/CBC/PKCS5Padding)
        String alg = s.indexOf('/') > 0 ? s.substring(0, s.indexOf('/')) : s;
        for (String name : new String[] {s, alg}) {
            List<String> impls = servicesByName.get(type + " " + name.toUpperCase(java.util.Locale.ROOT));
            if (impls == null) continue;
            for (String cn : impls) {
                ClassInfo c = classes.get(cn.replace('.', '/'));
                if (c == null || c.hidden || c.isInterface || c.isAbstract) continue;
                // (its provider, if the JDK loads that one as a service)
                String prov = providerOfImpl.get(cn);
                if (prov != null && providersSeen.add(prov)) serviceClasses(List.of(prov));
                useClass(c.name);
                needInit(c);
                for (MethodInfo m : c.methods.values()) {
                    if (m.name.equals("<init>") && m.is(AccessFlag.PUBLIC)) {
                        instantiate(c);
                        need(m);
                    }
                }
            }
        }
    }

    /** The kinds of services of the security API (the classes with a getInstance). */
    private static final List<String> ENGINES = List.of("Cipher", "AlgorithmParameters", "SecretKeyFactory", "Mac", "MessageDigest",
        "KeyFactory", "KeyPairGenerator", "Signature", "KeyAgreement", "KeyGenerator", "SecureRandom", "CertificateFactory", "KeyStore",
        "AlgorithmParameterGenerator", "KDF", "KEM", "TrustManagerFactory", "KeyManagerFactory", "SSLContext");

    /** ... whether it is the base name given to ResourceBundle.getBundle. */
    private boolean constantForBundle;

    /**
     * The classes of a resource bundle named by a constant: the base name and its variants for
     * the root locale and English (the languages the model has locale data for by default)
     * and for the languages the subject names.
     */
    private void bundleNamedBy(String base) {
        boolean was = namesClasses;
        namesClasses = true;
        List<String> langs = new ArrayList<>(List.of("", "_en", "_en_US"));
        for (String l : localesNamed) langs.add("_" + l);
        for (String suffix : langs) classNamedBy(base + suffix);
        namesClasses = was;
    }

    private final Map<String, Set<String>> nestEnginesMemo = new HashMap<>();

    /**
     * The kinds of security services that the methods of a class's nest (the class and its
     * member classes) ask for by name ({@code X.getInstance}).  A name the subject keeps in a
     * table, or chooses between constants, is still one of the nest's string constants: each
     * of them that names an algorithm of such a kind makes its implementations part of the
     * program.
     */
    private Set<String> nestEngines(ClassInfo c) {
        String hostName = c.hidden ? c.host().name : c.nestHost();
        ClassInfo host = hostName == null ? c : classes.get(hostName);
        if (host == null) host = c;
        final ClassInfo h = host;
        Set<String> memo = nestEnginesMemo.get(h.name);
        if (memo != null) return memo;
        List<ClassInfo> nest = new ArrayList<>();
        nest.add(h);
        h.cm.findAttribute(java.lang.classfile.Attributes.nestMembers()).ifPresent(a -> {
            for (var m : a.nestMembers()) {
                ClassInfo mc = classes.get(m.asInternalName());
                if (mc != null) nest.add(mc);
            }
        });
        Set<String> out = new java.util.TreeSet<>();
        for (ClassInfo n : nest) {
            for (MethodInfo m : n.methods.values()) {
                Optional<CodeModel> code = m.mm.code();
                if (code.isEmpty()) continue;
                for (CodeElement e : code.get().elementList()) {
                    if (e instanceof InvokeInstruction x && x.name().stringValue().equals("getInstance")) {
                        String on = x.owner().asInternalName();
                        String simple = on.substring(on.lastIndexOf('/') + 1);
                        if (ENGINES.contains(simple)) out.add(simple);
                    }
                }
            }
        }
        nestEnginesMemo.put(h.name, out);
        return out;
    }

    /** While a string constant is transcribed: the class whose getInstance it is given to (its simple name), or null. */
    private String constantForGetInstance;
    /** ... and whether it is given to Locale.of, Locale.forLanguageTag or a constructor of Locale. */
    private boolean constantForLocale;
    private final Set<String> localesNamed = new java.util.HashSet<>();

    /** The constants of java.util.Locale and their languages. */
    private static final Map<String, String> LOCALE_CONSTANTS = Map.ofEntries(Map.entry("GERMANY", "de"), Map.entry("GERMAN", "de"),
        Map.entry("FRANCE", "fr"), Map.entry("FRENCH", "fr"), Map.entry("CANADA_FRENCH", "fr"), Map.entry("ITALY", "it"),
        Map.entry("ITALIAN", "it"), Map.entry("JAPAN", "ja"), Map.entry("JAPANESE", "ja"), Map.entry("KOREA", "ko"),
        Map.entry("KOREAN", "ko"), Map.entry("CHINA", "zh"), Map.entry("PRC", "zh"), Map.entry("CHINESE", "zh"),
        Map.entry("SIMPLIFIED_CHINESE", "zh"), Map.entry("TRADITIONAL_CHINESE", "zh"), Map.entry("TAIWAN", "zh"));

    /**
     * A language the subject names — by a constant of {@code java.util.Locale}, or by a string
     * given to {@code Locale.of}, {@code Locale.forLanguageTag} or a constructor of {@code Locale}:
     * its locale data (resource bundles of the module jdk.localedata, which the JDK finds by
     * name) becomes part of the program.  English and the root locale are in java.base.
     */
    private void localeNamed(String lang) {
        lang = lang.toLowerCase(java.util.Locale.ROOT);
        if (!lang.matches("[a-z]{2,3}") || lang.equals("en") || !localesNamed.add(lang)) return;
        pendingFamilies.add("locale " + lang);
    }
    private final Set<String> implicitDone = new java.util.HashSet<>();

    /**
     * The algorithms a program gets without naming them, when it uses the class that hands them
     * out: {@code new SecureRandom()} takes the first generator the providers have, or those of
     * the security property securerandom.strongAlgorithms; {@code KeyStore.getDefaultType},
     * {@code KeyManagerFactory.getDefaultAlgorithm} and {@code TrustManagerFactory.getDefaultAlgorithm}
     * read theirs from the security properties of the installation (conf/security/java.security).
     */
    private void implicitAlgorithms(ClassInfo engine) {
        String type = engine.name.substring(engine.name.lastIndexOf('/') + 1);
        String key = switch (type) {
            case "SecureRandom" -> "securerandom.strongAlgorithms";
            case "KeyStore" -> "keystore.type";
            case "KeyManagerFactory" -> "ssl.KeyManagerFactory.algorithm";
            case "TrustManagerFactory" -> "ssl.TrustManagerFactory.algorithm";
            default -> null;
        };
        if (key == null || !implicitDone.add(type)) return;
        if (type.equals("SecureRandom")) {
            for (java.security.Provider p : java.security.Security.getProviders()) {
                for (java.security.Provider.Service sv : p.getServices()) {
                    if (sv.getType().equals("SecureRandom")) algorithmNamedBy(sv.getAlgorithm(), type, engine);
                }
            }
        }
        java.nio.file.Path conf = java.nio.file.Path.of(System.getProperty("java.home"), "conf", "security", "java.security");
        try {
            java.util.Properties props = new java.util.Properties();
            try (java.io.Reader r = java.nio.file.Files.newBufferedReader(conf)) {
                props.load(r);
            }
            for (String token : props.getProperty(key, "").split("[,:\\s]+")) algorithmNamedBy(token, type, engine);
        } catch (java.io.IOException e) {
            // no such file: nothing is named
        }
    }

    private boolean pkcs12Done;

    /**
     * A PKCS #12 key store names the algorithms that protect it, and those of its keys and
     * certificates, in its own bytes (object identifiers), not in the program: with the key
     * store's class, the password-based algorithms the JDK has (parameters, key factories,
     * ciphers, MACs), every key factory and every certificate factory are part of the program.
     */
    private void pkcs12Algorithms(ClassInfo owner) {
        if (pkcs12Done) return;
        pkcs12Done = true;
        for (java.security.Provider p : java.security.Security.getProviders()) {
            for (java.security.Provider.Service sv : p.getServices()) {
                String a = sv.getAlgorithm();
                boolean pbe = a.startsWith("PBE") || a.startsWith("HmacPBE") || a.startsWith("PBKDF2") || a.startsWith("PBMAC");
                boolean take = switch (sv.getType()) {
                    case "AlgorithmParameters", "SecretKeyFactory", "Cipher", "Mac" -> pbe;
                    case "KeyFactory", "CertificateFactory" -> true;
                    default -> false;
                };
                if (take) algorithmNamedBy(a, sv.getType(), owner);
            }
        }
    }

    /** The protocols of the URLs the subject writes as constants ("https://..."): their handlers are part of the program. */
    private final Set<String> protocolsNamed = new java.util.TreeSet<>(List.of("file", "jar", "jrt"));
    private boolean urlHandlers;

    private void protocolNamedBy(String s) {
        java.util.regex.Matcher m = java.util.regex.Pattern.compile("^(https?|ftp|mailto|jmod):").matcher(s);
        if (m.find() && protocolsNamed.add(m.group(1)) && urlHandlers) urlHandlerClasses();
    }

    private void urlHandlerClasses() {
        boolean was = namesClasses;
        namesClasses = true;
        for (String protocol : protocolsNamed) classNamedBy("sun.net.www.protocol." + protocol + ".Handler");
        namesClasses = was;
    }

    /**
     * Packages of the JDK whose classes find their implementations by name wherever they are
     * (the XML APIs: javax.xml.parsers.FactoryFinder and its like get the name from another
     * class): a string constant of such a class that names a class counts as one.
     */
    private static boolean namingPackage(String owner) {
        // (not the XML signature library and its provider: tables of algorithms again)
        if (owner.startsWith("javax/xml/crypto/") || owner.startsWith("com/sun/org/apache/xml/internal/security/")) return false;
        return owner.startsWith("javax/xml/") || owner.startsWith("com/sun/org/apache/") || owner.startsWith("jdk/xml/internal/")
            || owner.startsWith("org/xml/sax/") || owner.startsWith("org/w3c/dom/")
            // (the factory of MBean servers makes its builder from a class it names: MBeanServerFactory.newBuilder)
            || owner.startsWith("javax/management/");
    }
    /** While a method of a class of {@link #NAMING} is transcribed. */
    private boolean serviceTable;

    /** Does the code look classes up by name (Class.forName, a class loader's loadClass)? */
    private static boolean looksUpClasses(CodeModel code) {
        for (CodeElement e : code.elementList()) {
            if (e instanceof InvokeInstruction x) {
                String owner = x.owner().asInternalName();
                String name = x.name().stringValue();
                if (owner.equals("java/lang/Class") && name.startsWith("forName")) return true;
                if (name.equals("loadClass") || name.equals("loadClassOrNull") || name.equals("findBootstrapClassOrNull")) return true;
            }
        }
        return false;
    }

    /** While a method is transcribed: does it create a ServiceLoader? */
    private boolean loadsServices;

    private static boolean createsServiceLoader(CodeModel code) {
        for (CodeElement e : code.elementList()) {
            if (e instanceof InvokeInstruction x && x.owner().asInternalName().equals("java/util/ServiceLoader")
                    && x.name().stringValue().startsWith("load")) {
                return true;
            }
        }
        return false;
    }

    /**
     * A class constant in a method that creates a ServiceLoader may be the service it asks
     * for.  The classes that the modules of the run-time image provide for that service are
     * then loaded by name and instantiated reflectively (through their public no-argument
     * constructor, or their static method {@code provider()}): they are part of the program.
     */
    private void serviceNamedBy(String internalName) {
        // (The security providers the JDK loads as services — XML signatures, LDAP, smart cards,
        // ... — are looked through for the one a name of the security properties asks for, and
        // each is made on the way (ProviderConfig.ProviderLoader.load): a search for an
        // algorithm that the first providers do not have gets there.  The classes of their
        // algorithms become part of the program with the algorithms that are named:
        // algorithmNamedBy.)
        List<String> impls = Image.providers().get(internalName.replace('/', '.'));
        if (impls == null) return;
        serviceClasses(impls);
    }

    private void serviceClasses(List<String> impls) {
        for (String impl : impls) {
            ClassInfo c = classes.get(impl);
            if (c == null || c.hidden) continue;
            useClass(c.name);
            needInit(c);
            MethodInfo provider = null;
            for (MethodInfo m : c.methods.values()) {
                if (m.name.equals("provider") && m.isStatic() && m.desc.startsWith("()")) provider = m;
            }
            if (provider != null) {
                need(provider);
            } else {
                MethodInfo init = c.declared("<init>", "()V");
                if (init != null && !c.isInterface && !c.isAbstract) {
                    instantiate(c);
                    need(init);
                }
            }
        }
    }

    /** Families of classes loaded by computed names that became loadable (see {@link #families}). */
    private final Deque<String> pendingFamilies = new ArrayDeque<>();

    /**
     * Classes the JDK loads under names it computes.  sun.util.resources.Bundles loads the
     * locale data of the JDK: resource bundle classes named after a base name and a locale
     * (sun.text.resources.cldr.FormatData_en).  Those in module java.base (the root locale
     * and English) become part of the program with their no-argument constructors, which is
     * how Bundles instantiates them; the bundles of other locales (module jdk.localedata) do
     * not, and a run that needs one is unsupported.
     */
    private void families() {
        while (!pendingFamilies.isEmpty()) {
            String f = pendingFamilies.poll();
            if (f.startsWith("locale ")) {
                // the locale data of a language the subject names (the module jdk.localedata):
                // the bundles of the language and of its countries
                String lang = f.substring(7);
                // (the services through which the JDK finds the bundles of other modules; the
                // classes that name them are not the ones that load them)
                for (String service : new String[] {"sun/util/resources/LocaleData$CommonResourceBundleProvider",
                                                    "sun/util/resources/LocaleData$SupplementaryResourceBundleProvider",
                                                    "sun/util/locale/provider/LocaleDataMetaInfo"}) {
                    serviceNamedBy(service);
                }
                for (String cn : new ArrayList<>(classes.available().keySet())) {
                    int slash = cn.lastIndexOf('/');
                    if (slash < 0) continue;
                    String pkg = cn.substring(0, slash);
                    if (!pkg.equals("sun/text/resources/cldr/ext") && !pkg.equals("sun/util/resources/cldr/ext")
                        && !pkg.equals("sun/text/resources/ext") && !pkg.equals("sun/util/resources/ext")) continue;
                    String simple = cn.substring(slash + 1);
                    if (!simple.endsWith("_" + lang) && !simple.contains("_" + lang + "_")) continue;
                    ClassInfo c = classes.get(cn);
                    if (c == null || c.isInterface || c.isAbstract || !c.isSubOf("java/util/ResourceBundle")) continue;
                    MethodInfo init = c.declared("<init>", "()V");
                    if (init == null) continue;
                    useClass(c.name);
                    needInit(c);
                    instantiate(c);
                    need(init);
                }
            }
            if (f.equals("locale data")) {
                for (String pkg : new String[] {"sun/text/resources", "sun/text/resources/cldr", "sun/util/resources",
                                                "sun/util/resources/cldr"}) {
                    for (String cn : classes.baseClassesIn(pkg)) {
                        ClassInfo c = classes.get(cn);
                        if (c == null || c.isInterface || c.isAbstract || !c.isSubOf("java/util/ResourceBundle")) continue;
                        MethodInfo init = c.declared("<init>", "()V");
                        if (init == null) continue;
                        useClass(c.name);
                        needInit(c);
                        instantiate(c);
                        need(init);
                    }
                }
            }
        }
    }

    private final Map<String, Boolean> nestLooksUp = new HashMap<>();

    /** Does a method of the class, or of a class of the same nest (JVMS 5.4.4), look classes up by name? */
    private boolean nestLooksUpClasses(ClassInfo c) {
        String hostName = c.hidden ? c.host().name : c.nestHost();
        ClassInfo host = hostName == null ? c : classes.get(hostName);
        if (host == null) host = c;
        final ClassInfo h = host;
        return nestLooksUp.computeIfAbsent(h.name, k -> {
            List<ClassInfo> nest = new ArrayList<>();
            nest.add(h);
            h.cm.findAttribute(java.lang.classfile.Attributes.nestMembers()).ifPresent(a -> {
                for (var m : a.nestMembers()) {
                    ClassInfo mc = classes.get(m.asInternalName());
                    if (mc != null) nest.add(mc);
                }
            });
            for (ClassInfo n : nest) {
                for (MethodInfo m : n.methods.values()) {
                    Optional<CodeModel> code = m.mm.code();
                    if (code.isPresent() && looksUpClasses(code.get())) return true;
                }
            }
            return false;
        });
    }

    /**
     * A string constant that is the name of a class is how code names a class it loads with
     * Class.forName: the class becomes part of the program, with its no-argument constructor
     * (what newInstance() calls).  Other names passed to Class.forName are unsupported.
     *
     * This holds for every string constant of the subject, and in the JDK for those of classes
     * in whose nest (the class and its member classes) a method looks a class up by name (the
     * JDK is full of class names in strings that are only loaded on paths the subject does not
     * take: look-and-feels, security providers).
     */
    private static final java.util.regex.Pattern TYPE_CLASS =
        java.util.regex.Pattern.compile("class=\"?([A-Za-z_$][\\w$]*(?:\\.[A-Za-z_$][\\w$]*)+)");

    private void classNamedBy(String s) {
        if (!namesClasses) return;
        if (!s.matches("[A-Za-z_$][\\w$]*(\\.[A-Za-z_$][\\w$]*)+")) return;
        ClassInfo c = classes.get(s.replace('.', '/'));
        if (c == null || c.hidden) return;
        useClass(c.name);
        needInit(c);
        MethodInfo init = c.declared("<init>", "()V");
        if (init != null && !c.isInterface && !c.isAbstract) {
            instantiate(c);
            need(init);
        }
        // the classes of the extensions of an X.509 certificate, which OIDMap's table names, are
        // made from an extension's bytes (CertificateExtensions.parseExtension:
        // getConstructor(Boolean.class, Object.class))
        if (transcribing != null && transcribing.startsWith("sun/security/x509/OIDMap.") && !c.isInterface && !c.isAbstract) {
            MethodInfo parse = c.declared("<init>", "(Ljava/lang/Boolean;Ljava/lang/Object;)V");
            if (parse != null) {
                instantiate(c);
                need(parse);
            }
        }
        // an implementation of a security service is made by its public constructor, with or
        // without the one parameter the service takes
        if (serviceTable && !c.isInterface && !c.isAbstract) {
            for (MethodInfo m : c.methods.values()) {
                if (m.name.equals("<init>") && m.is(java.lang.reflect.AccessFlag.PUBLIC)) {
                    instantiate(c);
                    need(m);
                }
            }
        }
    }

    private final Set<String> charsetsSeen = new java.util.HashSet<>();

    /**
     * A string constant that names a charset this JDK has ({@code Charset.forName("windows-1252")}):
     * the JDK finds the charset's class through a table of names, by the class's name.  The
     * class becomes part of the program, with its constructor without parameters.
     */
    private void charsetNamedBy(String s) {
        if (s.length() < 2 || s.length() > 40 || !s.matches("[A-Za-z0-9][A-Za-z0-9._:+-]*") || !charsetsSeen.add(s)) return;
        java.nio.charset.Charset cs;
        try {
            if (!java.nio.charset.Charset.isSupported(s)) return;
            cs = java.nio.charset.Charset.forName(s);
        } catch (IllegalArgumentException e) {
            return;
        }
        ClassInfo c = useClass(cs.getClass().getName().replace('.', '/'));
        if (c == null || !c.fromJdk) return;
        needInit(c);
        MethodInfo init = c.declared("<init>", "()V");
        if (init != null && !c.isAbstract) {
            instantiate(c);
            need(init);
        }
    }

    // ---- caller-sensitive methods ---------------------------------------------------

    private static final String GET_CALLER = "jdk/internal/reflect/Reflection.getCallerClass:()Ljava/lang/Class;";
    private final Map<String, Boolean> callerSensitive = new HashMap<>();
    /** key of a specialised method -> {the method it is a copy of, internal name of the caller's class}. */
    private final Map<String, Object[]> specs = new HashMap<>();
    private final Deque<MethodIr> pendingSpecs = new ArrayDeque<>();
    /** While a specialised copy is transcribed: the class its callers are in. */
    private String currentCaller;

    /** Does the method ask {@code Reflection.getCallerClass()} who called it? */
    private boolean isCallerSensitive(MethodInfo m) {
        return callerSensitive.computeIfAbsent(m.key(), k -> {
            Optional<CodeModel> code = m.mm.code();
            if (code.isEmpty() || Boot.PATCHES.containsKey(k)) return false;
            for (CodeElement e : code.get().elementList()) {
                if (e instanceof InvokeInstruction x && x.opcode() == Opcode.INVOKESTATIC
                    && (x.owner().asInternalName() + "." + x.name().stringValue() + ":" + x.type().stringValue()).equals(GET_CALLER)) {
                    return true;
                }
            }
            return false;
        });
    }

    /**
     * {@code Reflection.getCallerClass()} answers with the class of the method that called the
     * method asking.  The model's native methods do not see the call stack; but for a call
     * that names its target directly the answer is known when the program is translated: it is
     * the class the call instruction is in.  Such a call is directed to a copy of the target
     * in which the question is replaced by that class (one copy per calling class).  A class
     * generated for a lambda or method reference counts as the class it was generated for,
     * as the JDK arranges for caller-sensitive methods.
     */
    private MethodIr specialised(MethodInfo target, ClassInfo callerClass) {
        String caller = callerClass.host().name;
        String key = target.owner.name + "." + target.name + "$from$" + caller.replace('/', '_') + ":" + target.desc;
        MethodIr m = methods.get(key);
        if (m == null) {
            m = new MethodIr(target.owner.name, target.name + "$from$" + caller.replace('/', '_'), target.desc, target.owner.fromJdk);
            m.isStatic = target.isStatic();
            methods.put(key, m);
            specs.put(key, new Object[] {target, caller});
            pendingSpecs.add(m);
            useClass(target.owner.name);
        }
        return m;
    }

    // ---- one method -----------------------------------------------------------------

    private void transcribe(MethodInfo mi) {
        transcribeBody(ir(mi), mi, null);
    }

    /** Transcribe the code of {@code mi} into {@code m}; with {@code caller}, as the copy for callers in that class. */
    private void transcribeBody(MethodIr m, MethodInfo mi, String caller) {
        currentCaller = caller;
        ClassInfo owner = mi.owner;
        Optional<CodeModel> code = Boot.patch(mi.key()).or(() -> mi.mm.code());
        if (mi.key().startsWith("java/lang/invoke/LambdaForm$NamedFunction.invokeWithArguments:")) handleEngine();
        if (mi.key().startsWith("java/lang/invoke/ClassSpecializer$Factory.loadSpecies:")) speciesClasses();
        if (mi.key().startsWith("java/io/ObjectStreamClass.<init>:(Ljava/lang/Class;)V") && !serialization) {
            serialization = true;
            for (String cn : new ArrayList<>(instantiated)) {
                ClassInfo ic = classes.get(cn);
                if (ic != null) serialHooks(ic);
            }
        }
        transcribing = mi.key();
        if (code.isPresent()) proxySites(code.get(), owner);
        if (code.isPresent()) namedMembers(code.get(), owner);
        if (mi.key().startsWith("sun/reflect/annotation/AnnotationParser.annotationForMap:")) readsAnnotations = true;
        // The selector provider a program names with the system property
        // java.nio.channels.spi.SelectorProvider is found by its name: the model has the JDK's
        // portable one (poll(2)); the system's own (kqueue, epoll) are native code.
        if (mi.key().startsWith("java/nio/channels/spi/SelectorProvider$Holder.")) {
            boolean was = namesClasses;
            namesClasses = true;
            classNamedBy("sun.nio.ch.PollSelectorProvider");
            namesClasses = was;
        }
        // Charset.availableCharsets(): every charset this JDK has (their classes are found by
        // name, through the providers' tables)
        // (the XML serializer checks every encoding of its table of encodings, a resource)
        if (mi.key().startsWith("java/nio/charset/Charset.availableCharsets:")
                || mi.key().startsWith("com/sun/org/apache/xml/internal/serializer/Encodings$EncodingInfos.findCharsetNameFor:")) {
            for (String name : new java.util.TreeSet<>(java.nio.charset.Charset.availableCharsets().keySet())) charsetNamedBy(name);
        }
        namesClasses = !owner.fromJdk || nestLooksUpClasses(owner) || NAMING.contains(owner.name) || namingPackage(owner.name);
        // URL's default factory makes the name of a protocol's handler from the protocol
        // ("sun.net.www.protocol." + protocol + ".Handler")
        if (owner.name.equals("java/security/SecureRandom") || owner.name.equals("java/security/KeyStore")
            || owner.name.equals("javax/net/ssl/KeyManagerFactory") || owner.name.equals("javax/net/ssl/TrustManagerFactory")) {
            implicitAlgorithms(owner);
        }
        if (owner.name.equals("sun/security/pkcs12/PKCS12KeyStore")) pkcs12Algorithms(owner);
        if (mi.key().startsWith("java/net/URL$DefaultFactory.createURLStreamHandler:")) {
            // (those of the JDK's own URLs, and of the protocols the subject's URL constants name)
            urlHandlers = true;
            urlHandlerClasses();
        }
        serviceTable = NAMING.contains(owner.name);
        loadsServices = code.isPresent() && createsServiceLoader(code.get());
        // (the sound library asks for its providers — readers and writers of files, converters,
        // devices — through a method of its own that is given the service's class:
        // JDK13Services.getProviders)
        loadsServices |= owner.name.equals("javax/sound/sampled/AudioSystem") || owner.name.equals("javax/sound/midi/MidiSystem");
        if (INTRINSICS.contains(m.key()) || INEXACT_MATH.contains(m.key())) {
            m.isNative = true;
            m.isModelled = true;
            m.inProgram = true;
            return;
        }
        // (Object's constructor in a program with finalizers: finalizersModel)
        if (finalizers && m.key().equals("java/lang/Object.<init>:()V")) {
            m.isNative = true;
            m.isModelled = true;
            m.inProgram = true;
            return;
        }
        if (code.isEmpty()) {
            if (mi.is(AccessFlag.NATIVE)) {
                m.isNative = true;
                m.isModelled = modelledNative(m.key());
                m.inProgram = true;
                // objects the model's native creates
                for (String[] made : new String[][] {
                        {"java/lang/Class.getDeclaredFields0:", "java/lang/reflect/Field"},
                        {"java/lang/Class.getDeclaredConstructors0:", "java/lang/reflect/Constructor"},
                        {"java/lang/Class.getDeclaredMethods0:", "java/lang/reflect/Method"},
                        {"java/lang/Class.getRecordComponents0:", "java/lang/reflect/RecordComponent"},
                        {"java/lang/Class.getConstantPool:", "jdk/internal/reflect/ConstantPool"},
                        {"java/lang/reflect/Executable.getParameters0:", "java/lang/reflect/Parameter"},
                        {"java/lang/Class.getRecordComponents0:", "java/lang/reflect/Method"},
                        // Array.get boxes a primitive element
                        {"java/lang/reflect/Array.get:", "java/lang/Boolean"}, {"java/lang/reflect/Array.get:", "java/lang/Byte"},
                        {"java/lang/reflect/Array.get:", "java/lang/Character"}, {"java/lang/reflect/Array.get:", "java/lang/Short"},
                        {"java/lang/reflect/Array.get:", "java/lang/Integer"}, {"java/lang/reflect/Array.get:", "java/lang/Long"},
                        {"java/lang/reflect/Array.get:", "java/lang/Float"}, {"java/lang/reflect/Array.get:", "java/lang/Double"}}) {
                    if (m.key().startsWith(made[0])) {
                        ClassInfo f = useClass(made[1]);
                        if (f != null) instantiate(f);
                    }
                }
                if (m.key().startsWith("java/lang/ClassLoader.defineClass1:") || m.key().startsWith("java/lang/ClassLoader.defineClass0:")) {
                    definesClasses = true;
                    proxyClasses();
                }
                if (m.key().startsWith("java/lang/StackStreamFactory$AbstractStackWalker.callStackWalk:")) {
                    // what the JVM calls with the first frames of a walk; the objects it puts in the frames
                    MethodInfo walk = owner.declared("doStackWalk", "(JIIII)Ljava/lang/Object;");
                    if (walk != null) need(walk);
                    ClassInfo r = useClass("java/lang/invoke/ResolvedMethodName");
                    if (r != null) instantiate(r);
                    // (the JDK makes the frame objects by their constructor, found by reflection)
                    for (String fc : new String[] {"java/lang/StackFrameInfo", "java/lang/ClassFrameInfo"}) {
                        ClassInfo f = useClass(fc);
                        MethodInfo init = f == null ? null : f.declared("<init>", "(Ljava/lang/StackWalker;)V");
                        if (init != null) {
                            instantiate(f);
                            need(init);
                        }
                    }
                }
                if (m.key().equals("java/lang/Thread.start0:()V")) {
                    // what the JVM calls on a started thread: run(), then exit(); for an
                    // exception run() does not catch, dispatchUncaughtException
                    MethodInfo run = owner.declared("run", "()V");
                    if (run != null) virtualSite(run);
                    for (String[] nd : new String[][] {{"exit", "()V"}, {"dispatchUncaughtException", "(Ljava/lang/Throwable;)V"}}) {
                        MethodInfo x = owner.declared(nd[0], nd[1]);
                        if (x != null) need(x);
                    }
                }
                if (m.key().startsWith("java/lang/Class.getDeclaredMethods0:") || m.key().startsWith("java/lang/Class.getDeclaredConstructors0:")
                        || m.key().startsWith("java/lang/Class.getRecordComponents0:")) {
                    reflection = true;
                    reflectiveRoots();
                }
            }
            return;                                  // abstract: no definition
        }
        if (owner.fromJdk) {
            if (libraryCount >= libraryBudget) {
                libraryOmitted++;
                return;
            }
            libraryCount++;
        }
        m.inProgram = true;
        CodeAttribute ca = (CodeAttribute) code.get();
        m.maxLocals = ca.maxLocals();

        // pass 1: label -> instruction index
        Map<Label, Integer> labelIdx = new HashMap<>();
        List<Instruction> instrs = new ArrayList<>();
        List<Integer> lines = new ArrayList<>();
        List<Integer> offsets = new ArrayList<>();
        int curLine = -1;
        int offset = 0;
        for (CodeElement e : code.get().elementList()) {
            if (e instanceof LabelTarget lt) {
                labelIdx.put(lt.label(), instrs.size());
            } else if (e instanceof LineNumber ln) {
                curLine = ln.line();
            } else if (e instanceof Instruction ins) {
                instrs.add(ins);
                lines.add(curLine);
                offsets.add(offset);
                offset += ins.sizeInBytes();
            }
        }
        for (CodeElement e : code.get().elementList()) {
            if (e instanceof LocalVariable lv) {
                Integer s = labelIdx.get(lv.startScope());
                Integer t = labelIdx.get(lv.endScope());
                if (s != null && t != null) {
                    m.localNames.add(new Ir.LocalName(lv.slot(), s, t, lv.name().stringValue()));
                }
            }
        }
        // the exception table, in class-file order
        String badHandler = null;
        for (ExceptionCatch ec : code.get().exceptionHandlers()) {
            int s = labelIdx.get(ec.tryStart());
            int t = labelIdx.get(ec.tryEnd());
            int h = labelIdx.get(ec.handler());
            String ct = ec.catchType().map(ClassEntry::asInternalName).orElse(null);
            if (ct != null && useClass(ct) == null) badHandler = ct;
            m.handlers.add(new Ir.HandlerIr(s, t, h, ct));
        }

        // pass 2
        for (int idx = 0; idx < instrs.size(); idx++) {
            Ins out;
            // (is a string constant here the name given to a getInstance of the security API?)
            constantForGetInstance = null;
            constantForLocale = false;
            constantForBundle = false;
            for (int j = idx + 1; j < Math.min(instrs.size(), idx + 4); j++) {
                if (instrs.get(j) instanceof InvokeInstruction x && x.name().stringValue().equals("getInstance")) {
                    String on = x.owner().asInternalName();
                    constantForGetInstance = on.substring(on.lastIndexOf('/') + 1);
                }
                // (... or to the security library's own way to it, which keeps the bundles it has asked for)
                if (instrs.get(j) instanceof InvokeInstruction x && x.name().stringValue().equals("getBundle")
                        && (x.owner().asInternalName().equals("java/util/ResourceBundle")
                            || x.owner().asInternalName().equals("sun/security/util/ResourcesMgr"))) {
                    constantForBundle = true;
                }
                if (instrs.get(j) instanceof InvokeInstruction x && (x.owner().asInternalName().equals("java/util/Locale")
                        || x.owner().asInternalName().equals("java/util/Locale$Builder"))) {
                    constantForLocale = true;
                }
                // (the JDK's own code makes a URL of a constant: JceSecurity's "http://null.oracle.com/")
                if (owner.fromJdk && instrs.get(j) instanceof InvokeInstruction x && instrs.get(idx) instanceof ConstantInstruction ci
                        && ci.constantValue() instanceof String us
                        && (x.owner().asInternalName().equals("java/net/URL") || x.owner().asInternalName().equals("java/net/URI"))) {
                    protocolNamedBy(us);
                }
            }
            // new VarForm(X.class, ...): the VarHandle's implementation of each access mode is a
            // static method of X that the form finds by its name (VarForm.resolveMemberName)
            if (owner.fromJdk && instrs.get(idx) instanceof ConstantInstruction ci && ci.constantValue() instanceof ClassDesc cd
                    && cd.descriptorString().startsWith("Ljava/lang/invoke/VarHandle")) {
                for (int j = idx + 1; j < Math.min(instrs.size(), idx + 12); j++) {
                    if (instrs.get(j) instanceof InvokeInstruction x && x.owner().asInternalName().equals("java/lang/invoke/VarForm")
                            && x.name().stringValue().equals("<init>")) {
                        ClassInfo impl = useClass(cd.descriptorString().substring(1, cd.descriptorString().length() - 1));
                        for (ClassInfo k = impl; k != null && k.name.startsWith("java/lang/invoke/VarHandle"); k = k.superName == null ? null : classes.get(k.superName)) {
                            for (MethodInfo vm : k.methods.values()) {
                                if (vm.isStatic() && !vm.name.startsWith("<") && !vm.isPrivate() && vm.desc.startsWith("(Ljava/lang/invoke/VarHandle;")) need(vm);
                            }
                        }
                        break;
                    }
                }
            }
            // (a constant of Locale in the subject)
            if (!owner.fromJdk && instrs.get(idx) instanceof FieldInstruction fx && fx.opcode() == Opcode.GETSTATIC
                    && fx.owner().asInternalName().equals("java/util/Locale") && LOCALE_CONSTANTS.containsKey(fx.name().stringValue())) {
                localeNamed(LOCALE_CONSTANTS.get(fx.name().stringValue()));
            }
            try {
                out = convert(instrs.get(idx), labelIdx, m, owner);
            } catch (RuntimeException e) {
                throw new IllegalStateException("while transcribing " + m.key() + " instruction " + idx, e);
            }
            out.line = lines.get(idx);
            out.bci = offsets.get(idx);
            m.code.add(out);
        }
        if (mi.is(AccessFlag.SYNCHRONIZED)) synchronizedBody(m, owner);
        if (badHandler != null) {
            // a handler for a class that cannot be found would silently never catch
            m.handlers.clear();
            for (int idx = 0; idx < m.code.size(); idx++) {
                m.code.set(idx, Ins.unsupported("method with an exception handler for the unavailable class " + badHandler,
                    "class:unavailable"));
            }
        }
    }

    /**
     * JVMS §2.11.10: a synchronized method enters the monitor of its receiver (of the Class
     * object of its class, if static) when it is invoked and leaves it when it completes,
     * normally or by an exception.  The model has only the monitor instructions, so the body
     * is wrapped the way javac compiles a synchronized block: enter; before each return, exit;
     * and a handler for everything that exits and rethrows.
     */
    private void synchronizedBody(MethodIr m, ClassInfo owner) {
        int lock = m.maxLocals;
        m.maxLocals++;
        List<Ins> out = new ArrayList<>();
        if (m.isStatic) {
            out.add(typed(Op.ldc_class, "L" + owner.name + ";", "ldc"));
        } else {
            Ins a = Ins.of(Op.aload);
            a.n = 0;
            out.add(a);
        }
        out.add(Ins.of(Op.dup));
        Ins st = Ins.of(Op.astore);
        st.n = lock;
        out.add(st);
        out.add(Ins.of(Op.monitorenter));
        int start = out.size();
        int n = m.code.size();
        int[] map = new int[n + 1];
        for (int i = 0; i < n; i++) {
            map[i] = out.size();
            Ins x = m.code.get(i);
            if (x.isReturn()) {
                Ins ld = Ins.of(Op.aload);
                ld.n = lock;
                ld.line = x.line;
                Ins ex = Ins.of(Op.monitorexit);
                ex.line = x.line;
                out.add(ld);
                out.add(ex);
            }
            out.add(x);
        }
        map[n] = out.size();
        int handler = out.size();
        Ins ld = Ins.of(Op.aload);
        ld.n = lock;
        out.add(ld);
        out.add(Ins.of(Op.monitorexit));
        out.add(Ins.of(Op.athrow));
        for (Ins x : m.code) {
            if (x.isBranch() || x.isSwitch()) x.target = map[x.target];
            if (x.isSwitch()) for (int i = 0; i < x.targets.length; i++) x.targets[i] = map[x.targets[i]];
        }
        List<Ir.HandlerIr> hs = new ArrayList<>();
        for (Ir.HandlerIr h : m.handlers) hs.add(new Ir.HandlerIr(map[h.start()], map[h.stop()], map[h.target()], h.catchType()));
        hs.add(new Ir.HandlerIr(start, handler, handler, null));
        m.handlers.clear();
        m.handlers.addAll(hs);
        List<Ir.LocalName> ls = new ArrayList<>();
        for (Ir.LocalName l : m.localNames) ls.add(new Ir.LocalName(l.slot(), map[l.start()], map[l.end()], l.name()));
        m.localNames.clear();
        m.localNames.addAll(ls);
        m.code.clear();
        m.code.addAll(out);
    }

    // ---- one instruction ------------------------------------------------------------

    private static final Map<Opcode, Op> SIMPLE = new java.util.EnumMap<>(Opcode.class);
    static {
        Object[][] t = {
            {Opcode.POP, Op.pop}, {Opcode.POP2, Op.pop2}, {Opcode.DUP, Op.dup}, {Opcode.DUP_X1, Op.dup_x1},
            {Opcode.DUP_X2, Op.dup_x2}, {Opcode.DUP2, Op.dup2}, {Opcode.DUP2_X1, Op.dup2_x1},
            {Opcode.DUP2_X2, Op.dup2_x2}, {Opcode.SWAP, Op.swap},
            {Opcode.IADD, Op.iadd}, {Opcode.ISUB, Op.isub}, {Opcode.IMUL, Op.imul}, {Opcode.IDIV, Op.idiv},
            {Opcode.IREM, Op.irem}, {Opcode.INEG, Op.ineg}, {Opcode.ISHL, Op.ishl}, {Opcode.ISHR, Op.ishr},
            {Opcode.IUSHR, Op.iushr}, {Opcode.IAND, Op.iand}, {Opcode.IOR, Op.ior}, {Opcode.IXOR, Op.ixor},
            {Opcode.LADD, Op.ladd}, {Opcode.LSUB, Op.lsub}, {Opcode.LMUL, Op.lmul}, {Opcode.LDIV, Op.ldiv},
            {Opcode.LREM, Op.lrem}, {Opcode.LNEG, Op.lneg}, {Opcode.LSHL, Op.lshl}, {Opcode.LSHR, Op.lshr},
            {Opcode.LUSHR, Op.lushr}, {Opcode.LAND, Op.land}, {Opcode.LOR, Op.lor}, {Opcode.LXOR, Op.lxor},
            {Opcode.I2L, Op.i2l}, {Opcode.L2I, Op.l2i}, {Opcode.I2B, Op.i2b}, {Opcode.I2C, Op.i2c},
            {Opcode.I2S, Op.i2s}, {Opcode.LCMP, Op.lcmp}, {Opcode.ARRAYLENGTH, Op.arraylength},
            {Opcode.IALOAD, Op.iaload}, {Opcode.LALOAD, Op.laload}, {Opcode.BALOAD, Op.baload},
            {Opcode.CALOAD, Op.caload}, {Opcode.SALOAD, Op.saload}, {Opcode.AALOAD, Op.aaload},
            {Opcode.IASTORE, Op.iastore}, {Opcode.LASTORE, Op.lastore}, {Opcode.BASTORE, Op.bastore},
            {Opcode.CASTORE, Op.castore}, {Opcode.SASTORE, Op.sastore}, {Opcode.AASTORE, Op.aastore},
            {Opcode.FADD, Op.fadd}, {Opcode.FSUB, Op.fsub}, {Opcode.FMUL, Op.fmul}, {Opcode.FDIV, Op.fdiv},
            {Opcode.FREM, Op.frem}, {Opcode.FNEG, Op.fneg},
            {Opcode.DADD, Op.dadd}, {Opcode.DSUB, Op.dsub}, {Opcode.DMUL, Op.dmul}, {Opcode.DDIV, Op.ddiv},
            {Opcode.DREM, Op.drem}, {Opcode.DNEG, Op.dneg},
            {Opcode.I2F, Op.i2f}, {Opcode.I2D, Op.i2d}, {Opcode.L2F, Op.l2f}, {Opcode.L2D, Op.l2d},
            {Opcode.F2I, Op.f2i}, {Opcode.F2L, Op.f2l}, {Opcode.F2D, Op.f2d},
            {Opcode.D2I, Op.d2i}, {Opcode.D2L, Op.d2l}, {Opcode.D2F, Op.d2f},
            {Opcode.FCMPL, Op.fcmpl}, {Opcode.FCMPG, Op.fcmpg}, {Opcode.DCMPL, Op.dcmpl}, {Opcode.DCMPG, Op.dcmpg},
            {Opcode.FALOAD, Op.faload}, {Opcode.DALOAD, Op.daload},
            {Opcode.FASTORE, Op.fastore}, {Opcode.DASTORE, Op.dastore},
            {Opcode.MONITORENTER, Op.monitorenter}, {Opcode.MONITOREXIT, Op.monitorexit},
        };
        for (Object[] r : t) SIMPLE.put((Opcode) r[0], (Op) r[1]);
    }

    /** Descriptor of the type a ClassEntry names (it may name an array type). */
    private static String entryDesc(ClassEntry e) {
        String n = e.asInternalName();
        return n.startsWith("[") ? n : "L" + n + ";";
    }

    private Ins typed(Op op, String desc, String mn) {
        if (!useType(desc)) return Ins.unsupported(mn + " " + desc + " (class not available)", "class:unavailable");
        Ins o = Ins.of(op);
        o.ty = desc;
        return o;
    }

    private Ins convert(Instruction ins, Map<Label, Integer> labelIdx, MethodIr m, ClassInfo current) {
        Opcode opc = ins.opcode();
        String mn = opc.name().toLowerCase();
        switch (ins) {
            case NopInstruction x: return Ins.of(Op.nop);
            case ConstantInstruction x: {
                if (opc == Opcode.ACONST_NULL) return Ins.of(Op.aconst_null);
                ConstantDesc v = x.constantValue();
                if (v instanceof Integer i) {
                    Ins o = Ins.of(Op.iconst);
                    o.imm = i;
                    return o;
                }
                if (v instanceof Long l) {
                    Ins o = Ins.of(Op.lconst);
                    o.imm = l;
                    return o;
                }
                if (v instanceof Float f) {
                    // floatToIntBits: every NaN constant becomes the canonical NaN (the model has only one)
                    Ins o = Ins.of(Op.fconst);
                    o.imm = Float.floatToIntBits(f);
                    return o;
                }
                if (v instanceof Double d) {
                    Ins o = Ins.of(Op.dconst);
                    o.imm = Double.doubleToLongBits(d);
                    return o;
                }
                if (v instanceof String s) {
                    // (a string with an unpaired surrogate is no Lean string: by its code units)
                    Ins o = Ins.of(Ir.wellFormed(s) ? Op.ldc_str : Op.ldc_units);
                    o.s = s;
                    classNamedBy(s);
                    // (the class of what a type of content stands for, in its parameter:
                    // "image/x-java-image; class=java.awt.Image", DataFlavor)
                    if (s.contains("class=")) {
                        java.util.regex.Matcher inType = TYPE_CLASS.matcher(s);
                        while (inType.find()) classNamedBy(inType.group(1));
                    }
                    // (where it is given to a getInstance: algorithms have names like "Default",
                    // "Collection", "DOM", which are also just words)
                    if (constantForGetInstance != null) algorithmNamedBy(s, constantForGetInstance, current);
                    // (classes of the JDK that keep the names of the algorithms they ask for in
                    // constants and tables: key stores, the TLS implementation)
                    else if (current.fromJdk && (current.name.startsWith("sun/security/pkcs12/") || current.name.startsWith("sun/security/ssl/")
                                 || current.name.startsWith("com/sun/crypto/provider/"))
                             && s.matches("[A-Za-z][A-Za-z0-9_./-]{1,59}")) {
                        for (String type : ENGINES) algorithmNamedBy(s, type, current);
                    }
                    // (the subject's own tables of names: for the kinds of services its nest asks for)
                    else if (!current.fromJdk && s.matches("[A-Za-z][A-Za-z0-9_./-]{1,59}")) {
                        for (String type : nestEngines(current)) algorithmNamedBy(s, type, current);
                    }
                    // (the stylesheet compiler's table of the classes of its syntax tree: simple
                    // names, to which it adds its package)
                    if (current.name.equals("com/sun/org/apache/xalan/internal/xsltc/compiler/Parser") && s.matches("[A-Z][A-Za-z0-9]*")) {
                        classNamedBy("com.sun.org.apache.xalan.internal.xsltc.compiler." + s);
                    }
                    // (the TLS implementation makes the name of a cipher suite's key derivation
                    // function from the name of its hash: "HKDF-" + "SHA384")
                    if (current.fromJdk && current.name.startsWith("sun/security/ssl/") && s.equals("HKDF-")) {
                        for (java.security.Provider p : java.security.Security.getProviders()) {
                            for (java.security.Provider.Service sv : p.getServices()) {
                                if (sv.getType().equals("KDF") && sv.getAlgorithm().startsWith("HKDF-")) algorithmNamedBy(sv.getAlgorithm(), "KDF", current);
                            }
                        }
                    }
                    // ResourceBundle.getBundle("base.name"): the bundle's classes are found by name
                    if (constantForBundle) bundleNamedBy(s);
                    if (!current.fromJdk) {
                        charsetNamedBy(s);
                        protocolNamedBy(s);
                        if (constantForLocale) localeNamed(s.split("[-_]")[0]);
                    }
                    return o;
                }
                if (v instanceof ClassDesc cd) {
                    if (loadsServices && cd.descriptorString().startsWith("L")) {
                        serviceNamedBy(cd.descriptorString().substring(1, cd.descriptorString().length() - 1));
                    }
                    // (the XML libraries keep tables of classes that they instantiate by reflection:
                    // the functions of XPath, ...)
                    if (namingPackage(current.name) && cd.descriptorString().startsWith("L")) {
                        ClassInfo lc = classes.get(cd.descriptorString().substring(1, cd.descriptorString().length() - 1));
                        MethodInfo init = lc == null || lc.isInterface || lc.isAbstract ? null : lc.declared("<init>", "()V");
                        if (init != null && namingPackage(lc.name)) {
                            instantiate(lc);
                            need(init);
                        }
                    }
                    return typed(Op.ldc_class, cd.descriptorString(), mn);
                }
                return Ins.unsupported(mn + " of a method handle, method type or dynamic constant", "indy:constant");
            }
            case LoadInstruction x:
                return local(x.typeKind(), x.slot(), Op.iload, Op.lload, Op.fload, Op.dload, Op.aload, mn);
            case StoreInstruction x:
                return local(x.typeKind(), x.slot(), Op.istore, Op.lstore, Op.fstore, Op.dstore, Op.astore, mn);
            case IncrementInstruction x: {
                Ins o = Ins.of(Op.iinc);
                o.n = x.slot();
                o.imm = x.constant();
                return o;
            }
            case StackInstruction x: return simple(opc, mn);
            case OperatorInstruction x: return simple(opc, mn);
            case ConvertInstruction x: return simple(opc, mn);
            case ArrayLoadInstruction x: return simple(opc, mn);
            case ArrayStoreInstruction x: return simple(opc, mn);
            case MonitorInstruction x: return simple(opc, mn);
            case BranchInstruction x: {
                int t = labelIdx.get(x.target());
                String name = opc.name();
                if (name.endsWith("_W")) name = name.substring(0, name.length() - 2);
                Ins o;
                if (name.equals("GOTO")) {
                    o = Ins.of(Op.goto_);
                } else if (name.equals("IFNULL")) {
                    o = Ins.of(Op.ifnull);
                } else if (name.equals("IFNONNULL")) {
                    o = Ins.of(Op.ifnonnull);
                } else if (name.startsWith("IF_ICMP")) {
                    o = Ins.of(Op.if_icmp);
                    o.s = name.substring(7).toLowerCase();
                } else if (name.startsWith("IF_ACMP")) {
                    o = Ins.of(Op.if_acmp);
                    o.flag = name.endsWith("EQ");
                } else if (name.startsWith("IF")) {
                    o = Ins.of(Op.if_);
                    o.s = name.substring(2).toLowerCase();
                } else {
                    return Ins.unsupported(mn + " (not valid in class files of version 51 and later)", "jsr");
                }
                o.target = t;
                return o;
            }
            case TableSwitchInstruction x: return sw(Op.tableswitch, x.cases(), x.defaultTarget(), labelIdx);
            case LookupSwitchInstruction x: return sw(Op.lookupswitch, x.cases(), x.defaultTarget(), labelIdx);
            case ReturnInstruction x:
                switch (x.typeKind()) {
                    case VOID: return Ins.of(Op.return_);
                    case INT: case BOOLEAN: case BYTE: case CHAR: case SHORT: {
                        // JVMS 6.5 ireturn: the value is narrowed to the declared return type
                        Ins o = Ins.of(Op.ireturn);
                        String rt = m.desc.substring(m.desc.indexOf(')') + 1);
                        o.s = rt.equals("Z") ? "bool" : rt.equals("B") ? "byte" : rt.equals("C") ? "char"
                            : rt.equals("S") ? "short" : "int";
                        return o;
                    }
                    case LONG: return Ins.of(Op.lreturn);
                    case FLOAT: return Ins.of(Op.freturn);
                    case DOUBLE: return Ins.of(Op.dreturn);
                    default: return Ins.of(Op.areturn);
                }
            case NewPrimitiveArrayInstruction x: {
                if (x.typeKind() == TypeKind.LONG) return Ins.of(Op.newarray_long);
                if (x.typeKind() == TypeKind.DOUBLE) return Ins.of(Op.newarray_double);
                Ins o = Ins.of(Op.newarray);
                o.s = Ir.elemKind(x.typeKind().upperBound().descriptorString().charAt(0));
                return o;
            }
            case NewReferenceArrayInstruction x: return typed(Op.anewarray, entryDesc(x.componentType()), mn);
            case NewMultiArrayInstruction x: {
                Ins o = typed(Op.multianewarray, entryDesc(x.arrayType()), mn);
                o.n = x.dimensions();
                return o;
            }
            case TypeCheckInstruction x:
                return typed(opc == Opcode.CHECKCAST ? Op.checkcast : Op.instanceof_, entryDesc(x.type()), mn);
            case NewObjectInstruction x: {
                String cn = x.className().asInternalName();
                ClassInfo c = useClass(cn);
                if (c == null) return Ins.unsupported("new " + cn + " (class not available)", "class:unavailable");
                if (c.isInterface || c.isAbstract) {
                    return Ins.unsupported("new " + cn + " (not instantiable: InstantiationError)", "linkage");
                }
                instantiate(c);
                needInit(c);
                Ins o = Ins.of(Op.new_);
                o.cls = cn;
                return o;
            }
            case ThrowInstruction x: return Ins.of(Op.athrow);
            case FieldInstruction x: return field(x, opc, mn);
            case InvokeDynamicInstruction x: {
                String what = "invokedynamic " + x.bootstrapMethod().owner().displayName() + "."
                    + x.bootstrapMethod().methodName();
                if (!Desugar.handles(x)) return Ins.unsupported(what, "indy:other");
                try {
                    // the call site becomes a call of a static method of a generated class
                    int n = indyCount.merge(current.name, 1, Integer::sum);
                    Desugar.Site site = Desugar.site(current.name + "$$Indy$" + n, x, cn -> {
                        ClassInfo ci = classes.get(cn);
                        return ci == null ? null : ci.simpleName();
                    });
                    classes.addSynthetic(site.classBytes(), current.fromJdk);
                    return invokeRef(Opcode.INVOKESTATIC, site.cls(), site.name(), site.desc(), false, current);
                } catch (Desugar.Unsupported e) {
                    return Ins.unsupported(what + " (" + e.getMessage() + ")", "indy:other");
                }
            }
            case InvokeInstruction x: {
                String key = x.owner().asInternalName() + "." + x.name().stringValue() + ":" + x.type().stringValue();
                if (currentCaller != null && key.equals(GET_CALLER)) return typed(Op.ldc_class, "L" + currentCaller + ";", "ldc");
                return invokeRef(opc, x.owner().asInternalName(), x.name().stringValue(), x.type().stringValue(),
                    x.isInterface(), current);
            }
            default: return Ins.unsupported(mn, "other");
        }
    }

    private static Ins local(TypeKind k, int slot, Op i, Op l, Op f, Op d, Op a, String mn) {
        Op op;
        switch (k) {
            case INT: case BOOLEAN: case BYTE: case CHAR: case SHORT: op = i; break;
            case LONG: op = l; break;
            case FLOAT: op = f; break;
            case DOUBLE: op = d; break;
            case REFERENCE: op = a; break;
            default: return Ins.unsupported(mn, "other");
        }
        Ins o = Ins.of(op);
        o.n = slot;
        return o;
    }

    private static Ins simple(Opcode opc, String mn) {
        Op op = SIMPLE.get(opc);
        if (op != null) return Ins.of(op);
        return Ins.unsupported(mn, "other");
    }

    private static Ins sw(Op op, List<SwitchCase> cases, Label def, Map<Label, Integer> labelIdx) {
        Ins o = Ins.of(op);
        o.target = labelIdx.get(def);
        o.keys = new int[cases.size()];
        o.targets = new int[cases.size()];
        for (int i = 0; i < cases.size(); i++) {
            o.keys[i] = cases.get(i).caseValue();
            o.targets[i] = labelIdx.get(cases.get(i).target());
        }
        return o;
    }

    private Ins field(FieldInstruction x, Opcode opc, String mn) {
        return fieldRef(opc, x.owner().asInternalName(), x.name().stringValue(), x.type().stringValue());
    }

    /** A field instruction naming {@code owner.name} of type {@code desc}. */
    private Ins fieldRef(Opcode opc, String owner, String name, String desc) {
        String mn = opc.name().toLowerCase();
        String ref = owner + "." + name;
        boolean st = opc == Opcode.GETSTATIC || opc == Opcode.PUTSTATIC;
        ClassInfo c = useClass(owner);
        if (c == null) return Ins.unsupported(mn + " " + ref + " (class not available)", "class:unavailable");
        FieldInfo f = classes.resolveField(c, name, desc);
        if (f == null || f.isStatic != st) return Ins.unsupported(mn + " " + ref + " (field resolution fails)", "linkage");
        useClass(f.owner.name);
        if (opc == Opcode.GETFIELD && f.owner.name.equals("java/lang/Class") && name.equals("protectionDomain")) {
            // set by the class loader that defined the class: none for the classes of the boot
            // loader, the one a class of the program's making was defined with, and for the
            // others the one the model makes as the JDK's loaders do (tools/rt: ModelDomains)
            return invokeRef(Opcode.INVOKESTATIC, MODEL_DOMAINS, "of", "(Ljava/lang/Class;)Ljava/security/ProtectionDomain;", false, f.owner);
        }
        // (classData: what a hidden class was defined with — none for any other class)
        if (opc == Opcode.GETFIELD && f.owner.name.equals("java/lang/Class") && name.equals("signers")) {
            // set by the class loader that defined the class; the model does not have them
            return Ins.unsupported("getfield java/lang/Class." + name + " (set by the class loader)", "jvm-state");
        }
        if (opc == Opcode.GETSTATIC && classes.setBeforeProgram(f) && !REPRODUCED.contains(f.owner.name + "." + name)
            && !transparent(f.owner.name, name)) {
            return Ins.unsupported("getstatic " + f.owner.name + "." + name
                + " (its value depends on what the JVM and the library did before the program started)", "jvm-state");
        }
        Ins o;
        if (st) {
            o = Ins.of(opc == Opcode.GETSTATIC ? Op.getstatic : Op.putstatic);
            o.cls = f.owner.name;
            o.n = f.owner.ownStatic.indexOf(f);
            needInit(f.owner);
        } else {
            o = Ins.of(opc == Opcode.GETFIELD ? Op.getfield : Op.putfield);
            o.n = f.owner.layout().indexOf(f);
        }
        o.s = Ir.fieldKind(desc);
        return o;
    }

    private boolean linkersDone;
    private boolean handleEngineDone;

    /** The model's class for calling method handles (tools/rt: java.lang.invoke.ModelHandles). */
    public static final String MODEL_HANDLES = "java/lang/invoke/ModelHandles";

    /** The model's class for the networking natives that make Java objects (tools/rt: java.net.ModelNet). */
    public static final String MODEL_NET = "java/net/ModelNet";
    private boolean netDone;

    /** The model's class is there to be used; once it is part of the program, so are the methods the model's natives call. */
    private boolean netModel() {
        if (netDone || !programClasses.contains(MODEL_NET)) return false;
        netDone = true;
        for (MethodInfo m : classes.get(MODEL_NET).methods.values()) if (!m.name.startsWith("<")) need(m);
        return true;
    }

    /** The model's class for the JVM's memory pools, managers and collectors (tools/rt: sun.management.ModelManagement). */
    public static final String MODEL_MANAGEMENT = "sun/management/ModelManagement";

    private boolean managementDone;

    /**
     * A program that can ask for a thread's {@code ThreadInfo} has the method of the model's
     * class that makes it, and the constructor the JVM makes it with, which that method finds
     * by reflection.
     */
    private boolean managementModel() {
        boolean more = false;
        if (!managementDone && queued.contains("sun/management/ThreadImpl.getThreadInfo1:([JI[Ljava/lang/management/ThreadInfo;)V")) {
            managementDone = true;
            more = true;
            useClass(MODEL_MANAGEMENT);
            need(classes.get(MODEL_MANAGEMENT).declared("threadInfos",
                "([Ljava/lang/Object;[I[Ljava/lang/Object;[Ljava/lang/Object;[J[J[Ljava/lang/Object;[Ljava/lang/management/ThreadInfo;)V"));
            ClassInfo ti = useClass("java/lang/management/ThreadInfo");
            instantiate(ti);
            need(ti.declared("<init>", "(Ljava/lang/Thread;ILjava/lang/Object;Ljava/lang/Thread;JJJJ[Ljava/lang/StackTraceElement;)V"));
        }
        // (... or for the account with the locks a thread has: ThreadImpl.dumpThreads0)
        if (!dumpsDone && queued.contains("sun/management/ThreadImpl.dumpThreads0:([JZZI)[Ljava/lang/management/ThreadInfo;")) {
            dumpsDone = true;
            more = true;
            useClass(MODEL_MANAGEMENT);
            need(classes.get(MODEL_MANAGEMENT).declared("threadDump",
                "([Ljava/lang/Object;[I[Ljava/lang/Object;[Ljava/lang/Object;[J[J[Ljava/lang/Object;[Ljava/lang/Object;[Ljava/lang/Object;[Ljava/lang/Object;)[Ljava/lang/management/ThreadInfo;"));
            ClassInfo ti = useClass("java/lang/management/ThreadInfo");
            instantiate(ti);
            need(ti.declared("<init>",
                "(Ljava/lang/Thread;ILjava/lang/Object;Ljava/lang/Thread;JJJJ[Ljava/lang/StackTraceElement;[Ljava/lang/Object;[I[Ljava/lang/Object;)V"));
        }
        return more;
    }

    private boolean dumpsDone;

    /** The model's class for the references a collection has cleared (tools/rt: java.lang.ref.ModelRefs). */
    public static final String MODEL_REFS = "java/lang/ref/ModelRefs";
    private boolean refsDone;

    /** A program that can ask for a collection (Runtime.gc) has the method the model's collection calls. */
    private boolean refsModel() {
        if (refsDone || !queued.contains("java/lang/Runtime.gc:()V")) return false;
        refsDone = true;
        useClass(MODEL_REFS);
        need(classes.get(MODEL_REFS).declared("collected", "([Ljava/lang/Object;)V"));
        return true;
    }

    private final Set<String> introspected = new java.util.HashSet<>();

    /**
     * Dynalink's linker for ordinary objects looks at the public member classes of the class
     * of every object it links, the inherited ones too ({@code AccessibleMembersLookup}:
     * {@code Class.getClasses()}).  In a program that has it, the member classes of every class
     * that can have objects, and of what such a class extends and implements, are part of the
     * program (as classes: a JVM would only name them).
     */
    private boolean introspectedMembers() {
        if (!programClasses.contains("jdk/dynalink/beans/AccessibleMembersLookup")) return false;
        boolean more = false;
        for (String cn : new ArrayList<>(instantiated)) {
            ClassInfo c = classes.get(cn);
            if (c == null) continue;
            List<String> all = new ArrayList<>(List.of(cn));
            all.addAll(c.supers());
            for (String k : all) {
                if (!introspected.add(k)) continue;
                ClassInfo kc = classes.get(k);
                if (kc == null) continue;
                for (String m : kc.memberClasses()) {
                    if (!programClasses.contains(m) && useClass(m) != null) more = true;
                }
            }
        }
        return more;
    }

    /** Does the program have finalizers: can it ask for a collection, and make an object of a class with a finalizer? */
    public boolean finalizers;

    /**
     * Do the objects of this class wait for a finalizer?  HotSpot's rule (ClassFileParser:
     * {@code has_finalizer}): the class declares a method {@code finalize()V} whose code is
     * not the single instruction {@code return}, or it declares none and its superclass's
     * objects do.
     */
    public boolean hasFinalizer(ClassInfo c) {
        while (c != null && !c.isInterface) {
            MethodInfo f = c.declared("finalize", "()V");
            if (f != null) {
                Optional<CodeModel> code = f.mm.code();
                if (code.isEmpty()) return true;
                int n = 0;
                boolean onlyReturn = true;
                for (CodeElement e : code.get().elementList()) {
                    if (e instanceof Instruction ins) {
                        n++;
                        if (ins.opcode() != Opcode.RETURN) onlyReturn = false;
                    }
                }
                return !(n == 1 && onlyReturn);
            }
            c = c.superName == null ? null : classes.get(c.superName);
        }
        return false;
    }

    /**
     * In a program that can ask for a collection and makes an object of a class with a
     * finalizer, {@code Object}'s constructor is the model's (JVM/Native.lean: {@code created}):
     * when it returns for such an object, the JVM makes the object known to
     * {@code java.lang.ref.Finalizer}.  In any other program no finalizer ever runs, and the
     * constructor is the {@code return} of the class file.
     */
    private boolean finalizersModel() {
        if (finalizers || !refsDone) return false;
        boolean any = false;
        for (String cn : instantiated) {
            if (hasFinalizer(classes.get(cn))) {
                any = true;
                break;
            }
        }
        if (!any) return false;
        finalizers = true;
        ClassInfo refs = classes.get(MODEL_REFS);
        need(refs.declared("found", "([Ljava/lang/Object;)V"));
        need(refs.declared("created", "(Ljava/lang/Object;)V"));
        need(refs.declared("cloned", "(Ljava/lang/Object;)Ljava/lang/Object;"));
        MethodInfo init = classes.get("java/lang/Object").declared("<init>", "()V");
        need(init);
        MethodIr m = ir(init);
        m.code.clear();
        m.handlers.clear();
        m.localNames.clear();
        m.isNative = true;
        m.isModelled = true;
        m.inProgram = true;
        return true;
    }

    /** The model's class for asking a class loader of the program's (tools/rt: java.lang.ModelLoading). */
    public static final String MODEL_LOADING = "java/lang/ModelLoading";
    private boolean loadingDone;

    /** Once that class is part of the program, so is the method of it that the model's natives call. */
    private boolean loadingModel() {
        if (loadingDone || !programClasses.contains(MODEL_LOADING)) return false;
        loadingDone = true;
        need(classes.get(MODEL_LOADING).declared("duplicate", "(Ljava/lang/ClassLoader;Ljava/lang/String;I)V"));
        return true;
    }

    /** The model's class for the dynamic constants of a class's data (tools/rt: java.lang.invoke.ModelConstants). */
    public static final String MODEL_CONSTANTS = "java/lang/invoke/ModelConstants";

    /** The model's class for the protection domains of classes (tools/rt: java.security.ModelDomains). */
    public static final String MODEL_DOMAINS = "java/security/ModelDomains";

    /** The model's class for questions to the environment (tools/rt: jdk.internal.misc.ModelEnv). */
    public static final String MODEL_ENV = "jdk/internal/misc/ModelEnv";

    /** The numbers of the JVM's account of itself (JVM/Native.lean: managementCall): methods without parameters. */
    private static final java.util.regex.Pattern MANAGEMENT_MODELLED = java.util.regex.Pattern.compile(
        "(sun/management/VMManagementImpl|sun/management/GarbageCollectorImpl|com/sun/management/internal/OperatingSystemImpl"
        + "|sun/management/HotspotThread)\\.[A-Za-z0-9]+:\\(\\)[ZIJD]|com/sun/management/internal/OperatingSystemImpl\\.initialize0:\\(\\)V");

    /** The model's class for what the JVM does when a class initialisation fails (tools/rt: java.lang.ModelInit). */
    public static final String MODEL_INIT = "java/lang/ModelInit";

    /**
     * Every program has the model's code for a failed class initialisation: the step that
     * initialises a class calls it (JVM/Exec.lean, {@code initStep}; {@code JVM.Program.initFail}).
     */
    private void initFailures() {
        ClassInfo mn = classes.addSynthetic(modelClass(MODEL_NET), true);
        mn.module = "java.base";
        ClassInfo me = classes.addSynthetic(modelClass(MODEL_ENV), true);
        me.module = "java.base";
        ClassInfo md = classes.addSynthetic(modelClass(MODEL_DOMAINS), true);
        md.module = "java.base";
        classes.addSynthetic(modelClass(MODEL_CONSTANTS), true).module = "java.base";
        // (calls of VarHandle through the JDK's generic linker form: Desugar.polymorphic)
        classes.addSynthetic(modelClass("java/lang/invoke/ModelLinkers"), true).module = "java.base";
        classes.addSynthetic(modelClass(MODEL_REFS), true).module = "java.base";
        classes.addSynthetic(modelClass("jdk/internal/foreign/abi/ModelNative"), true).module = "java.base";
        classes.addSynthetic(modelClass("java.management", MODEL_MANAGEMENT), true).module = "java.management";
        for (String name : new String[] {MODEL_LOADING, MODEL_LOADING + "$1"}) classes.addSynthetic(modelClass(name), true).module = "java.base";
        for (String inner : new String[] {"$Failed", "$1"}) classes.addSynthetic(modelClass(MODEL_CONSTANTS + inner), true).module = "java.base";
        for (String inner : new String[] {"$Made"}) classes.addSynthetic(modelClass(MODEL_DOMAINS + inner), true).module = "java.base";
        ClassInfo mi = classes.addSynthetic(modelClass(MODEL_INIT), true);
        mi.module = "java.base";
        useClass(mi.name);
        for (MethodInfo m : mi.methods.values()) if (!m.name.startsWith("<")) need(m);
    }

    /** The class file of a class of the model that lives in a package of the JDK (tools/rt, scripts/build_tools.sh). */
    private static byte[] modelClass(String internalName) {
        return modelClass("java.base", internalName);
    }

    private static byte[] modelClass(String module, String internalName) {
        try (java.io.InputStream in = ClassLoader.getSystemResourceAsStream("rt/" + module + "/" + internalName + ".class")) {
            if (in == null) throw new IllegalStateException("the model's class " + internalName + " is missing (scripts/build_tools.sh)");
            return in.readAllBytes();
        } catch (java.io.IOException e) {
            throw new java.io.UncheckedIOException(e);
        }
    }

    /**
     * The program can call a method handle: the model's class that does it becomes part of the
     * program (its methods are called by the model's natives), with the wrapper classes its
     * natives box arguments in.
     */
    private void handleEngine() {
        if (handleEngineDone) return;
        handleEngineDone = true;
        ClassInfo mh = classes.addSynthetic(modelClass(MODEL_HANDLES), true);
        mh.module = "java.base";
        useClass(mh.name);
        for (MethodInfo m : mh.methods.values()) if (!m.name.startsWith("<")) need(m);
        for (String w : new String[] {"java/lang/Integer", "java/lang/Long", "java/lang/Float", "java/lang/Double"}) {
            ClassInfo wc = useClass(w);
            if (wc != null) instantiate(wc);
        }
        // The functions of the JDK's lambda forms are named by MemberNames the JDK makes from
        // strings (DirectMethodHandle.getNamedFunction and its like): no instruction calls them.
        // They are the methods of these classes (and of the classes nested in them).
        for (String cn : new ArrayList<>(classes.available().keySet())) {
            if (!cn.startsWith("java/lang/invoke/") && !cn.startsWith("sun/invoke/util/")) continue;
            String top = cn.indexOf('$') < 0 ? cn : cn.substring(0, cn.indexOf('$'));
            if (!LAMBDA_FORM_FUNCTIONS.contains(top) || cn.endsWith("$Holder")) continue;
            ClassInfo c = useClass(cn);
            if (c == null) continue;
            for (MethodInfo m : c.methods.values()) {
                if (m.name.startsWith("<") || m.isAbstract()) continue;
                if (m.isStatic() || m.isPrivate()) need(m); else virtualSite(m);
            }
        }
        // ... and, for the handles on fields, the accessors of Unsafe
        ClassInfo unsafe = useClass("jdk/internal/misc/Unsafe");
        if (unsafe != null) {
            for (MethodInfo m : unsafe.methods.values()) {
                if (!m.isStatic() && (m.name.startsWith("get") || m.name.startsWith("put")) && m.desc.startsWith("(Ljava/lang/Object;J")) need(m);
            }
        }
    }

    private boolean speciesDone;

    /**
     * The classes of bound method handles become part of the program: those of the JDK's image
     * (found by name when a species is first used) and those generated here (see Species).
     * Their methods are called through MemberNames only.
     */
    private void speciesClasses() {
        if (speciesDone) return;
        speciesDone = true;
        List<ClassInfo> all = new ArrayList<>();
        for (String cn : new ArrayList<>(classes.available().keySet())) {
            if (cn.startsWith("java/lang/invoke/BoundMethodHandle$Species_")) all.add(classes.get(cn));
        }
        all.addAll(Species.generated(classes, proxies.notes));
        ClassInfo simple = classes.get("java/lang/invoke/SimpleMethodHandle");
        if (simple != null) all.add(simple);
        for (ClassInfo c : all) {
            if (c == null) continue;
            useClass(c.name);
            instantiate(c);
            needInit(c);
            for (MethodInfo m : c.methods.values()) {
                if (m.isAbstract()) continue;
                need(m);
                if (!m.isStatic() && !m.isPrivate() && !m.name.startsWith("<")) virtualSite(m);
            }
        }
    }

    private static final Set<String> LAMBDA_FORM_FUNCTIONS = Set.of("java/lang/invoke/DirectMethodHandle",
        "java/lang/invoke/MethodHandleImpl", "java/lang/invoke/Invokers", "sun/invoke/util/ValueConversions",
        "java/lang/invoke/MethodHandles", "java/lang/invoke/BoundMethodHandle", "java/lang/invoke/MethodHandle",
        "java/lang/invoke/LambdaForm");

    /**
     * A member looked up by a name written at the call: {@code lookup.findVirtual(X.class, "name", ...)},
     * {@code X.class.getMethod("name", ...)} and their like, with the class and the name as
     * constants shortly before the call.  No instruction calls such a member; the methods of
     * that name (the constructors, for the lookups of constructors) become part of the program.
     */
    private void namedMembers(CodeModel code, ClassInfo in) {
        List<java.lang.classfile.Instruction> ins = new ArrayList<>();
        for (CodeElement e : code.elementList()) if (e instanceof java.lang.classfile.Instruction i) ins.add(i);
        // The classes that the method keeps in local variables by their names:
        // `Class<?> c = Class.forName("java.lang.ProcessHandle")` (a local that is given two
        // different ones stands for none).
        Map<Integer, String> byName = new HashMap<>();
        for (int k = 1; k + 1 < ins.size(); k++) {
            if (ins.get(k) instanceof InvokeInstruction f && f.owner().asInternalName().equals("java/lang/Class")
                    && f.name().stringValue().equals("forName") && f.typeSymbol().parameterCount() == 1
                    && ins.get(k - 1) instanceof java.lang.classfile.instruction.ConstantInstruction.LoadConstantInstruction lc
                    && lc.constantEntry() instanceof java.lang.classfile.constantpool.StringEntry se
                    && ins.get(k + 1) instanceof java.lang.classfile.instruction.StoreInstruction st) {
                String named = se.stringValue().replace('.', '/');
                String before = byName.put(st.slot(), named);
                if (before != null && !before.equals(named)) byName.put(st.slot(), "");
            }
        }
        for (int k = 0; k < ins.size(); k++) {
            if (!(ins.get(k) instanceof InvokeInstruction x)) continue;
            String owner = x.owner().asInternalName();
            String n = x.name().stringValue();
            // (Dynalink looks up methods of the class it is in by name, through a helper of its
            // own: Lookup.findOwnStatic(MethodHandles.lookup(), "name", ...), findOwnSpecial)
            if (owner.equals("jdk/dynalink/linker/support/Lookup") && n.startsWith("findOwn")) {
                for (int j = k - 1; j >= Math.max(0, k - 24); j--) {
                    if (ins.get(j) instanceof java.lang.classfile.instruction.ConstantInstruction.LoadConstantInstruction lc
                            && lc.constantEntry() instanceof java.lang.classfile.constantpool.StringEntry se) {
                        membersNamed(in.name, se.stringValue(), false);
                        break;
                    }
                }
                continue;
            }
            boolean lookup = owner.equals("java/lang/invoke/MethodHandles$Lookup") && (n.startsWith("find") || n.equals("bind"));
            boolean reflect = owner.equals("java/lang/Class") && (n.equals("getMethod") || n.equals("getDeclaredMethod")
                || n.equals("getConstructor") || n.equals("getDeclaredConstructor"));
            boolean field = owner.equals("java/lang/Class") && (n.equals("getField") || n.equals("getDeclaredField")
                || n.equals("getFields") || n.equals("getDeclaredFields"));
            // (the start-up initialises classes by name: Boot.init; so does Unsafe.ensureClassInitialized)
            boolean initCall = (owner.equals(Boot.CLASS) && n.equals("init"))
                || (owner.equals("jdk/internal/misc/Unsafe") && n.equals("ensureClassInitialized"))
                || (owner.equals("jdk/internal/access/SharedSecrets") && n.equals("ensureClassInitialized"))
                || (owner.equals("java/lang/invoke/MethodHandles$Lookup") && n.equals("ensureInitialized"));
            // (the HTTP client makes its filters from their classes: HttpClientImpl.addFilter(X.class)
            // hands them to FilterFactory, which calls X's constructor without parameters by
            // reflection)
            if ((owner.equals("jdk/internal/net/http/FilterFactory") || owner.equals("jdk/internal/net/http/HttpClientImpl"))
                    && n.equals("addFilter")) {
                if (k > 0 && ins.get(k - 1) instanceof java.lang.classfile.instruction.ConstantInstruction.LoadConstantInstruction lc
                        && lc.constantEntry() instanceof java.lang.classfile.constantpool.ClassEntry ce && !ce.asSymbol().isArray()) {
                    membersNamed(ce.asInternalName(), null, true);
                }
                continue;
            }
            if (initCall) {
                if (k > 0 && ins.get(k - 1) instanceof java.lang.classfile.instruction.ConstantInstruction.LoadConstantInstruction lc
                        && lc.constantEntry() instanceof java.lang.classfile.constantpool.ClassEntry ce && !ce.asSymbol().isArray()) {
                    ClassInfo ic = useClass(ce.asInternalName());
                    if (ic != null) needInit(ic);
                }
                continue;
            }
            if (field) {
                // (reading or writing a static field through reflection initialises its class)
                for (int j = k - 1; j >= Math.max(0, k - 24); j--) {
                    if (ins.get(j) instanceof java.lang.classfile.instruction.ConstantInstruction.LoadConstantInstruction lc
                            && lc.constantEntry() instanceof java.lang.classfile.constantpool.ClassEntry ce && !ce.asSymbol().isArray()) {
                        ClassInfo fc = useClass(ce.asInternalName());
                        if (fc != null) needInit(fc);
                        break;
                    }
                }
                continue;
            }
            if (!lookup && !reflect) continue;
            boolean ctor = n.equals("findConstructor") || n.endsWith("Constructor");
            // The nearest class constant before the call, and the nearest name.  A method's
            // class comes before its name (`C.class.getDeclaredMethod("m", P.class)`,
            // `lookup.findVirtual(C.class, "m", type)`): the class constants after the name are
            // parameter types, so the nearest class constant before the name is tried as well.
            String cls = null, name = null, clsBeforeName = null;
            int nameAt = -1;
            for (int j = k - 1; j >= Math.max(0, k - 24) && (cls == null || (!ctor && (name == null || clsBeforeName == null))); j--) {
                if (!(ins.get(j) instanceof java.lang.classfile.instruction.ConstantInstruction.LoadConstantInstruction lc)) continue;
                if (lc.constantEntry() instanceof java.lang.classfile.constantpool.ClassEntry ce && !ce.asSymbol().isArray()) {
                    if (cls == null) cls = ce.asInternalName();
                    if (name != null && clsBeforeName == null) clsBeforeName = ce.asInternalName();
                } else if (lc.constantEntry() instanceof java.lang.classfile.constantpool.StringEntry se && name == null) {
                    name = se.stringValue();
                    nameAt = j;
                }
            }
            // (the class may be one the method keeps in a local variable by its name:
            // `c.getMethod("info")` — the variable is loaded just before the name)
            if (reflect && !ctor && nameAt > 0 && ins.get(nameAt - 1) instanceof java.lang.classfile.instruction.LoadInstruction ld) {
                String kept = byName.get(ld.slot());
                if (kept != null && !kept.isEmpty() && classes.get(kept) != null) membersNamed(kept, name, false);
            }
            // (the class may be named by a string: Class.forName("java.nio.DirectByteBuffer")
            // .getDeclaredConstructor(...); the class constants in between are parameter types)
            if (ctor) {
                for (int j = k - 1; j >= Math.max(1, k - 40); j--) {
                    if (ins.get(j) instanceof InvokeInstruction f && f.owner().asInternalName().equals("java/lang/Class")
                            && f.name().stringValue().equals("forName")
                            && ins.get(j - 1) instanceof java.lang.classfile.instruction.ConstantInstruction.LoadConstantInstruction lc
                            && lc.constantEntry() instanceof java.lang.classfile.constantpool.StringEntry se
                            && classes.get(se.stringValue().replace('.', '/')) != null) {
                        cls = se.stringValue().replace('.', '/');
                        break;
                    }
                }
            }
            if (cls == null || (name == null && !ctor)) continue;
            membersNamed(cls, name, ctor);
            if (!ctor && clsBeforeName != null && !clsBeforeName.equals(cls)) membersNamed(clsBeforeName, name, false);
        }
    }

    /** The methods called `name` (or, with `ctor`, the constructors) of a class are named by a constant: needed. */
    private void membersNamed(String cls, String name, boolean ctor) {
        // (the method may be inherited: the class and what it extends and implements)
        ClassInfo c0 = useClass(cls);
        if (c0 == null) return;
        List<String> where = new ArrayList<>(List.of(cls));
        where.addAll(c0.supers());
        for (String cn : where) {
            ClassInfo c = classes.get(cn);
            if (c == null) continue;
            for (MethodInfo m : c.methods.values()) {
                if (ctor ? !(m.name.equals("<init>") && cn.equals(cls)) : !m.name.equals(name)) continue;
                useClass(cn);
                if (m.isAbstract()) {
                    virtualSite(m);
                } else if (m.isStatic() || m.isPrivate() || ctor) {
                    if (m.isStatic()) needInit(c);
                    need(m);
                } else {
                    need(m);
                    virtualSite(m);
                }
            }
            if (ctor) break;
        }
        if (ctor && !c0.isInterface && !c0.isAbstract) instantiate(c0);
    }

    /**
     * Methods that are only ever called through a MemberName (by MethodHandle.linkToStatic or
     * from a linked call site) are not found by following call instructions.  Those the JDK
     * calls this way for VarHandles: the guards of VarHandleGuards, and the static methods of
     * the VarHandle implementation classes (one per access mode).
     */
    private void linkers() {
        if (!linkersDone) {
            linkersDone = true;
            ClassInfo g = useClass("java/lang/invoke/VarHandleGuards");
            if (g != null) {
                for (MethodInfo m : g.methods.values()) if (m.isStatic() && m.name.startsWith("guard_")) need(m);
            }
            ClassInfo r = useClass("java/lang/invoke/ResolvedMethodName");
            if (r != null) instantiate(r);
        }
        ClassInfo vh = classes.get("java/lang/invoke/VarHandle");
        for (String cn : new ArrayList<>(instantiated)) {
            if (!varHandleImpls.add(cn)) continue;
            ClassInfo c = classes.get(cn);
            if (vh == null || c == null || !c.isSubOf(vh.name)) continue;
            for (MethodInfo m : c.methods.values()) {
                if (m.isStatic() && !m.name.startsWith("<") && !m.isPrivate()
                        && m.desc.startsWith("(Ljava/lang/invoke/VarHandle;")) {
                    need(m);
                }
            }
        }
    }

    private final Set<String> varHandleImpls = new java.util.HashSet<>();

    /** invokedynamic call sites seen per class (numbers the generated classes). */
    private final Map<String, Integer> indyCount = new HashMap<>();

    /** An invoke instruction naming method {@code owner.name:desc}. */
    private Ins invokeRef(Opcode opc, String owner, String name, String desc, boolean isInterface, ClassInfo current) {
        String ref = owner + "." + name + ":" + desc;
        String mn = opc.name().toLowerCase();
        // an array type as the receiver class: arrays have the methods of Object (JLS 10.7)
        ClassInfo c = useClass(owner.startsWith("[") ? Classes.OBJECT : owner);
        if (c == null) return Ins.unsupported(mn + " " + ref + " (class not available)", "class:unavailable");
        if (c.name.equals("java/lang/invoke/MethodHandle") || c.name.equals("java/lang/invoke/VarHandle")) {
            // JVMS 2.9.3 / 5.4.3.3: a native varargs method of these classes is signature polymorphic
            // and is found by name alone
            for (MethodInfo sp : c.methods.values()) {
                if (sp.name.equals(name) && sp.is(AccessFlag.NATIVE) && sp.is(AccessFlag.VARARGS)) {
                    boolean linker = opc == Opcode.INVOKESTATIC && (name.equals("linkToStatic") || name.equals("linkToVirtual")
                        || name.equals("linkToSpecial") || name.equals("linkToInterface"));
                    boolean basic = opc == Opcode.INVOKEVIRTUAL && name.equals("invokeBasic") && c.name.equals("java/lang/invoke/MethodHandle");
                    if (linker || basic) {
                        // the JVM's own linkers: they call what the MemberName in the last argument
                        // names (the model: JVM.callMember); invokeBasic calls the handle it is
                        // invoked on (the model: ModelHandles.basic*).  One native method per descriptor
                        // (for invokeBasic with the handle as its first argument).
                        MethodIr lm = methods.computeIfAbsent(ref, k -> {
                            MethodIr r = new MethodIr(c.name, name, desc, true);
                            r.isStatic = true;
                            r.isNative = true;
                            r.isModelled = true;
                            r.inProgram = true;
                            return r;
                        });
                        linkers();
                        if (basic) handleEngine();
                        Ins o = Ins.of(Op.invokestatic);
                        o.cls = c.name;
                        o.callee = lm.key();
                        MethodTypeDesc lt = MethodTypeDesc.ofDescriptor(desc);
                        o.n = lt.parameterCount() + (basic ? 1 : 0);
                        o.ret = Ir.kindOf(lt.returnType().descriptorString());
                        return o;
                    }
                    if (c.name.equals("java/lang/invoke/MethodHandle") && opc == Opcode.INVOKEVIRTUAL
                            && (name.equals("invokeExact") || name.equals("invoke"))) {
                        int n = indyCount.merge(current.name, 1, Integer::sum);
                        Desugar.Site site = Desugar.handleInvoke(current.name + "$$Indy$" + n, name, desc);
                        classes.addSynthetic(site.classBytes(), current.fromJdk);
                        return invokeRef(Opcode.INVOKESTATIC, site.cls(), site.name(), site.desc(), false, current);
                    }
                    if (c.name.equals("java/lang/invoke/VarHandle") && opc == Opcode.INVOKEVIRTUAL) {
                        // linked the first time it runs, through MethodHandleNatives.linkMethod
                        int n = indyCount.merge(current.name, 1, Integer::sum);
                        Desugar.Site site = Desugar.polymorphic(current.name + "$$Indy$" + n, current.host().name, c.name, name, desc);
                        classes.addSynthetic(site.classBytes(), current.fromJdk);
                        linkers();
                        return invokeRef(Opcode.INVOKESTATIC, site.cls(), site.name(), site.desc(), false, current);
                    }
                    return Ins.unsupported(mn + " " + ref + " (signature-polymorphic method)", "indy:methodhandle");
                }
            }
        }
        MethodInfo mR = isInterface ? classes.resolveInterfaceMethod(c, name, desc)
            : classes.resolveMethod(c, name, desc);
        if (mR == null) return Ins.unsupported(mn + " " + ref + " (method resolution fails)", "linkage");
        MethodTypeDesc mt = MethodTypeDesc.ofDescriptor(desc);
        Ins o;
        switch (opc) {
            case INVOKESTATIC:
                if (!mR.isStatic()) return Ins.unsupported(mn + " " + ref + " (not static)", "linkage");
                o = Ins.of(Op.invokestatic);
                o.cls = mR.owner.name;
                needInit(mR.owner);
                if (isCallerSensitive(mR)) {
                    o.callee = specialised(mR, current).key();
                } else {
                    o.callee = mR.key();
                    need(mR);
                }
                break;
            case INVOKESPECIAL: {
                MethodInfo sel = classes.selectSpecial(current, c, mR);
                if (sel == null || sel.isStatic()) return Ins.unsupported(mn + " " + ref + " (no method to run)", "linkage");
                o = Ins.of(Op.invokespecial);
                if (isCallerSensitive(sel)) {
                    o.callee = specialised(sel, current).key();
                } else {
                    o.callee = sel.key();
                    need(sel);
                }
                break;
            }
            default:
                if (mR.isStatic()) return Ins.unsupported(mn + " " + ref + " (static)", "linkage");
                if (mR.isPrivate()) {
                    // JVMS 5.4.6: a private resolved method is the selected method
                    o = Ins.of(Op.invokespecial);
                    o.callee = mR.key();
                    need(mR);
                } else if (isCallerSensitive(mR) && (mR.is(AccessFlag.FINAL) || mR.owner.cm.flags().has(AccessFlag.FINAL))) {
                    // no class overrides it: the selected method is the resolved one
                    o = Ins.of(Op.invokespecial);
                    o.callee = specialised(mR, current).key();
                } else {
                    o = Ins.of(opc == Opcode.INVOKEINTERFACE ? Op.invokeinterface : Op.invokevirtual);
                    o.callee = mR.key();
                    if (opc == Opcode.INVOKEINTERFACE) o.cls = c.name;
                    virtualSite(mR);
                }
                break;
        }
        o.n = mt.parameterCount();
        o.ret = Ir.kindOf(mt.returnType().descriptorString());
        return o;
    }
}
