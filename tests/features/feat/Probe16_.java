package feat;

import java.lang.foreign.Arena;
import java.lang.foreign.MemoryLayout;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.SegmentAllocator;
import java.lang.foreign.ValueLayout;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicIntegerArray;
import java.util.concurrent.atomic.AtomicReference;

/**
 * Memory reached in other ways than through fields and array elements: views of byte arrays
 * and buffers, segments of memory — out of bounds, out of alignment, after they are closed,
 * from another thread.
 */
public class Probe16_ {
    private static String of(Throwable e) {
        return e.getClass().getSimpleName();
    }

    private interface Use {
        Object apply() throws Throwable;
    }

    private static String tried(Use use) {
        try {
            return String.valueOf(use.apply());
        } catch (Throwable e) {
            return of(e);
        }
    }

    /** Numbers read from and written to the bytes of an array and of a buffer. */
    public static String views(int a) {
        byte[] bytes = new byte[16];
        for (int i = 0; i < bytes.length; i++) bytes[i] = (byte) (i * 17 + a);
        VarHandle intsBig = MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.BIG_ENDIAN);
        VarHandle intsLittle = MethodHandles.byteArrayViewVarHandle(int[].class, ByteOrder.LITTLE_ENDIAN);
        VarHandle longs = MethodHandles.byteArrayViewVarHandle(long[].class, ByteOrder.nativeOrder());
        VarHandle chars = MethodHandles.byteArrayViewVarHandle(char[].class, ByteOrder.BIG_ENDIAN);
        VarHandle doubles = MethodHandles.byteArrayViewVarHandle(double[].class, ByteOrder.LITTLE_ENDIAN);
        VarHandle inBuffer = MethodHandles.byteBufferViewVarHandle(int[].class, ByteOrder.BIG_ENDIAN);
        StringBuilder sb = new StringBuilder();
        sb.append(Integer.toHexString((int) intsBig.get(bytes, 1))).append(',').append(Integer.toHexString((int) intsLittle.get(bytes, 1)))
          .append(',').append(Long.toHexString((long) longs.get(bytes, 3))).append(',').append((int) (char) chars.get(bytes, 5));
        intsBig.set(bytes, 2, 0x01020304);
        doubles.set(bytes, 8, 1.5);
        sb.append(' ').append(bytes[2]).append(bytes[5]).append(bytes[15]).append(bytes[14]);
        // (reads and writes that must be one step need a place where a number of that size lies straight)
        for (int at : new int[] {0, 1, 4, 8, 12, 13, -1, 16}) {
            sb.append(' ').append(tried(() -> intsBig.getVolatile(bytes, at))).append('/').append(tried(() -> intsBig.compareAndSet(bytes, at, 0, 1)))
              .append('/').append(tried(() -> intsBig.get(bytes, at)));
        }
        sb.append(' ').append(tried(() -> intsBig.getAndAdd(bytes, 4, 5))).append(tried(() -> intsLittle.getAndAdd(bytes, 4, 1)))
          .append(tried(() -> intsBig.getAndBitwiseOr(bytes, 8, 0xF))).append(tried(() -> doubles.getAndAdd(bytes, 8, 1.0)))
          .append(tried(() -> chars.compareAndSet(bytes, 0, 'a', 'b'))).append(tried(() -> intsBig.get(new byte[3], 0)))
          .append(tried(() -> intsBig.get((byte[]) null, 0))).append(tried(() -> { intsBig.set(bytes, 0, "x"); return "set"; }));
        ByteBuffer heap = ByteBuffer.wrap(bytes, 3, 9).slice(), direct = ByteBuffer.allocateDirect(12), readOnly = heap.asReadOnlyBuffer();
        direct.putInt(4, 77);
        sb.append(' ').append(Integer.toHexString((int) inBuffer.get(heap, 1))).append(tried(() -> inBuffer.get(direct, 4))).append(tried(() -> inBuffer.get(heap, 6)))
          .append(tried(() -> inBuffer.getVolatile(heap, 1))).append(tried(() -> inBuffer.getVolatile(heap, 2))).append(tried(() -> inBuffer.getVolatile(direct, 4)))
          .append(tried(() -> inBuffer.getVolatile(direct, 5))).append(tried(() -> { inBuffer.set(readOnly, 0, 1); return "set"; })).append(tried(() -> inBuffer.get(readOnly, 0) != null))
          .append(tried(() -> inBuffer.compareAndSet(direct, 4, 77, 78))).append(direct.getInt(4));
        sb.append(' ').append(direct.alignmentOffset(0, 8)).append(direct.alignedSlice(4).capacity()).append(tried(() -> heap.alignmentOffset(0, 8)))
          .append(tried(() -> direct.alignmentOffset(0, 3))).append(tried(() -> heap.alignedSlice(8).capacity()));
        return sb.toString();
    }

    /** The atomic classes: exchanges that may fail, updates by functions, arrays. */
    public static String atomics(int a) {
        AtomicInteger n = new AtomicInteger(a & 7);
        AtomicIntegerArray array = new AtomicIntegerArray(new int[] {1, 2, a & 3});
        AtomicReference<String> ref = new AtomicReference<>("s");
        StringBuilder sb = new StringBuilder();
        // (a weak exchange may fail without a reason: it is tried until it does not)
        int tries = 0;
        while (!n.weakCompareAndSetPlain(a & 7, 9) && tries < 1000) tries++;
        sb.append(n.get()).append(tries < 1000).append(n.weakCompareAndSetVolatile(8, 1)).append(n.compareAndExchange(9, 10)).append(n.compareAndExchange(9, 11))
          .append(n.getAndUpdate(x -> x * 2)).append(n.updateAndGet(x -> x + 1)).append(n.accumulateAndGet(5, Math::max)).append(n.getAndAccumulate(3, (x, y) -> x - y))
          .append(n.getPlain()).append(n.getOpaque()).append(n.getAcquire());
        n.setPlain(4);
        n.setOpaque(n.get() + 1);
        n.setRelease(n.get() + 1);
        n.lazySet(n.get() + 1);
        sb.append(n.intValue()).append(n.incrementAndGet()).append(n.getAndDecrement()).append(n.addAndGet(-3)).append(n);
        sb.append(' ').append(array.compareAndSet(0, 1, 5)).append(array.compareAndSet(0, 1, 6)).append(array.getAndAdd(1, 10)).append(array.accumulateAndGet(2, 4, (x, y) -> x * y))
          .append(array.length()).append(array).append(tried(() -> array.get(3))).append(tried(() -> array.compareAndSet(-1, 0, 0)));
        String same = new String("s");
        sb.append(' ').append(ref.compareAndSet(same, "t")).append(ref.compareAndSet("s", "t")).append(ref.getAndSet(null)).append(ref.compareAndSet(null, same))
          .append(ref.compareAndExchange(same, "u") == same).append(ref.updateAndGet(s -> s + "!")).append(ref.weakCompareAndSetPlain("zzz", "y"));
        return sb.toString();
    }

    /** Segments of memory: their bounds, their alignment, their end. */
    public static String segments(int a) {
        StringBuilder sb = new StringBuilder();
        MemorySegment kept;
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment s = arena.allocate(16, 8);
            kept = s;
            s.set(ValueLayout.JAVA_INT, 4, 0x01020304 + a);
            s.set(ValueLayout.JAVA_BYTE, 15, (byte) 9);
            sb.append(s.byteSize()).append(s.get(ValueLayout.JAVA_BYTE, 4) != 0).append(s.get(ValueLayout.JAVA_LONG, 0) != 0).append(s.get(ValueLayout.JAVA_LONG, 8) != 0)
              .append(s.get(ValueLayout.JAVA_INT.withOrder(ByteOrder.BIG_ENDIAN), 4) == Integer.reverseBytes(0x01020304 + a));
            for (long at : new long[] {12, 13, 16, -1, 14}) {
                sb.append(' ').append(tried(() -> s.get(ValueLayout.JAVA_INT, at))).append('/').append(tried(() -> s.get(ValueLayout.JAVA_INT_UNALIGNED, at)))
                  .append('/').append(tried(() -> s.get(ValueLayout.JAVA_BYTE, at)));
            }
            MemorySegment slice = s.asSlice(4, 8), readOnly = s.asReadOnly();
            sb.append(' ').append(slice.byteSize()).append(slice.get(ValueLayout.JAVA_INT, 0) == s.get(ValueLayout.JAVA_INT, 4)).append(tried(() -> s.asSlice(10, 8).byteSize()))
              .append(tried(() -> s.asSlice(17).byteSize())).append(s.asSlice(16).byteSize()).append(tried(() -> { readOnly.set(ValueLayout.JAVA_BYTE, 0, (byte) 1); return "set"; }))
              .append(readOnly.isReadOnly()).append(slice.isNative()).append(slice.address() - s.address()).append(tried(() -> s.asSlice(1, 8, 4).byteSize()));
            MemorySegment text = arena.allocateFrom("héllo" + (a & 7));
            sb.append(' ').append(text.byteSize()).append(text.getString(0)).append(text.getString(1).length()).append(tried(() -> text.asSlice(0, 3).getString(0)));
            s.fill((byte) 1);
            MemorySegment other = arena.allocate(16);
            other.copyFrom(s);
            other.set(ValueLayout.JAVA_BYTE, 9, (byte) 2);
            sb.append(' ').append(s.mismatch(other)).append(s.mismatch(s)).append(s.asSlice(0, 4).mismatch(other)).append(MemorySegment.mismatch(s, 10, 16, other, 10, 16))
              .append(tried(() -> { other.copyFrom(arena.allocate(17)); return "copied"; })).append(other.toArray(ValueLayout.JAVA_BYTE).length)
              .append(tried(() -> other.toArray(ValueLayout.JAVA_INT).length)).append(tried(() -> arena.allocate(15).toArray(ValueLayout.JAVA_INT).length));
            ByteBuffer asBuffer = s.asByteBuffer();
            sb.append(' ').append(asBuffer.capacity()).append(asBuffer.isDirect()).append(asBuffer.get(3)).append(asBuffer.order())
              .append(MemorySegment.ofBuffer(asBuffer.position(4)).byteSize());
            MemorySegment onHeap = MemorySegment.ofArray(new int[] {1, 2, a});
            sb.append(' ').append(onHeap.byteSize()).append(onHeap.isNative()).append(onHeap.get(ValueLayout.JAVA_INT, 4)).append(tried(() -> onHeap.get(ValueLayout.JAVA_LONG, 0)))
              .append(tried(() -> onHeap.get(ValueLayout.JAVA_LONG_UNALIGNED, 0) != 0)).append(tried(() -> onHeap.address())).append(onHeap.heapBase().isPresent())
              .append(s.heapBase().isPresent()).append(tried(() -> MemorySegment.ofArray(new byte[4]).get(ValueLayout.JAVA_INT, 0)))
              .append(tried(() -> MemorySegment.ofArray(new byte[4]).get(ValueLayout.JAVA_INT_UNALIGNED, 0)));
            SegmentAllocator slicing = SegmentAllocator.slicingAllocator(arena.allocate(24, 8));
            MemorySegment first = slicing.allocate(3), second = slicing.allocate(ValueLayout.JAVA_LONG), third = slicing.allocate(4);
            sb.append(' ').append(second.address() - first.address()).append(third.address() - first.address()).append(tried(() -> slicing.allocate(8).byteSize()))
              .append(tried(() -> arena.allocate(-1).byteSize())).append(tried(() -> arena.allocate(8, 3).byteSize())).append(arena.allocate(0).byteSize())
              .append(arena.allocate(MemoryLayout.structLayout(ValueLayout.JAVA_INT, ValueLayout.JAVA_INT), 3).byteSize());
            Thread[] thread = new Thread[1];
            String[] seen = new String[1];
            thread[0] = new Thread(() -> seen[0] = tried(() -> s.get(ValueLayout.JAVA_BYTE, 0)));
            thread[0].start();
            try {
                thread[0].join();
            } catch (InterruptedException e) {
                seen[0] = "interrupted";
            }
            sb.append(' ').append(seen[0]).append(s.isAccessibleBy(Thread.currentThread())).append(s.scope().isAlive());
        }
        sb.append(' ').append(tried(() -> kept.get(ValueLayout.JAVA_BYTE, 0))).append(kept.scope().isAlive()).append(kept.byteSize());
        Arena shared = Arena.ofShared();
        MemorySegment sharedSegment = shared.allocate(8);
        shared.close();
        sb.append(tried(() -> sharedSegment.get(ValueLayout.JAVA_BYTE, 0))).append(tried(() -> { shared.close(); return "closed twice"; }))
          .append(tried(() -> shared.allocate(1).byteSize())).append(tried(() -> { Arena.global().close(); return "closed"; }))
          .append(tried(() -> { Arena.ofAuto().close(); return "closed"; })).append(MemorySegment.NULL.byteSize()).append(MemorySegment.NULL.address());
        return sb.toString();
    }
}
