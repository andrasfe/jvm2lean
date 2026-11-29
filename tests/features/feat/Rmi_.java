package feat;

import java.rmi.Remote;
import java.rmi.RemoteException;
import java.rmi.registry.LocateRegistry;
import java.rmi.registry.Registry;
import java.rmi.server.UnicastRemoteObject;
import java.util.Arrays;
import java.util.List;

/** Remote method invocation over the loopback interface: a registry, an exported object, a
 *  stub that is a proxy, arguments and results that are serialized, an exception that comes
 *  back from the other side. */
public class Rmi_ {
    public interface Counter extends Remote {
        int add(int n) throws RemoteException;
        List<String> describe(String prefix, int[] values) throws RemoteException;
        void fail(String why) throws RemoteException;
    }

    static class CounterImpl implements Counter {
        private int total;
        public synchronized int add(int n) { total += n; return total; }
        public List<String> describe(String prefix, int[] values) { return List.of(prefix + total, Arrays.toString(values)); }
        public void fail(String why) { throw new IllegalStateException(why); }
    }

    public static String registry(int a) throws Exception {
        System.setProperty("java.rmi.server.hostname", "127.0.0.1");
        CounterImpl impl = new CounterImpl();
        Registry reg = LocateRegistry.createRegistry(0);
        try {
            Counter stub = (Counter) UnicastRemoteObject.exportObject(impl, 0);
            reg.rebind("counter", stub);
            Counter found = (Counter) reg.lookup("counter");
            int first = found.add(a);
            int second = found.add(2);
            String failed;
            try {
                found.fail("no " + (a & 7));
                failed = "returned";
            } catch (IllegalStateException e) {
                failed = e.getMessage();
            }
            String missing;
            try {
                reg.lookup("nothing");
                missing = "found";
            } catch (java.rmi.NotBoundException e) {
                missing = e.getClass().getSimpleName() + ":" + e.getMessage();
            }
            return first + " " + second + " " + found.describe("t", new int[] {a, 1}) + " " + failed + " " + missing + " " + Arrays.toString(reg.list())
                + " " + java.lang.reflect.Proxy.isProxyClass(found.getClass()) + " " + (found != impl) + " " + impl.add(0);
        } finally {
            UnicastRemoteObject.unexportObject(impl, true);
            UnicastRemoteObject.unexportObject(reg, true);
        }
    }
}
