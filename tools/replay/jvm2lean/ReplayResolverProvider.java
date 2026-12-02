package jvm2lean;

import java.net.InetAddress;
import java.net.UnknownHostException;
import java.net.spi.InetAddressResolver;
import java.net.spi.InetAddressResolverProvider;
import java.util.stream.Stream;

/**
 * The resolver of a run that replays a recording (jvm2lean.Recording): the hosts of the
 * recording are the loopback address, where the harness serves their recorded replies; any
 * other name as the system resolves it.  On the class path (out/tools-replay) only for such
 * runs: other runs see the JDK's own resolver.
 */
public final class ReplayResolverProvider extends InetAddressResolverProvider {
    @Override
    public InetAddressResolver get(Configuration configuration) {
        Recording.systemResolver = host -> {
            try {
                return configuration.builtinResolver().lookupByName(host,
                    InetAddressResolver.LookupPolicy.of(InetAddressResolver.LookupPolicy.IPV4)).toList();
            } catch (UnknownHostException e) {
                return java.util.List.of();
            }
        };
        return new InetAddressResolver() {
            @Override
            public Stream<InetAddress> lookupByName(String host, LookupPolicy policy) throws UnknownHostException {
                Recording r = Recording.active;
                if (r != null && r.hosts.containsKey(host))
                    return Stream.of(InetAddress.getByAddress(host, new byte[] {127, 0, 0, 1}));
                return configuration.builtinResolver().lookupByName(host, policy);
            }

            @Override
            public String lookupByAddress(byte[] addr) throws UnknownHostException {
                return configuration.builtinResolver().lookupByAddress(addr);
            }
        };
    }

    @Override
    public String name() {
        return "jvm2lean replay";
    }
}
