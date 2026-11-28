#!/usr/bin/env python3
"""Summarise the differences between two outcome files: unsupported reasons and kinds of mismatch.
   scripts/diffsum.py <expected> <actual>"""
import collections, sys
exp={l.split(' ',1)[0]:l.rstrip('\n').split(' ',1)[1] for l in open(sys.argv[1])}
act={l.split(' ',1)[0]:l.rstrip('\n').split(' ',1)[1] for l in open(sys.argv[2]) if ' ' in l}
c=collections.Counter(); ex={}; uns=collections.Counter()
for k,e in exp.items():
    a=act.get(k,'<none>')
    if a==e: continue
    if a.startswith('envdep '):
        uns['(environment-dependent)' + ('' if a[7:]==e else ' and this JVM differs from the typical environment')]+=1; continue
    if a.startswith('unsupported '):
        try: r=bytes.fromhex(a.split(' ')[1]).decode()
        except Exception: r=a
        uns[r[:120]]+=1
    else:
        key=(' '.join(e.split(' ')[0:2])[:50], ' '.join(a.split(' ')[0:2])[:50]); c[str(key)]+=1; ex.setdefault(str(key),(k,e[:230],a[:230]))
print("UNSUPPORTED reasons:")
for r,n in uns.most_common(30): print("  ",n, r)
print("MISMATCH kinds:")
for r,n in c.most_common(20): print("  ",n, r, "\n      ", ex[r])
