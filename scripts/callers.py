#!/usr/bin/env python3
"""Which methods of a text IR contain an instruction that mentions a given text (hex-decoded)?
   scripts/callers.py <program.ir> <substring of method key or of an unsupported reason>"""
import sys
ir=open(sys.argv[1]).read().split('\n'); needle=sys.argv[2]
names={}; cur=None
for l in ir:
    if l.startswith('method ') or l.startswith('native '):
        p=l.split(' '); names[p[1]]=bytes.fromhex(p[-1]).decode()
ids={i for i,n in names.items() if needle in n}
cur=None; hits={}
for l in ir:
    if l.startswith('method '): cur=names[l.split(' ')[1]]
    elif l=='end': cur=None
    elif cur:
        t=l.split(' ')
        if t[0] in ('invokestatic','invokeinterface') and len(t)>2 and t[2] in ids: hits.setdefault(cur,set()).add(names[t[2]])
        elif t[0] in ('invokespecial','invokevirtual') and t[1] in ids: hits.setdefault(cur,set()).add(names[t[1]])
        elif t[0]=='unsupported' and needle in bytes.fromhex(t[1]).decode(errors='replace'): hits.setdefault(cur,set()).add('unsupported')
for k in sorted(hits)[:int(sys.argv[3]) if len(sys.argv)>3 else 25]: print(k[:110], '->', sorted(hits[k])[0][:60])
print(len(hits),'methods')
