from collections import Counter
from pathlib import Path
for mode,files in [('guard',['test','full']),('effect',['signs'])]:
 counts=Counter();high={}
 for name in files:
  for row in Path(name).read_text().splitlines():
   tag,*xs=row.split()
   if tag=='hist':counts[int(xs[0])]+=int(xs[1])
   else:
    assert tag=='hit'
    m,d,s,t=map(int,xs)
    if d>=49:high[m]=(d,s,t)
 assert sum(counts.values())==2**21
 assert all(k%2==0 for k in counts.values())
 assert all(high[(2**21-1)^m][0]==d for m,(d,s,t) in high.items())
 print(mode,sorted(counts.items()),len(high))
 for m,(d,s,t) in high.items():
  if m < 2**20: print(m,d,s,t)
