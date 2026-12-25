from itertools import combinations_with_replacement
from math import comb
def w(h):return (11-h)//2
def cost(h):return ((h-10)**2-h%2)//4
for h in range(22):
 assert cost(h)>=max(0,-w(h))
 if h<=5:assert comb(h,2)<=2*cost(h)
for hs in combinations_with_replacement(range(22),3):
 if sum(hs)!=25 or min(hs)<=6:continue
 charge=0
 for i,h in enumerate(hs):
  if h in (7,8):
   z=sum(w(x) for j,x in enumerate(hs) if j!=i)
   charge+=z*(2 if h==7 else 1)
 assert charge>=4,(hs,charge)
 print(hs,charge)
for t in range(8,17):
 s=42-2*t
 a,r=divmod(s,16-t) if t<16 else (7,0)
 assert a>6 or (16-t)*comb(a,2)+r*a>4*(15-t)
for D in range(8,17):
 best=(-1,)
 for a in range(9,18,2):
  E=2*D-15-(a-9)**2//4
  for p in range(E+1):
   upper=(E-p)*max(8+p,a-3+p)
   best=max(best,(upper,a,p))
 print(D,best[0]/4,2*D,best[1:])
 if D<=14:assert best[0]<8*D
