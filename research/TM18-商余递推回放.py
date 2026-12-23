# This checks arithmetic states and the inner machine only.
from pathlib import Path
from math import isqrt
import csv
# A=0,...,R=17. C has been remapped to L to agree with the Lean file.
fixed={'B0':'1RB','B1':'0RL','L0':'1RL','L1':'0LD','D0':'1RF','D1':'1LF','F0':'1LG','F1':'0LF','G0':'0LI','G1':'0LG','I1':'0RB'}
def paper(b,c,k,r,x):
 return '1'*b+'0'*c+'1'+'0'*k+'1'+'0'*r+'1'*(x+1)
def replay(used,b,c,k,r,x,guard='01011'):
 h=b-1;s='I';bits=list(paper(b,c,k,r,x)+guard)
 steps=0
 while True:
  assert 0<=h<len(bits)-len(guard)
  i=s+bits[h]
  used.add(i);u,move,s=fixed[i]
  bits[h]=u;h+=1 if move=='R' else -1;steps+=1
  if s=='I':break
  assert steps<=2*len(bits)
 assert h==b-2
 return ''.join(bits[:-len(guard)]),steps
def calculate(n,check=True):
 b=2;d=n-1;r=1;k=d-2;x=1
 clk=outer=active=normal=0;used=set()
 while r:
  assert 0<r<d and n==(b-1)*d+r and k+r+1==d
  outer+=1;normal+=n-d
  d-=1;r-=1;x+=1;c=0
  while b:
   assert b+c+x+r+k==n+1 and x>=b+r and d==k+r+1
   assert n+d==(b+c)*d+b+r
   before=2*c+2*k+5 if k else 2*c+7
   if check:
    s,dt=replay(used,b,c,k,r,x)
    assert before==dt
   b-=1;c+=1
   if k:k-=1;r+=1
   else:k=r;r=0;c+=1;x-=1
   if check:assert paper(b,c,k,r,x)==s and len(s)==n+4
   active+=1;clk+=before
  b=c
 div=n//next((v for v in range(2,isqrt(n)+1)if n%v==0),n)
 assert d==div and n==(b-1)*d and d==k+1
 assert (d==1)==(k==0)
 if not k:assert (b,x)==(n+1,0)
 return dict(n=n,largest_proper_divisor=d,primality=int(not k),outer=outer,inner=active,steps=clk,length=n+4,local_slots=len(used))
def main():
 top=97;rows=[calculate(i)for i in range(3,top+1)]
 for p in range(top+1,501):calculate(p,False)
 with (Path(__file__).resolve().parent/'TM18-商余递推实测.csv').open('w',encoding='utf-8-sig',newline='')as f:
  w=csv.DictWriter(f,list(rows[0]));w.writeheader();w.writerows(rows)
 print(len(rows),sum(i['inner']for i in rows),sum(i['steps']for i in rows),max(i['local_slots']for i in rows))
 print(rows[-1])
if __name__=='__main__':main()
