"""Only normal counter ticks are machine code. State P is number 15 in the Lean table."""
from pathlib import Path
from math import isqrt
import csv
inst={'I1':'1RB','B0':'0RB','B1':'0RP','P0':'1RP','P1':'1RD',
      'D0':'1LH','D1':'1LF','F0':'1LG','F1':'0LF','G0':'0LG','G1':'0LI',
      'H1':'0LJ','J0':'1LF','J1':'1LJ'}
def tape(b,c,r,k,x):
 assert x>=1
 return '1'*b+'0'*c+'1'+'0'*k+'1'*(r+1)+'0'+'1'*(x-1)
def replay(b,c,r,k,x,used):
 a=list(tape(b,c,r,k,x))
 q,h,t='I',b-1,0
 while True:
  assert 0<=h<len(a)
  s=q+a[h]
  used.add(s)
  v,m,q=inst[s]
  a[h]=v;h+=1 if m=='R' else -1;t+=1
  if q=='I':break
  assert t<4*len(a)
 assert h==b-2 and t==2*(c+k)+7
 return ''.join(a),t
def evaluate(n,test=True):
 assert n>=3
 b=n-2;d=2;c=r=x=0;k=1
 fused=rounds=ticks=steps=0;used=set()
 while True:
  assert c>=0 and b>=0 and r+k+1==d
  assert b+c+r+k+x+1==n and n+b==(b+c+1)*d+r
  if b==0:
   rounds+=1
   assert n//d==c+1 and n%d==r
   if not c or not r:break
   assert x>=2
   d+=1;b=c;c=0;r-=1;k+=2;x-=1
   continue
  if c+r==0:
   fused+=1;b-=1;r=k;k=0;x+=1
   continue
  if test:result,t=replay(b,c,r,k,x,used)
  ticks+=1;steps+=2*(c+k)+7
  b-=1
  if r:r-=1;k+=1;c+=1
  else:r=k;k=0;x+=1
  if test:assert tape(b,c,r,k,x)==result and len(result)==n+1
 z=next((j for j in range(2,isqrt(n)+1)if n%j==0),n)
 assert (not c)==(z==n) and (not c or d==z)
 return dict(n=n,prime=int(not c),last_d=d,outer=rounds,fused=fused,inner=ticks,steps=steps,length=n+1,active=len(used))
def main():
 o=Path(__file__).resolve().parent
 rows=[evaluate(n)for n in range(3,98)]
 for n in range(98,501):evaluate(n,False)
 path=o/'TM18-商余递推实测.csv'
 if path.exists():
  comp={int(row['n']):row for row in csv.DictReader(path.open(encoding='utf-8-sig'))}
  for row in rows:
   old=comp[row['n']]
   assert int(old['primality'])==row['prime']
   for v in ['outer','inner','steps','length']:row['down_'+v]=int(old[v])
 with (o/'TM18-递增试除实测.csv').open('w',encoding='utf-8-sig',newline='')as f:
  w=csv.DictWriter(f,list(rows[0]));w.writeheader();w.writerows(rows)
 for z in (rows,[r for r in rows if r['prime']],[r for r in rows if not r['prime']]):
  print(len(z),max(r['active']for r in z), {v:sum(r[v]for r in z)for v in z[0] if v not in ('n','last_d','length','down_length','prime','active')})
if __name__=='__main__':main()
