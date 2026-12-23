"""Independent replay of the 292 finite witnesses. Standard library only.
The deduction from these witnesses to failure is checked in Family142.lean.
Run 'python Replay142.py' in this directory, or supply the CSV as an argument.
"""
from pathlib import Path
from itertools import product
from collections import Counter
import csv,sys

def instruction(text):
    if text=='-':
        return None
    bit,side,q=text
    return int(bit), (1 if side=='R' else -1),ord(q)-65

def table(u,v,alt):
    # State names before renumbering. A is 0, L is 11, O is 14.
    s='1RA 0RE 1RB 1RP 1RN 1LC 1LQ 1LD 1RM 0RL 0LJ 0RF 0LG 1LH 0LI 0LH 0RA 0RB 1LG 1RK - 0RF 0RO - 0RM 0RF 0LR 0RD 1LN 0RJ 0RP 1LJ 1LR 0RO 1LC 0LD'.split()
    s[23]=alt
    def flip(states,positions):
        for q in states:
            s[2*q],s[2*q+1]=s[2*q+1],s[2*q]
        for i in positions:
            s[i]=str(1-int(s[i][0]))+s[i][1:]
    if u: flip([0,1],[13,14,15])
    if v: flip([4,12,15],[12,18])
    return [instruction(x) for x in s]

def forward(m,p,q,t):
    cells=set(range(p+1))|set(range(p+2,p+q+3))
    head,state=0,14
    for _ in range(t):
        op=m[2*state+(head in cells)]
        if op is None:
            raise ValueError('Unexpected early halt')
        bit,step,state=op
        if bit:
            cells.add(head)
        else:
            cells.discard(head)
        head+=step
    return state, sum(1<<(head-x-1) for x in cells if x<head), sum(1<<(x-head) for x in cells if x>=head)

def require(ok,line):
    if not ok:
        raise ValueError(f'Incorrect or incomplete witness at CSV line {line}')

def replay(file):
    seen=set()
    counts=Counter()
    with file.open(encoding='utf-8-sig',newline='') as f:
        rows=csv.reader(f)
        next(rows)
        for n,row in enumerate(rows,start=2):
            u,v,a=map(int,row[:3])
            alt,reason=row[3:5]
            expected='-' if a==-1 else f'{a&1}{"R" if a&2 else "L"}{chr(65+a//4)}'
            require(alt==expected and (u,v,a) not in seen,n)
            seen.add((u,v,a))
            m=table(u,v,alt)
            p,q,i=map(int,row[5:8])
            require(p>=2 and q>=2 and (p+q)%2==1 and i>=0,n)
            c,l,r=x=forward(m,p,q,i)
            require(x==tuple(map(int,row[11:14])),n)
            if reason=='halt':
                require(m[2*c+(r&1)] is None and l!=1,n)
            elif reason=='drift':
                require(r==0 and m[2*c] in [(0,1,c),(1,1,c)],n)
            elif reason in ['cycle','meet']:
                y,b,j=map(int,row[8:11])
                require(j>=0 and forward(m,y,b,j)==x,n)
                if reason=='cycle':
                    require((p,q)==(y,b) and i!=j,n)
                else:
                    require(2<=y<p and q>=3 and p+q==y+b and i-j==int(row[14]),n)
                    if i>j:
                        state=forward(m,p,q,i-j)[0]
                        require(state!=14 and state==int(row[15]),n)
            else:
                raise ValueError(reason)
            counts[reason]+=1
    require(seen==set(product(range(2),range(2),range(-1,72))),'coverage')
    print(len(seen),'checked',dict(sorted(counts.items())))

if __name__=='__main__':
    replay(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('evidence.csv'))
