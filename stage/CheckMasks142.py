"""Check instruction support, disjointness and counts with a coordinate tape.
Usage: python CheckMasks142.py [input evidence.csv] [output masks.csv]
"""
from Replay142 import replay,table
from pathlib import Path
from itertools import combinations
from collections import Counter
import csv,sys

def support(m,p,q,n):
    cells=set(range(p+1))|set(range(p+2,p+q+3))
    head,state=0,14
    used=0
    for j in range(n):
        index=2*state+(head in cells)
        used |= 1<<index
        if m[index] is None:
            if j+1!=n:
                raise ValueError('Premature halt')
            break
        bit,dr,state=m[index]
        (cells.add if bit else cells.discard)(head)
        head+=dr
    return used

def compute(source,output=None):
    replay(source)
    rows=[]
    patterns={}
    with source.open(encoding='utf-8-sig',newline='') as f:
        for a in list(csv.reader(f))[1:]:
            u,v,alt=map(int,a[:3])
            m=table(u,v,a[3])
            reason=a[4]
            p,q,i=map(int,a[5:8])
            mask=support(m,p,q,i+int(reason in ('drift','halt')))
            if reason in ('meet','cycle'):
                y,b,j=map(int,a[8:11])
                mask|=support(m,y,b,j)
                if reason=='meet' and j<i:
                    if support(m,p,q,i-j)&~mask:
                        raise ValueError('Missing prefix')
            fixed={s:m[s] for s in range(36) if mask>>s&1}
            if not {0,8,23}<=fixed.keys():
                raise ValueError('Missing distinguishing cell')
            free=sorted(set(range(36))-fixed.keys())
            patterns[u,v,alt]=fixed
            rows.append([u,v,alt,a[3],reason,mask,len(free),' '.join(map(str,free)),73**len(free)])
    for x,y in combinations(patterns.values(),2):
        if all(x[i]==y[i] for i in x.keys()&y.keys()):
            raise ValueError('Overlapping patterns')
    d=Counter(r[6] for r in rows)
    tot=sum(r[-1] for r in rows)
    if tot!=sum(v*73**k for k,v in d.items()):
        raise ValueError('Bad count')
    print('disjoint pairs',len(rows)*(len(rows)-1)//2,'classes by free slots',dict(sorted(d.items())))
    print('labeled tables (entry 14)',tot)
    if output:
        with output.open('w',encoding='utf-8-sig',newline='') as g:
            w=csv.writer(g)
            w.writerow('u v code instruction reason fixed_mask free_count free_slots labeled_tables'.split())
            w.writerows(rows)
    return rows

if __name__=='__main__':
    root=Path(__file__).parent
    src=Path(sys.argv[1]) if len(sys.argv)>1 else root/'strong.csv'
    out=Path(sys.argv[2]) if len(sys.argv)>2 else None
    result=compute(src,out)
    if not out:
        with (root/'masks.csv').open(encoding='utf-8-sig',newline='') as f:
            if list(csv.reader(f))[1:]!=[list(map(str,row))for row in result]:
                raise ValueError('Mask list mismatch')
        print('all mask rows checked')
