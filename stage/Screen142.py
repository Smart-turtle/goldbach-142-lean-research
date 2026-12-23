"""Apply the 292 certified failure patterns to an 18-state table at entry 14.

Use the original numbering and row-major order (state 0 read 0, state 0
read 1, ..., state 17 read 1). Encode halt as -1 or a move as
4*next_state + 2*right + write. A miss says nothing about solvability.
No graph isomorphism, state remapping, or Goldbach service calls.
"""
from pathlib import Path
from itertools import product
from statistics import median
from time import perf_counter
from random import Random
from hashlib import sha256
import argparse,csv,json
from Replay142 import table

MASK_SHA='9ce6a371307fe35773573b12a6cd96d54d14ff05e73ac5e528ced40ff9a85248'

def encode(ins):
    if ins is None:
        return -1
    w,d,q=ins
    return 4*q+2*(d>0)+w

def signature(t):
    return t[0],t[8],t[23]

class Filter:
    def __init__(self,source=None):
        path=Path(source) if source else Path(__file__).with_name('masks.csv')
        raw=path.read_bytes()
        if sha256(raw).hexdigest()!=MASK_SHA:
            raise ValueError('Use the original verified masks.csv file')
        self.rows={}
        self.index={}
        for row in list(csv.reader(raw.decode('utf-8-sig').splitlines()))[1:]:
            u,v,a=tag=tuple(map(int,row[:3]))
            t=tuple(map(encode,table(u,v,row[3])))
            mask=int(row[5])
            fixed=tuple((i,x) for i,x in enumerate(t) if mask>>i&1)
            if not {0,8,23} <= {i for i,x in fixed} or t[23]!=a:
                raise ValueError('Invalid lookup key')
            self.rows[tag]=t,mask
            self.index[signature(t)]=tag,fixed
        if set(self.rows)!=set(product(range(2),range(2),range(-1,72))) or len(self.index)!=292:
            raise ValueError('Inconsistent mask index')

    def lookup(self,t):
        rec=self.index.get(signature(t))
        if rec is None:
            return None
        tag,fixed=rec
        for i,x in fixed:
            if t[i]!=x:
                return None
        return tag

    def scan(self,t):
        for tag,fixed in self.index.values():
            for i,x in fixed:
                if t[i]!=x:
                    break
            else:
                return tag
        return None

    def check(self,t,entry):
        if entry!=14:
            raise ValueError('These patterns require entry state 14')
        if len(t)!=36 or any(type(x) is not int or not -1<=x<72 for x in t):
            raise ValueError('Expected 36 integer instruction codes from -1 to 71')
        return self.lookup(t)

def compare(f):
    rnd=Random(142)
    sample=[]
    edits=hits=0
    for tag,(t,mask) in f.rows.items():
        for _ in range(5):
            r=[x if mask>>i&1 else rnd.randrange(-1,72) for i,x in enumerate(t)]
            if f.check(r,14)!=tag:
                raise ValueError('Lost valid match')
            sample.append(tuple(r))
            k=rnd.choice([i for i in range(36) if mask>>i&1])
            r[k]=(r[k]+2)%73-1
            sample.append(tuple(r))
        r=list(t)
        for i,x in enumerate(t):
            if i==23:
                continue
            for op in range(-1,72):
                if op!=x:
                    r[i]=op
                    got=f.lookup(r)
                    expected=None if mask>>i&1 else tag
                    if got!=expected:
                        raise ValueError((tag,i,x,op,got,expected))
                    edits+=1
                    hits+=int(got is not None)
            r[i]=x
    rnd.shuffle(sample)
    baseline=[f.scan(t) for t in sample]
    times=[[],[]]
    for b in [0,1,1,0,0,1,1,0,0,1]:
        op=f.lookup if b else f.scan
        start=perf_counter()
        match=[op(t)for t in sample]
        elapsed=perf_counter()-start
        if match!=baseline:
            raise ValueError('Index disagrees with sequential scan')
        times[b].append(elapsed)
    if edits!=735840 or hits!=189144:
        raise ValueError('One-edit check failed')
    return dict(sample=len(sample),matched=sum(x is not None for x in baseline),
                changes=edits,rejected=hits,times=times,medians=list(map(median,times)))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--masks',type=Path)
    p.add_argument('--compare',action='store_true')
    p.add_argument('--entry',type=int)
    p.add_argument('codes',type=int,nargs='*')
    args=p.parse_args()
    f=Filter(args.masks)
    if args.compare:
        print(json.dumps(compare(f)))
    elif args.codes:
        r=f.check(args.codes,args.entry)
        print('unknown' if r is None else 'excluded for entry 14, mask label '+str(r))
    else:
        p.print_help()
