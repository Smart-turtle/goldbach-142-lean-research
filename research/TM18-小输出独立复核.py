# -*- coding: utf-8 -*-
# 本地有限检验，对照机来自 Marscarponetomako 的递增试除 19 态构造及相同回写结构下的变体。
# 命令行在本文件所在目录运行 python TM18-小输出独立复核.py
import json, csv, time, statistics, hashlib
from pathlib import Path
base=Path(__file__).resolve().parent
def number(z):
    if len(z)!=3: return -1
    return 4*(ord(z[2])-65)+2*(z[1]=='R')+int(z[0])
def parse(s):
    return tuple(number(x) for x in s.split())
def trial(m,z):
    l,r,L,R,s,t,cap,alternate=z
    for i in range(cap+1):
        if s==t and l==L and (r==R or alternate and r==alternate):return True,i
        if i==cap:break
        a=m[2*s+(r&1)]
        if a<0:break
        if a&2:l,r=2*l+(a&1),r>>1
        else:l,r=l>>1,((r&~1)|(a&1))*2+(l&1)
        s=a>>2
    return False,i
def verify():
    rows=list(csv.DictReader((base/'TM18-小输出排除381族.csv').open(encoding='utf-8-sig')))
    seen=set()
    ms=[]
    for row in rows:
        m=parse(row['source'])
        pat=parse(row['pattern'])
        code=int(row['hex'],0)
        t=int(row['steps'])
        # 掉头点用两个独立栈以外的坐标集合复查。
        h=0;s=14;ones={0,1,2,*range(4,12)}
        cells=set()
        for i in range(t+1):
            if s==14 and ones=={h,h+1,*range(h+3,h+12)}:
                assert i==t
                break
            assert i<t
            k=2*s+int(h in ones)
            cells.add(k)
            a=pat[k]
            assert a>=0 and a==m[k]
            if a&1:ones.add(h)
            else:ones.discard(h)
            h+=1 if a&2 else -1
            s=a>>2
        assert cells=={j for j,v in enumerate(pat) if v>=0}
        assert sum((v if v>=0 else 127)<<(7*j)for j,v in enumerate(pat))==code
        seen.add((code,t))
        ms.append(m)
    assert len(ms)==len(set(ms))==387 and len(seen)==381
    return ms
controls=['1LK 1LA 0LF 0LB - 1RD 0RO 1LE 1LS 0LN 1RG 1LF 0LM 0RH 0RL 1RH 0LA 1LB 1LQ 1RC 1RP 1RJ 1RL 1RI 0RG 1LM 1LM 1LN 0RE 0RJ 0RR 1RP 0RD 0LK 0LJ 1LE 1LI 0LQ', '1LK 1LA 0LF 0LB - 1RD 0RO 1LE 1LS 0LN 1RG 1LF 0LM 0RH 0RL 1RH 0LA 1LB 1LQ 1RC 1RP 1RJ 1RL 1RI 0RG 1LM 1RM 1LN 0RE 0RJ 0RR 1RP 0RD 0LK 0LJ 1LE 1LI 0LQ', '1LK 1LA 0LF 1LB - 1RD 0RO 0LE 1LS 0LN 1RG 1LF 0LM 0RH 0RL 1RH 0LA 0LB 1LQ 1RC 1RP 1RJ 1RI 1RL 0RG 1LM 1LM 1LN 0RE 0RJ 0RR 1RP 0RD 0LK 0LJ 1LE 1LI 0LQ', '1LK 1LA 0LF 1LB - 1RD 0RO 0LE 1LS 0LN 1RG 1LF 0LM 0RH 0RL 1RH 0LA 0LB 1LQ 1RC 1RP 1RJ 1RI 1RL 0RG 1LM 1RM 1LN 0RE 0RJ 0RR 1RP 0RD 0LK 0LJ 1LE 1LI 0LQ', '1LK 1LA 1LF 0LB - 1RD 0RO 1LE 1LS 1LN 1RG 0LF 0RH 1LM 1RH 0RL 0LA 1LB 1LQ 1RC 1RP 1RJ 1RL 1RI 0RG 0LM 0LM 0LN 0RE 0RJ 0RR 1RP 0RD 0LK 0LJ 1LE 1LI 0LQ', '1LK 1LA 1LF 0LB - 1RD 0RO 1LR 1LS 0LN 1RG 0LF 0RH 1LM 1RH 0RL 0LA 1LB 1LQ 1RC 1RP 1RJ 1RL 1RI 0RG 0LM 0LM 0LN 0RE 0RJ 0RR 1RP 0RD 0LK 0LJ 1LE 1LI 0LQ', '1LK 1LA 1LF 1LB - 1RD 0RO 0LE 1LS 1LN 1RG 0LF 0RH 1LM 1RH 0RL 0LA 0LB 1LQ 1RC 1RP 1RJ 1RI 1RL 0RG 0LM 0LM 0LN 0RE 0RJ 0RR 1RP 0RD 0LK 0LJ 1LE 1LI 0LQ', '1LK 1LA 1LF 1LB - 1RD 0RO 0LR 1LS 0LN 1RG 0LF 0RH 1LM 1RH 0RL 0LA 0LB 1LQ 1RC 1RP 1RJ 1RI 1RL 0RG 0LM 0LM 0LN 0RE 0RJ 0RR 1RP 0RD 0LK 0LJ 1LE 1LI 0LQ']
z=[(0, 0, 0, 119, 0, 14, 90, 0), (0, 59, 1, 14, 14, 2, 35, 0), (0, 119, 0, 479, 14, 14, 94, 0), (0, 239, 0, 959, 14, 14, 120, 247), (0, 479, 0, 495, 14, 14, 165, 0), (0, 503, 0, 507, 14, 14, 165, 0), (0, 495, 0, 1919, 14, 14, 150, 0), (0, 959, 0, 3839, 14, 14, 350, 991), (0, 3839, 0, 15359, 14, 14, 800, 3967), (0, 1919, 0, 1983, 14, 14, 310, 0), (0, 31743, 0, 32255, 14, 14, 900, 0), (0, 32751, 0, 32759, 14, 14, 1050, 0), (0, 32511, 0, 122879, 14, 14, 1200, 32639), (0, 2080767, 0, 7864319, 14, 14, 4600, 2088959), (0, 8127, 0, 30719, 14, 14, 500, 8159), (0, 1007, 0, 1015, 14, 14, 260, 0), (0, 524031, 0, 524159, 14, 14, 1400, 0), (0, 61439, 0, 245759, 14, 14, 2500, 63487), (0, 507903, 0, 1966079, 14, 14, 4600, 516095), (0, 3932159, 0, 15728639, 14, 14, 8500, 4063231), (0, 130023423, 0, 132120575, 14, 14, 7000, 0), (0, 1006632959, 0, 1040187391, 14, 14, 8500, 0), (0, 1015, 0, 3839, 14, 14, 260, 0), (0, 4087, 0, 15359, 14, 14, 520, 0)]

def main():
    ms=verify()+[parse(t)for t in controls]
    assert len(ms)==395 and len(z)==24
    expected=list(range(387,395))
    data=[]
    for j in range(5):
        for k in ((0,1) if j%2==0 else (1,0)):
            batch=(z if not k else z[-2:]+z[:-2])
            steps=0;ok=[];calls=0
            now=time.perf_counter()
            for ix,m in enumerate(ms):
                for q in batch:
                    good,t=trial(m,q)
                    steps+=t
                    calls+=1
                    if not good:break
                else:ok.append(ix)
            elapsed=time.perf_counter()-now
            assert ok==expected
            data.append(dict(run=j,order='front' if k else 'last',cases=len(ms),tests=len(z),calls=calls,executed_steps=steps,controls=len(ok),wall=round(elapsed,6)))
    with (base/'TM18-提前反例实测.csv').open('w',encoding='utf-8-sig',newline='')as f:
        w=csv.DictWriter(f,list(data[0]));w.writeheader();w.writerows(data)
    print('verified',len(ms),len(z))
    for k in ['last','front']:
        r=[q for q in data if q['order']==k]
        print(k,r[0]['executed_steps'],r[0]['calls'],statistics.median([t['wall']for t in r]))
if __name__=='__main__':main()
