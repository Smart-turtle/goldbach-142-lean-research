"""比较两张单孔试除表。只用 Python 标准库，未定义的控制转移写为问号。"""
import csv
from pathlib import Path
import sys
from math import isqrt
one = '1RA 1RK 0RB 1RF ? 0RN 1RO 0RM - 1RD 1LL 0RF 1LG 1LH 0LH 0LI 0RA 1RB ? 1RE 1RD 1RC 0LG 1RM 0LL 0RM 0RM 0RN ? 0RJ ? ? ? ? ? ?'
two = '1RA 1RJ 0RB 0RC 1LD 1RC 0RH 0LF - 1RM 1LG 1LF 0LG 0LI 0LD 1RH 0RA 1RB 1RK 1RL 1RO 1LN ? 0RP 1RO 0LB ? 1RE ? 0RN 1RH 1RP ? ? ? ?'
def verify_step(n, stride):
    # 起始块右边留一个 0，在其后放一个固定的非空块。
    tasks = list(range(n-2,0,-stride))
    d = next((i for i in tasks if n%i == 0), 1)
    tests = tasks[:tasks.index(d)+1] if tasks else []
    prim = all(n%i for i in range(2,isqrt(n)+1))
    assert prim == (d==1)
    raw, comp, mark = (one, 'C', 'K') if stride==1 else (two, 'L', 'J')
    table = raw.split()
    word = set(range(n+1)) | set(range(n+2,n+7))
    target = word-{0}
    end = n+2 if prim else n-d+2
    if prim: target.add(n+1)
    else: target.remove(end)
    q,x='O',0
    checked=[]
    for t in range(1+12*n**3):
        if x==end and q==('O' if prim else comp):
            assert target==word and checked==tests,(n,word,target,checked,tests)
            return d,len(checked),t
        if q==mark: checked.append(n-x+1)
        instr=table[(ord(q)-65)*2+int(x in word)]
        assert len(instr)==3,(n,q,x,instr)
        (word.add if instr[0]=='1' else word.discard)(x)
        x+=1 if instr[1]=='R' else -1
        q=instr[2]
    raise ValueError((n, stride))
def main(folder,top=48):
    if not __debug__:raise ValueError('需要开启断言')
    rows=[]
    for n in range(2,top+1):
        d,a,b=verify_step(n,1)
        e,c,g=verify_step(n,2)
        rows.append([n,d,e,a,c,b,g])
    with (folder/'TM18-隔项试除对照.csv').open('w',encoding='utf-8-sig',newline='')as f:
        wr=csv.writer(f)
        wr.writerow(['输入','基准因数','隔项因数','基准试除轮数','隔项试除轮数','基准指令数','隔项指令数'])
        wr.writerows(rows)
    lines=['# 第 142 题 · 隔项试除与指令数','',
           '两张固定转移表从同一带出发，检查左块 n，右边是一个分隔符和固定 5 个 1。逐指令运行，检查实际访问的试除数、首个因数、出口、头位置及完整纸带。n=2 直接退出。素性另以平方根试除核对。','',
           '基准表从 n−2 逐一向下试，另一张从 n−2 每次减 2。遇到的首个因数可能不同，合数出口按实际因数定位。两张表的内部编码也有差异。','',
           '|输入|个数|基准轮数|隔项轮数|基准指令|隔项指令|指令数之比|','|---|---:|---:|---:|---:|---:|---:|']
    for label,group in [('全部',rows),('素数',[r for r in rows if r[1]==1]),('合数',[r for r in rows if r[1]!=1])]:
        u,v,x,y=(sum(r[i]for r in group)for i in range(3,7))
        s=f'|{label}|{len(group)}|{u:,}|{v:,}|{x:,}|{y:,}|{x/y:.3f}×|'
        lines.append(s)
        print(s)
    lines.extend(['',f'范围为 2 至 {top}。逐个输入的计数见同名对照 CSV。比例基于总指令数，不代表搜索耗时、模型用量或完整证明提速。','',
        '代价是可用控制转移从 9 格减至 7 格。隔项试除算术已由 Lean 对任意 n≥3 验证。这张较快的具体表只做了有限回放，未证明整机。'])
    (folder/'TM18-隔项试除实测.md').write_text(chr(10).join(lines)+chr(10),encoding='utf8')
if __name__=='__main__':main(Path(__file__).resolve().parent)

