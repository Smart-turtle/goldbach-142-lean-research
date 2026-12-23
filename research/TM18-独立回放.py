"""Goldbach 第 142 题的独立回放。仅用 Python 标准库。不要用 -O 模式运行。
字母 A..R 对应 0..17，状态编号与单孔 Lean 文件一致。
命令 python TM18-独立回放.py 默认检查 1 ≤ p ≤ 21 和 2 ≤ q ≤ 21。
此脚本只核对部分结论与反例，不进行网络操作。
"""
from itertools import product
from math import isqrt
import sys

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def max_factor(n):
    return next((n // d for d in range(2, isqrt(n) + 1) if not n % d), 1)

def core(u, j, w, controller=False):
    U, J, W = str(u), str(j), str(w)
    V, K = str(1-u), str(1-j)
    def pol(b, x, y):
        return [y, x] if b else [x, y]
    t = {
        'A': pol(u, '1RA', '1RK'),
        'B': pol(u, '0RB', J+'RF'),
        'C': ['?', '?'],
        'D': [W+'RO', K+'RM'],
        'E': ['-', J+'RD'],
        'F': ['1LL', K+'RF'],
        'G': pol(j, V+'LH', '1LG'),
        'H': [U+'LH', U+'LI'],
        'I': ['0RA', '1RB'],
        'J': ['?', '1RE'],
        'K': [J+'RD', J+'RP'],
        'L': pol(j, J+'RM', '0LG'),
        'M': ['0LL', K+'RM'],
        'N': [K+'RM', K+'RN'],
        'O': ['?', '0RJ'],
        'P': ['?', K+'RN'],
        'Q': ['?', '?'],
        'R': ['?', '?']
    }
    if controller:
        assert j == w == 1
        t['P'][0] = '1RC'
        t['C'] = ['1RQ', '1RC']
        t['Q'] = ['0LR', '0RC']
        t['R'] = ['0LO', '1LR']
        t['J'][0] = '1LQ'
        t['O'][0] = '0RO'
    return t

def pair(p,q):
    return set(range(0,p+1)) | set(range(p+2,p+q+3))

def after(p,q,j,w):
    tape = pair(p,q)
    for n,base in [(p,0),(q,p+2)]:
        tape.discard(base)
        if n == 1:
            return ('E',base+2,tape)
        if not prime(n):
            k = base + n - max_factor(n) + 2
            if not j:
                tape.discard(k-1)
            tape.discard(k)
            return ('P',k,tape)
        if not j:
            tape.discard(base+n)
        if w:
            tape.add(base+n+1)
    return ('O',p+q+4,tape)

def replay(t, q, tape, bound):
    tape = set(tape)
    h = 0
    for i in range(bound+1):
        a = t[q][int(h in tape)]
        yield i, q, h, tape, a
        if a in ['?', '-']:
            return
        (tape.add if a[0] == '1' else tape.discard)(h)
        h += 1 if a[1] == 'R' else -1
        q = a[2]

def verify(top=21):
    if not __debug__ or top < 2:
        raise ValueError("请开启断言并选用不小于 2 的上界")
    tests = list(product(range(1,top+1),range(2,top+1)))
    for u,j,w in product([0,1],repeat=3):
        t = core(u,j,w)
        assert sum(a == '?' for row in t.values() for a in row) == 9
        max_t = 0
        for p,q in tests:
            expect = after(p,q,j,w)
            for i,s,h,tape,a in replay(t,'O',pair(p,q),32*(p+q+1)**3):
                if a in ['?', '-']:
                    assert i > 0 and (s,h,tape) == expect
                    max_t = max(i,max_t)
                    break
            else:
                raise AssertionError(('超时',u,j,w,p,q))
        print('试除出口',u,j,w,len(tests),'组，最大步数',max_t)
    for u in [0,1]:
        t = core(u,1,1,True)
        assert t['E'][0] == '-'
        counts = [0,0,0]
        for p,q in tests:
            if p == 1:
                goal, state, k = {-1,*range(1,q+2)},'E',0
            elif not (prime(p) and prime(q)):
                goal,state,k = pair(p-1,q+1),'O',1
            else:
                goal,state,k = pair(p+q,2),'O',2
            for i,s,h,tape,a in replay(t,'O',pair(p,q),32*(p+q+1)**3):
                if i > 0 and s == state and {x-h for x in tape} == goal:
                    assert k != 2
                    counts[k] += 1
                    break
                if s == 'O' and h > max(tape,default=h) and a == '0RO':
                    assert k == 2
                    counts[k] += 1
                    break
            else:
                raise AssertionError(('未到达预期出口',u,p,q))
        print('控制器',u,'精确停机、非双素回写、双素右移',counts)
        boots = []
        for start in t:
            for i,s,h,tape,a in replay(t,start,set(),800):
                if i>0 and s=='O' and {x-h for x in tape} == pair(2,2):
                    boots.append((start,i))
                    break
        print('800 步内空白启动命中',boots)
if __name__=='__main__':
    verify(int(sys.argv[1]) if len(sys.argv)>1 else 21)
