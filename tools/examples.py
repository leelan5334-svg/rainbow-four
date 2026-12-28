"""复算总览里的例子及其转录。只用标准库，不代替一般定理的证明。"""
from pathlib import Path
from fractions import Fraction as F
from math import ceil, isqrt, log, sqrt
from itertools import combinations, permutations
import re, json, gzip, csv

HERE=Path(__file__).resolve().parents[1]
P=HERE/'problems'
src=(HERE/'RESULTS.md').read_text(encoding='utf8')
if not __debug__:raise SystemExit('Run without -O')

# 对十个点穷举无色名的所有集合划分，直接检查最小星图。
def dist(u,v):
    i,x=divmod(u,5);j,y=divmod(v,5)
    return (i!=j)+((x!=0)+(y!=0) if x!=y else 0)
seqs={tuple(sorted((a,b,c,d))) for a,b,c,d in permutations(range(10),4)
      if dist(a,b)==dist(b,c)==dist(c,d)}
assert len(seqs)==80
bylast=[[q for q in seqs if q[-1]==v] for v in range(10)]
def best(a,n):
    i=len(a)
    if i==10:return n
    res=0
    for col in range(n+1):
        b=a+[col]
        if all(len({b[k] for k in q})<4 for q in bylast[i]):
            res=max(res,best(b,max(n,col+1)))
    return res
assert best([],0)+1==5
raw=(HERE/'交付/延长树臂/README.md').read_text(encoding='utf8')
old=next(t for t in raw.splitlines() if t.startswith('| $a_L$ | 5 |'))
new=[t for t in src.splitlines() if t.startswith('| 最少颜色数 |')]
assert re.findall(r'\d+',old)==re.findall(r'\d+',' '.join(new))
assert [sum((t//(5**j)%5)**2 for j in range(3)) for t in (11,27,35)]==[5]*3
assert list(range(11,36,8))==[11,19,27,35]
assert 2*sqrt(2*log(2500/971))<2.751
print('彩虹四项  80 个四元组的首项穷举得到 5。前 20 项与归档相同，五进制反例和常数通过。')
import runpy
for note in ('check_frontier.py','check_bounds.py'):
    runpy.run_path(str(HERE/'research'/note),run_name='__main__')
