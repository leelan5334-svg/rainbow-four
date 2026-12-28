"""Check the numerical premises and finite base intervals of the continuation argument.
This parses the recorded computations. Rerun the search for a fresh upper proof.
"""
from pathlib import Path
import ast,re
R=Path(__file__).resolve().parents[1]
text=(R/'review/computations.txt').read_text(encoding='utf8')
recent=(R/'research/frontier.txt').read_text(encoding='utf8')
def check(x,label):
    if not x:raise ValueError(label)
a={}
for row in text.splitlines():
    m=re.match(r'^\s*(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+\d+\s+\d+\s+\d+\s+\[',row)
    if m and int(m[1])<=12 and int(m[2])==8*int(m[1])+2:a[int(m[1])]=int(m[4])
for m in re.finditer(r'(?m)^Full +(\d+) +edges +\d+ +upper= *(\d+)',text):a[int(m[1])]=int(m[2])
for n in (18,19,20,21):
    reports=re.findall(rf'(?m)^L={n}, order=([12]), edges=(\d+), upper tested=(\d+), exists=False, lower=(\d+), nodes=(\d+), ranks=(\[.*?\])\.',text+'\n'+recent)
    exact=[r for r in reports if r[2]==r[3]]
    check(len(exact)==2 and {r[0] for r in exact}=={'1','2'},('orders',n))
    check(len({r[1:4] for r in exact})==1,('agreement',n))
    for row in exact:
        ranks=ast.literal_eval(row[5])
        check(sum(ranks)==int(row[4]) and len(ranks)==int(row[2])+2,('histogram',n))
    a[n]=int(exact[0][2])
known=[5,5,6,6,7,8,8,9,10,10,11,12,12,12,13,14,14,15,16,16,17]
check([a[i] for i in range(1,22)]==known,'a')
K={int(m[1]):int(m[2]) for m in re.finditer(r'(?m)^Tail +(\d+) +edges +\d+ +K= *(\d+)',text)}
check([K[i] for i in range(1,15)]==[3,3,4,5,6,7,8,8,10,10,12,12,14,14],'K')
U=dict(a)
for n in range(22,36):
    U[n]=min(U[n-t]+K[t] for t in K if n-t>=t)
print('PASS a(1)..a(21):',*[a[i] for i in sorted(a)])
for i,c in [(14,2),(17,3),(28,4)]:
    check(all(U[j]<=j-c for j in range(i,i+8)),('induction',i,c))
    print('Base interval',i,'to',i+7,'upper bounds',*[U[j] for j in range(i,i+8)])
print('PASS all base intervals. Apply K(8)=8 for the induction in frontier.md.')
