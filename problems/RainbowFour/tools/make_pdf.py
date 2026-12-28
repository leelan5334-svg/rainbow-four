"""Typeset the Chinese reading edition. Requires ReportLab and the named Windows fonts."""
from pathlib import Path
import os
import re
import math
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "output" / "pdf" / "RainbowFour.pdf"
OUT.parent.mkdir(exist_ok=True, parents=True)
fonts = Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts"
for name, path in [("Song","simsun.ttc"),("Hei","msyh.ttc"),("Bold","msyhbd.ttc"),
                   ("Roman","cambria.ttc"),("Sans","arial.ttf"),("SansB","arialbd.ttf")]:
    fm.registerFont(TTFont(name, str(fonts/path)))
W,H = A4
M = 51
R = W-M
BODY = R-M
ink, muted, teal, orange, rule, pale = map(HexColor,
    ("#182D3B","#516575","#006C68","#AB491E","#B8CDCF","#EDF6F4"))
c = canvas.Canvas(str(OUT),pagesize=A4,pageCompression=1,invariant=1)
c.setTitle("树乘积图的彩虹四项")
c.setAuthor("组合数学研究笔记")
c.setSubject("彩虹四项阈值的近线性下界、次线性上界和最小例子")
pg = 0
lowest = 0


def fw(s, font, size):
    return fm.stringWidth(s,font,size)


def run(x,y,s,font="Hei",size=10,color=ink,align="left"):
    if align == "right":
        x -= fw(s,font,size)
    elif align == "center":
        x -= fw(s,font,size)/2
    require_glyphs(font,s)
    c.setFillColor(color)
    c.setFont(font,size)
    c.drawString(x, H-y, s)


def require_glyphs(font,s):
    chars = fm.getFont(font).face.charToGlyph
    miss = [ch for ch in s if ord(ch) not in chars]
    if miss:
        raise ValueError((font,s,miss))


def line(x,y,u,v,col=rule,w=0.65,dash=None):
    c.saveState()
    c.setStrokeColor(col)
    c.setLineWidth(w)
    if dash:
        c.setDash(dash)
    c.line(x,H-y,u,H-v)
    c.restoreState()


def circle(x,y,r,fill,stroke=None,width=1):
    c.setFillColor(fill)
    c.setStrokeColor(stroke or fill)
    c.setLineWidth(width)
    c.circle(x,H-y,r,stroke=1,fill=1)


def rich(s,size=11.5,zh="Song"):
    # Subscripts and superscripts are scaled text with real baseline offsets.
    parts = []
    for block in re.findall(r"[_^]\{[^{}]*\}|[^_^]+|.",s):
        shift, factor = 0, 1
        if block.startswith("_{") or block.startswith("^{"):
            shift = (0.24 if block[0] == "_" else -0.42)*size
            block, factor = block[2:-1], .695
        for ch in block:
            font = zh if (ord(ch)>=0x2e80 or ch in "、。，：；（）“”《》") else "Roman"
            if ord(ch) not in fm.getFont(font).face.charToGlyph:
                font = "Roman" if font == zh else zh
            h = size*factor*(1.04 if font=="Roman" else 1)
            if parts and parts[-1][1:] == (font,h,shift):
                parts[-1] = (parts[-1][0]+ch,font,h,shift)
            else:
                parts.append((ch,font,h,shift))
    return parts


def rwidth(s,size,zh="Song"):
    return sum(fw(t,f,h) for t,f,h,_ in rich(s,size,zh))


def richline(x,y,s,size=11.5,color=ink,align="left",zh="Song"):
    width = rwidth(s,size,zh)
    if align=="center":
        x -= width/2
    if x < 5 or x+width>W-5:
        raise ValueError(("page overflow",pg,s,x,width))
    for t,f,h,shift in rich(s,size,zh):
        run(x,y+shift,t,f,h,color)
        x += fw(t,f,h)


def page(label,title):
    global pg, lowest
    if pg:
        print(f"Page {pg} content ends at {lowest:.1f} pt")
        if lowest > 764:
            raise ValueError(("content too low",pg,lowest))
        c.showPage()
    pg += 1
    lowest = 119
    c.bookmarkPage(f"p{pg}")
    c.addOutlineEntry(title,f"p{pg}")
    run(M,38,"组合数学研究笔记", "Bold",9,teal)
    run(R,38,"图上的等差数列     /     彩虹四项","Hei",8.6,muted,"right")
    line(M,50,R,50)
    run(M,78,f"{pg:02d}", "SansB",10.5,orange)
    run(M+25,78,label,"Bold",10.3,orange)
    run(M,114,title,"Bold",22,ink)
    line(M,H-48,R,H-48)
    run(M,H-29,"树乘积图的彩虹四项", "Hei",8.6,muted)
    run(R,H-29,f"{pg}   /   12","SansB",9,teal,"right")


def body(y,lines,lead=20.5,size=11.5,color=ink,x=M,width=BODY):
    global lowest
    for s in lines:
        w = rwidth(s,size)
        if w > width+.1:
            print(f"fit p{pg}: {w:.1f}/{width:.1f}  {s}")
            if w > width*1.12:
                raise ValueError("rebreak long line")
        richline(x,y,s,min(size,size*width/max(w,.01)),color)
        lowest = max(lowest,y)
        y += lead
    return y


def section(y,s):
    global lowest
    run(M,y,s,"Bold",13.4,teal)
    lowest = max(lowest,y)


def eq(y,s,size=14.2):
    global lowest
    if rwidth(s,size) > BODY:
        raise ValueError(("wide formula",s))
    richline(W/2,y,s,size,teal,"center")
    lowest = max(lowest,y+3)


def caption(y,s):
    if rwidth(s,9.5,"Hei")>BODY:
        raise ValueError(("caption",s))
    richline(W/2,y,s,9.5,muted,"center","Hei")


def link(y,name,url):
    run(M,y,name,"Sans",9.7,teal)
    c.linkURL(url,(M,H-y-2,M+fw(name,"Sans",9.7),H-y+10),relative=0,thickness=0)


page("主定理","树乘积图的彩虹四项")
body(148,["从中心伸出四条各长 L 条边的路径，得到树 T_{L}。取两份相同的树，连接两层中",
          "彼此对应的顶点，就得到 X_{L} = T_{L} □ P_{2}，共有 8L + 2 个顶点。"])
# Two oblique copies of the four-arm tree, with every vertical edge shown.
origin = (W/2-28,293)
directions = ((46,-11),(-46,11),(21,17),(-21,-17))
def pt(a,i,b):
    return origin[0]+directions[a][0]*i+56*b,origin[1]+directions[a][1]*i-48*b
for i in range(4):
    for j in (range(0,4) if i==0 else range(1,4)):
        line(*pt(i,j,0),*pt(i,j,1),rule,.9,(2.1,2.2))
for b in (1,0):
    col = teal if b==0 else muted
    for i in range(4):
        line(*pt(i,0,b),*pt(i,3,b),col,1.4)
        for j in range(1,4):
            circle(*pt(i,j,b),2.7, col)
    circle(*pt(0,0,b),4.4,orange)
caption(371,"图 1   L = 3 时的两层树。实线为树边，虚线连接同一树坐标的两份顶点。")
section(409,"强迫出现四种不同颜色，需要多少色？")
body(437,["四个点能按某种次序排列，使相邻两点的最短路距离都相等，并且颜色互不相同，",
          "就称为彩虹四项。序列可以拐弯、折返或换层。令 a_{L} 为使每种恰用这么多颜色的",
          "染色都含彩虹四项的最小正整数。以下结论对每个 L ≥ 1 成立。"])
line(M,507,R,507,teal,1.1)
eq(543,"L exp(−(4 + log 2) √(log L))  ≤  a_{L}  ≤  10 r_{3}(L) + 3",16.2)
line(M,563,R,563,teal,1.1)
body(591,["其中 r_{3}(L) 是 L 个连续整数中不含非平凡三项等差数列的集合的最大基数。本文",
          "中 log 表示自然对数。由这两个不等式和 Roth 定理可得"])
eq(654,"a_{L} → ∞,             log a_{L} / log L → 1,             a_{L} / L → 0.",15.5)
body(694,["所以 a_{L} 最终超过每个固定的 L^{α}（α < 1），同时它在 L 中所占的比例趋于零。",
          "最小情形的精确答案为 a_{1} = 5。上述结论均已用 Lean 4.36.0 与 Mathlib 核验。",
          "对充分大的 L，下界的指数常数还可降到 2.751。第 11、12 页给出证明思路。"],color=muted)

page("距离与染色","只在一条臂上放置独有色")
body(149,["取非负整数集 S，要求以下两种方程在 S 中都只有 x = y = z 这一类解。"])
eq(186,"x + y = 2z,                         x + 2y = 3z.")
body(222,["选第 0 层的一条臂，深度为 i 的点记为 p_{i}。把每个 x ∈ S 对应的 p_{1+3x} 各染一种",
          "独有颜色，其余顶点共用一色。只需保证所选深度均不超过 L。"])
section(286,"共用色会出现在什么位置？")
body(313,["彩虹四项中至多有一个点用共用色。若有三个连续的被选点，则两段距离相等，",
          "即 |x − y| = |y − z|。因三点互异，得到 x + z = 2y，与避让条件冲突。"])
body(368,["若共用色在中间，倒序后可以写成 p_{1+3x}, p_{1+3y}, w, p_{1+3z}。设公差为 d。别的",
          "臂上的点不可能到同臂的两个不同深度等距。因此 w 的树坐标在这条臂上，且",
          "位于后两个独有色点的正中间。乘积距离是树距离与层差 t 之和，所以"])
eq(448,"3 |y − z| + 2t = 2d = 6 |x − y|,                  t ∈ {0,1}.")
body(486,["模 3 立刻得到 t = 0。于是 |y − z| = 2|x − y|。若 x 和 z 分居 y 两侧，就有",
          "2x + z = 3y。若在同侧，则 y + z = 2x。两种情形都不可能。"])
body(539,["这给出恰用 |S| + 1 色的反例。合并颜色不会制造彩虹，所以 a_{L} ≥ |S| + 2。"])
section(578,"不作模 3 缩放会怎样？")
xs = [M+90+78*i for i in range(5)]
for i,x in enumerate(xs):
    line(x,611,x,647,rule,.9)
    if i:
        line(xs[i-1],611,x,611,rule,1.2)
        line(xs[i-1],647,x,647,rule,1.2)
    for b,y in [(0,647),(1,611)]:
        col = {0:orange,1:teal,4:HexColor("#424C90")}.get(i,muted) if not b else muted
        circle(x,y,4.5 if not b and i in (0,1,4) else 2.7,col)
    run(x,668,str(i+1),"Sans",9,muted,"center")
circle(xs[2],611,5.8,HexColor("#FFFFFF"),muted,1.4)
run(M+21,614,"第 1 层","Hei",9,muted)
run(M+21,650,"第 0 层","Hei",9,muted)
run(xs[2]+9,606,"w","Roman",11,ink)
body(704,["直接取深度 1、2、5 时，虽然三个数满足避让条件，图中仍有彩虹四项。",
          "依次取（深度，层号）为 (2,0)、(5,0)、(3,1)、(1,0) 的点，三段距离都等于 3。"],
     size=10.7,color=muted)

page("整数构造","从四进制走到近线性下界")
section(151,"先看一个显式集合")
body(179,["取 m = ⌊log_{4} L⌋。让 S 包含所有至多 m 位、每位只能为 0 或 1 的四进制非负整数。",
          "共有 2^{m} 个数，最大深度恰为 4^{m}。两种方程的各位相加都不进位。0 或 1 若等于",
          "两个二进制数字的严格加权平均，这两个数字只能相同。逐位应用，便得"])
eq(255,"a_{L} ≥ 2^{m} + 2 > √L / 2 + 2.")
body(289,["例如 L = 64 时，选深度 1、4、13、16、49、52、61、64。这给出无彩虹的九染色。",
          "从边表独立计算最短路，检查了全部 681,744 个可能彩虹的有序四元组。"],size=10.7,color=muted)
section(349,"让数字取更多值，再固定平方和")
body(378,["用 m 个 0 至 d − 1 的数字，进制 B 满足 3(d − 1) < B 且 B^{m} ≤ L。按数字向量",
          "的平方和分组，最多有 m(d − 1)^{2} + 1 ≤ md^{2} 组，最大组至少含 d^{m−2} / m 个向量。",
          "把这组向量读成整数。每位的三倍都小于 B，所以两个方程都能逐位读出。"])
body(452,["若向量 X、Y、Z 满足 X + wY = (w + 1)Z，其中 w 为 1 或 2，则"])
eq(486,"‖X‖^{2} + w‖Y‖^{2} − (w + 1)‖Z‖^{2} = w ‖X − Y‖^{2} / (w + 1).",13.5)
body(518,["左边为零，故三个向量相同。最大深度至多为 B^{m}，于是 a_{L} ≥ 2 + d^{m−2} / m。"])
section(560,"选择参数")
body(589,["当 L ≥ 4096，令 s = √(log L)，m = ⌈s⌉，z = L^{1/m}，r = ⌊z/2⌋，B = 2r − 1，",
          "d = ⌈r/2⌉。这些参数满足上面的进制和深度条件。由 r > z/e，得到",
          "log d ≥ (log L)/m − 1 − log 2。再用 m ≥ s、m − 2 ≤ s 和 log m ≤ s，得到"])
eq(673,"log(d^{m−2} / m)  ≥  log L − (4 + log 2) √(log L).",14.5)
body(712,["若 1 ≤ L < 4096，则 √(log L) < 4，所求下界不超过 1。取整估计与全部小参数",
          "已在 Lean 中验证。第 6 页介绍薄球壳方法，第 11、12 页给出更强的已证下界。"],size=10.7,color=muted)

page("上界","为什么只需三项等差数列？")
section(151,"每种颜色只记第一次出现的位置")
body(180,["在一条等距路径上，从 0 至 L − 1 编号。设 F 由每种颜色首次出现的位置组成。",
          "若 x < y < z 在 F 中构成三项等差数列，公差 d = y − x 必大于 x。否则补上",
          "位置 x − d，它比三者都早，颜色必与三者都不同，立刻得到彩虹四项。"])
body(255,["给位置 j 标一个 0、1 或 2。标号按下式计算。"])
eq(291,"b(j) = ⌊log_{2} ((j + 1)^{2})⌋  mod 3.")
body(328,["因为 d > x，所以 2d ≥ y + 1，进而 3/2 ≤ (z + 1)/(y + 1) < 2。比值的平方",
          "在 [2,4) 内。两个平方的二进制对数下取整相差 1 或 2，因此 y 和 z 的标号不同。",
          "每个标号类都避开三项等差数列。这条路径至多用了 3r_{3}(L) 种颜色。"])
section(414,"其余的臂可以借已计过的颜色补前项")
body(443,["设 B 是已经计过的颜色。只看首次出现位置里颜色不属于 B 的点。若 d ≤ x，",
          "仍可在原路径上补前项。若 d > x，只要图中有一个离 x 恰好 d 步且颜色属于 B",
          "的点，用它补前项即可。因此有这种条件的臂至多贡献 r_{3}(L) 种新颜色。"])
line(M,508,R,508)
run(M,532,"第 0 层","Bold",10.5,teal)
body(532,["先计中心和第一条臂。其余三臂在 d > x 时，可取第一条臂上深度",
          "d − x − 1 的点，深度 0 即中心。该层至多用 1 + 6r_{3}(L) 色。"],size=10.9,x=M+63,width=BODY-63)
line(M,570,R,570)
run(M,595,"第 1 层","Bold",10.5,teal)
body(595,["先计本层中心。若 d = x + 1，取第 0 层同臂深度 1 的点。若 d 更大，",
          "取第 0 层另一臂深度 d − x − 2 的点。该层至多增加 1 + 4r_{3}(L) 色。"],size=10.9,x=M+63,width=BODY-63)
line(M,634,R,634)
eq(673,"a_{L}  ≤  (1 + 6r_{3}(L)) + (1 + 4r_{3}(L)) + 1  =  10r_{3}(L) + 3.",14)
body(711,["编号 x 对应深度 x + 1。最后多出的 1 来自最小强迫颜色数的定义。Roth 定理给出",
          "r_{3}(L) / L → 0。结合下界取对数，即得第 1 页的三个极限。"],size=10.7,color=muted)

page("精确值与推广","最短的树臂恰好需要五色")
body(150,["普通星图有 s ≥ 2 个叶子。它和 P_{2} 的乘积可分成两部 U 与 V，各含一个中心及",
          "另一层的 s 个叶点。同一部内，任意两个不同点的距离都等于 2。"])
xs = [M+100+79*i for i in range(5)]
for j in range(5):
    line(xs[0],222,xs[j],283,rule,1.05)
    if j:
        line(xs[j],222,xs[0],283,rule,1.05)
        line(xs[j],222,xs[j],283,rule,1.05)
for b in range(2):
    y = 222+b*61
    run(M+26,y+4,"UV"[b],"SansB",12,teal if b==0 else orange)
    for i,x in enumerate(xs):
        col = teal if b==0 else orange
        circle(x,y,4.8 if i else 6.1,col)
        s = ("a" if b==0 else "b")+"_{"+str(i)+"}" if i else ("u" if b==0 else "v")
        richline(x,y+(-12 if b==0 else 23),s,11.2,ink,"center")
caption(330,"图 2   四叶情形的二分图。只画距离为 1 的边，对应叶点上下对齐。")
section(372,"四色还不够")
body(400,["给 U 恰好三种颜色，V 全部用第四种颜色。公差为偶数，四点都在一部。公差为",
          "奇数，两部交替，V 的颜色重复。这个下界也适用于所有 L ≥ 1 的双层树。"])
section(461,"五色一定出现彩虹")
body(490,["若某一部有四种颜色，直接取四点即可。因此假设两部各至多三色。全图共五色，",
          "每部就至少有两种颜色只在本部出现。"])
body(546,["若中心颜色不同，从每部各选一个使用本部独有色、又与本部中心异色的叶点。",
          "按 a_{i}、v、u、b_{j} 排列，三段距离都是 1，且颜色互异。"])
body(602,["若两个中心同色，从每部各选两个叶点，使用两种不同的本部独有色。有共同",
          "下标 i 时，另取已选的 a_{j}，得到 a_{j}、v、a_{i}、b_{i}，公差为 1。否则两组下标不交，",
          "把四个叶点交替排列，公差为 3。两种情况都产生彩虹。"])
line(M,666,R,666)
body(699,["更一般地，若图中有一条仅在起点与外部相接的长路径，第二因子为固定连通图，",
          "以 D ≥ 1 控制所选层到其他层的距离，改用位置 1 + (2D + 1)x，即可得到",
          "L exp(−(4 + log(D + 1)) √(log L)) 的下界。"],size=10.7,color=muted)

page("补充证明与来源","薄球壳为什么能改进常数")
body(149,["以下加强独立于 Lean 主证明。设 N = ⌈L / 3⌉，m = ⌈√(2 log N / log 3)⌉，取",
          "δ = m N^{−2/m} / 64^{2}。在 m 维环面内取边长 1/3 的半开立方体 Q，中心为 c。"])
body(204,["对 Q 内的均匀点，平方半径的方差至多 m / 1296。由切比雪夫不等式，至少一半",
          "体积落在宽 2√m 的平方半径区间。等分为宽度至多 δ 的小段。当 N 充分大时，",
          "其中有一个薄球壳 E 的体积 μ 至少为 3^{−m} δ / (6√m)。"])
body(278,["独立均匀选取环面点 α、β，保留满足 u_{j} = β + jα ∈ E 的 0 ≤ j < N。任意两个",
          "不同下标对应的点独立均匀，因为对应的整数矩阵行列式非零，给出环面的满射。",
          "若 i + wj = (w + 1)k，w 为 1 或 2，且三点都保留，则立方体的边长保证每坐标",
          "没有绕回。平方和恒等式给出 ‖u_{i} − u_{j}‖ ≤ 3√δ。"])
body(373,["用高斯积分估计球体积，每个非平凡关系被保留的概率至多 μ(13√(δ/m))^{m}。",
          "总共至多 2N^{2} 个关系，期望坏关系数至多 2Nμ(13/64)^{m}，小于期望保留数的一半。",
          "从每个坏关系删一点，存在大小至少为 Nμ/2 的合格集合。代入参数得到"])
eq(453,"a_{L}  ≥  c L (log L)^{1/4} exp(−2√(2 log 3 · log L))",15.1)
body(484,["其中 c > 0 为绝对常数，L 充分大。详细计算和量词见同目录的《证明》。"],size=10.6,color=muted)
section(530,"文献核对")
body(556,["原猜想的四染色反例已有公开记录。另需留意 Butler 等命题 2.12 的进制。取五进制",
          "数字 0、1、2，平方和同为 5 的三个数 11、27、35 来自四项 11、19、27、35。",
          "第 3 页改用防止三倍进位的条件，修复了这一步。该例不否定原有增长率。"],size=10.7,lead=19.3)
line(M,616,R,616)
link(642,"[1] Berikkyzy et al. (2026), Conjecture 5.1, p. 289.","https://www.ejgta.org/index.php/ejgta/article/download/2018/pdf_362#page=17")
link(665,"[2] ProbXiv (2026-08-17), comment 1, the four-colour example.","https://probxiv.com/problems/anti-van-der-waerden-numbers-of-graph-products-with-trees")
link(688,"[3] Butler et al. (2016), Rainbow arithmetic progressions, pp. 601-604.","https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2016/0007/0004/JOC-2016-0007-0004-a003.pdf#page=8")
link(711,"[4] Green and Wolf (2008), A note on Elkin's improvement of Behrend's construction.","https://arxiv.org/abs/0810.0732")
link(734,"[5] Mathlib, Roth's theorem for the natural numbers, pinned revision fc4f59e5.","https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Additive/Corner/Roth.lean")

page("反向提取","图的增长阶由一个整数极值量决定")
body(148,["从 n 个连续整数中选数，使任意整数四项等差数列至多有两项被选中。把最大",
          "选取数记作 B_{4}(n)。这正是第 2 页的两个方程只有平凡解时的最大集合大小。"])
line(M,193,R,193,teal,1)
eq(229,"B_{4}(L) + 6  ≤  3a_{L},                       a_{L}  ≤  1536 B_{4}(L) + 3.",15.8)
line(M,249,R,249,teal,1)
body(281,["下界来自模 3 分组。取最大的一组，除以 3 后向下取整，再应用第 2 页的构造。",
          "上界的关键是从任意无彩虹染色中选出一个足够大的整数避让集。"])
section(353,"按颜色出现的次数分组")
body(381,["在 n 个连续整数上染色，设没有彩虹四项。固定 t = 4^{i}，只看出现 t 至 4t − 1 次的",
          "颜色。记它们有 c_{i} 种，合计至少占 tc_{i} 个位置。取素数 3n < p ≤ 6n，令"])
eq(439,"m = 1 + ⌊(p − 1) / (24t)⌋,                mt ≤ n,                24tm ≥ p.",13.6)
body(478,["从模 p 的所有仿射置换 g(x) = ux + v 中等概率选一个。若 g(x) 落在中间一段 I，",
          "并且原区间里没有任何其他同色点映入整个 J，就选中 x。两个区间分别为"])
eq(521,"I = [m − 1, 2(m − 1)],                    J = [0, 3(m − 1)].",12.7)
xa,xb=M+13,R-13
xx = lambda j: xa + (xb-xa)*j/18
line(xa,549,xb,549,rule,2)
line(xx(6),549,xx(12),549,teal,2.5)
for j in range(19):
    circle(xx(j),549,2.8 if 6<=j<=12 else 2.1,teal if 6<=j<=12 else muted)
for j in [0,6,12,18]:
    run(xx(j),569,str(j),"Sans",9.3,muted,"center")
for j in [7,9,11]:
    circle(xx(j),549,4.6,orange)
caption(596,"图 3   取 m = 7。橙点示意假设的三个标签，两侧各留 6 格供补项。")
section(635,"每种颜色平均能贡献多少个点？")
body(664,["固定 g(x) = j ∈ I 后，任一同色点的像恰好等可能地取遍其余 p − 1 个位置。它",
          "至多排除 3(m − 1) 个乘子。所有同色点共排除不超过 12t(m − 1) ≤ (p − 1)/2 个。",
          "所以 x 的入选概率至少是 m/(2p)，期望入选数至少是 tc_{i}m/(2p) ≥ c_{i}/48。"],size=11.2)

page("缺项与复制","把不同尺度的估计加起来")
section(155,"缺项为什么一定能补回去？")
body(184,["按原坐标把入选点分成左右两半。在一半中，将入选点的像减去 m − 1，得到",
          "0 至 m − 1 的标签。假设三个标签来自某条四项数列。相应的三点在原区间内",
          "颜色互不相同，因为 g 是置换，而且每种入选颜色在 J 中只出现一次。"])
body(261,["第 2 页的两类方程经过仿射变换仍模 p 成立。原坐标下两边都小于 p，故它们",
          "在整数上也相等。若缺的是内部项，补在已有两端之间即可。若缺的是端点，",
          "就向原区间中心的一侧补一项，因为三个点都在同一半，所以有足够空间。"])
body(337,["补出的点在像中仍落在 J 内。因而它与三个入选点的颜色都不同，矛盾。于是",
          "每半至多有 B_{4}(m) 个入选点。与上一页的期望下界比较，得到"])
eq(398,"c_{i} ≤ 96 B_{4}(m).",16)
section(449,"用四进制复制避让集")
body(478,["记第 3 页长度为 i 的四进制集合为 Y，每位只能取 0 或 1。它有 2^{i} 个数，并且",
          "3 max Y = 4^{i} − 1。若 S 是区间内大小为 B_{4}(m) 的避让集，就取"])
eq(539,"T = S + 3mY    ⊆    {0, …, m · 4^{i} − 1}.",15.2)
body(575,["两类方程的低位部分都小于 3m，高位必单独满足方程。因此三个高位相等，",
          "再由 S 的性质知三个低位也相等。各份互不相交，所以 2^{i} B_{4}(m) ≤ B_{4}(n)。"])
eq(640,"2^{i} c_{i} ≤ 96 B_{4}(n),                   Σ c_{i} ≤ 192 B_{4}(n).",14.7)
line(M,664,R,664)
body(694,["八条分层路径各用至多 192 B_{4}(L) 色，加两个中心和强迫阈值的 1，得第 7 页上界。",
          "该比较已由 Lean 核验。一般 k ≥ 4 时的同一常数与转移证明见《等价定理》。"],size=10.7,color=muted)

page("有限核验","在两层、四条臂上同时选点")
body(149,["下面 34 个点各用一种独有颜色，其余点共用一色。图中横坐标是深度，每行",
          "代表一层的一条臂。圆点颜色只区分层，任意两个圆点在实际染色中都不同色。"])
from check_witness import WITNESS
left,right=M+61,R-9
coord=lambda j: left+(j-1)*(right-left)/63
for j in [1,16,32,48,64]:
    line(coord(j),211,coord(j),417,rule,0.48,(2,2))
    run(coord(j),202,str(j),"Sans",8.7,muted,"center")
for layer,groups in enumerate(WITNESS):
    for arm,values in enumerate(groups):
        yy=226+arm*24+layer*108
        col=teal if layer==0 else orange
        run(M,yy+3,f"{layer} 层  {chr(65+arm)} 臂","Hei",9.2,col)
        line(left,yy,right,yy,rule,.65)
        for depth in values:
            circle(coord(depth),yy,2.65,col)
caption(447,"图 4   共 34 个独有色点。详细深度表及全部顶点编号见《有限结果》。")
body(478,["L = 64 时，从边表计算最短路后，逐一核对了 6,522,632 个有序等差四元组，",
          "每个都至多含两个独有色点。距离公式还表明，延长枝条也不会引入彩虹四项。"])
eq(539,"a_{L}  ≥  36                    (L ≥ 64).",16)
section(588,"小长度的精确值")
data = [line_.split() for line_ in (ROOT/"verification/small.txt").read_text(encoding="utf-8").splitlines()
        if line_.split() and line_.split()[0].isdecimal()]
lengths = [int(row[0]) for row in data]
answers = [int(row[3]) for row in data]
if lengths != list(range(1,13)) or answers != [5,5,6,6,7,8,8,9,10,10,11,12]:
    raise ValueError("Incomplete enumeration record")
def numeric_row(y,title,values,bold=False):
    richline(M+10,y,title,11.6,teal if bold else muted)
    for i,val in enumerate(values):
        run(M+66+i*(BODY-84)/(len(answers)-1),y,str(val),"SansB" if bold else "Sans",10.3,ink,"center")
line(M,609,R,609,teal,1)
numeric_row(630,"L",lengths)
line(M,641,R,641)
numeric_row(662,"a_{L}",answers,True)
line(M,675,R,675,teal,1)
body(706,["小表按每种颜色首次出现的位置枚举，再用四点约束剪枝，并交换顶点顺序复核。",
          "表中 a_{1} 和上方对所有 L ≥ 64 的结论另有 Lean 证明。未求得 a_{64} 的精确值。"],size=10.6,color=muted)

page("任意项数与细分图","有外部捷径时，只用路径的中段")
body(148,["对 k ≥ 4，记 B_{k}(n) 为从 n 个连续整数中选数的最大个数，要求任意整数 k 项等差",
          "数列至多有 k − 2 项被选中。记 W_{k}(n) 为区间上没有彩虹 k 项时的最多颜色数。"])
eq(213,"B_{k}(n)  ≤  W_{k}(n)  ≤  192 B_{k}(n).",16)
body(246,["缺掉一项后，连续留下的三个数之间只有三种步数搭配，分别为 (1,1)、(1,2)、",
          "(2,1)。所以第 7、8 页的提取和复制证明对每个 k ≥ 4 都适用。"])
section(310,"最长的一条替代路径已经足够")
body(338,["把固定连通图 F 的每条边换成一条路径，得到 H。各条路径的内部没有额外出口，",
          "长度可各不相同。取最长的一条，长 L 条边。令 M = ⌈L / 3⌉，只用下标 M 至 2M − 1。"])
xx=lambda j:M+21+(BODY-42)*j/16
line(xx(0),444,xx(16),444,rule,1.4)
line(xx(6),444,xx(11),444,teal,2.5)
for a,b in [((xx(0),444),(xx(3),395)),((xx(3),395),(xx(13),395)),((xx(13),395),(xx(16),444))]:
    line(*a,*b,orange,1.05)
for xxj in [3,13]:
    circle(xx(xxj),395,3,orange)
for j in range(17):
    circle(xx(j),444,3.6 if 6<=j<=11 else 2.25,teal if 6<=j<=11 else muted)
for j in [0,6,11,16]:
    run(xx(j),462,str(j),"Sans",9.2,muted,"center")
run(W/2,418,"外部捷径","Hei",9.3,orange,"center")
caption(487,"图 5   L = 16，M = 6。蓝绿色六点离任一端至少 5 步，走 5 步以内无法进入橙色捷径。")
body(525,["彩虹数列中至少有两个相邻的独有色点，故公差 d ≤ M − 1。从任一个独有色点",
          "走 d 步都无法离开这条替代路径，第 2 页的中点论证仍适用。上界则把各条路径",
          "的内点分成两段，每一段上沿路径走都不会比外部绕行更远。"])
body(605,["固定非空有限连通图 G，取其中一点到最远点的距离 D，令 q = 2D + 1。于是"])
line(M,625,R,625,teal,1)
eq(653,"2 + B_{k}(L) / (3q)   ≤   aw(H □ G, k)",14.6)
eq(682,"≤   |V(G)| ( |V(F)| + 384 |E(F)| B_{k}(L) ) + 1.",14.6)
line(M,700,R,700,teal,1)
body(727,["因此固定 F、G 时，阈值与 B_{k}(L) 同阶。本页两条比较均由 Lean 核验，详见《等价定理》。"],size=10.3,color=muted)

page("三数平均","怎样允许进位，仍能控制平方和？")
body(148,["在 0 至 N − 1 中选数，要求 x + y + z = 3w 即使允许重复也只有四数相同的解。",
          "记能选出的最多个数为 A(N)。令 z = w 或 z = y，就得到第 2 页的两个条件。"])
eq(210,"A(L)  ≤  B_{4}(L)  ≤  3a_{L} − 6.",15.4)
section(251,"把每个数送到周长为 3 的圆上")
body(280,["一块有 d 个圆坐标，从状态 s = 1 开始。读出首坐标的代表 u，要求 0 < u < H(s)，",
          "且 |u − 1| ≥ η = 1/500000。记录 u，状态改为 φ(u)。若 u > 1，还把每个余下坐标",
          "X 换成 1 − 3X（模 3）。依次读完，末位另需 1/4 < u < 2/3。"])
def axes(x,y,width,height):
    line(x,y,x+width+9,y,muted,.75)
    line(x,y,x,y-height-6,muted,.75)
    run(x-4,y+13,"0","Roman",9.2,muted,"center")
x0,y0,w0,h0 = M+30,457,164,86
axes(x0,y0,w0,h0)
xx=lambda z:x0+w0*z
yy=lambda z:y0-h0*z*3/4
p=19/36
line(x0,yy(.7),xx(p),yy(4/3),teal,1.8)
line(xx(p),yy(4/3),xx(1),yy(4/3),teal,1.8)
line(x0,yy(4/3),xx(p),yy(4/3),rule,.65,(2,2))
line(xx(p),yy(4/3),xx(p),y0,rule,.65,(2,2))
for z in [0,p,1]:
    circle(xx(z),yy(min(4/3,.7+1.2*z)),2.45,teal)
for t,z in [("7/10",.7),("4/3",4/3)]:
    run(x0-6,yy(z)+3,t,"Roman",9.4,muted,"right")
for t,z in [("19/36",p),("1",1)]:
    run(xx(z),y0+13,t,"Roman",9.4,muted,"center")
run(xx(1)+14,y0+3,"s","Roman",10.6,muted)
richline(x0+w0/2,352,"H(s) = min(4/3, 7/10 + 6s/5)",11.5,ink,"center")
x0 = R-193
axes(x0,y0,w0,h0)
xx=lambda z:x0+w0*z*3/4
yy=lambda z:y0-h0*z
line(x0,y0,xx(1),yy(1),teal,1.8)
line(xx(1),yy(1),xx(4/3),y0,orange,1.8)
line(xx(1),yy(1),xx(1),y0,rule,.65,(2,2))
line(x0,yy(1),xx(1),yy(1),rule,.65,(2,2))
circle(xx(1),yy(1),2.8,HexColor("#FFFFFF"),ink,1.05)
for t,z in [("1",1),("4/3",4/3)]:
    run(xx(z),y0+13,t,"Roman",9.4,muted,"center")
run(x0-7,yy(1)+3,"1","Roman",9.4,muted,"right")
run(xx(4/3)+14,y0+3,"u","Roman",10.6,muted)
richline(x0+w0/2,352,"φ(u) = min(u, 4 − 3u)",11.5,ink,"center")
caption(499,"图 6   左图给出读数上限，右图给出下一状态。实际取点时，在 1 两侧各留出宽 η 的空隙。")
section(542,"负进位会一直传到末位")
body(572,["先看四个起始状态之和为 1 的合格输入。若四份输入在每一坐标的和都模 3 等于 1，",
          "则首位之和为正且小于 4 × 7/10 + 6/5 = 4，只能为 1。四个读数都小于 1，剩余坐标",
          "不变，新状态之和仍为 1。重复到末位，四个数都大于 1/4，矛盾。"])
body(654,["现在设 X + Y + Z ≡ 3W，首位读数为 u、v、w、r。若 u + v + w = 3r − 3，则 r > 1，",
          "前三数的和小于 1。此时下一状态之和为 u + v + w + 4 − 3r = 1，余下坐标的和也",
          "都模 3 等于 1，与上段矛盾。末位 r < 1，也不可能。这就只剩两种情况。"])
eq(742,"u + v + w = 3r      或      u + v + w = 3r + 3.",13.9)

page("计数与分离","从有限网格得到更强下界")
section(151,"用同一份平移同时筛选所有整数")
body(181,["对每个坐标独立加上网格 {3j/q : 0 ≤ j < q} 中的均匀平移。取素数 q ≥ 30000000。",
          "高分支把编号乘以 −3，在模 q 下仍是置换。对固定整数，给定前几步后，下一坐标",
          "仍均匀分布在平移过的网格上。用一条单调的四段函数 f 对每个状态加权，可证"])
eq(264,"∫_{0}^{H(s)} f(φ(u)) du  ≥  (2913/2500) f(s) + 3/200000.",14.3)
body(297,["扣去空隙和网格误差后还有正余量。倒推 d 步，固定足够大的块长 d，对每个输入，",
          "一块合格的概率至少为 4c^{d}，其中 c = 971/2500。函数与有理数证书见《三数平均》。"])
section(365,"同组的三个数不能平均出第四个数")
body(395,["取 m 块，R^{dm} ≥ N。给 n 安排坐标 3n/(3^{d} R^{l+1})，其中 0 ≤ l < dm。平移对所有 n",
          "相同，保留平均关系。由期望的可加性，至少能使 N4^{m} c^{dm} 个整数的所有块都合格。"])
body(454,["记一块的输出向量为 a，令 ρ = η^{2}/100，E(a) = Σ ρ^{i} a_{i}^{2}，D(a,b) = Σ ρ^{i} (a_{i} − b_{i})^{2}。",
          "由上一页的进位限制与平方和恒等式，平均关系的四份输出 a、b、c′、e 满足"])
eq(514,"D(a,b)  ≤  4 ( E(a) + E(b) + E(c′) − 3E(e) ).",13.5)
body(548,["不同整数之差能被 R^{l} 整除而不能被 R^{l+1} 整除时，第 l 个坐标把两者分开。即使",
          "经过高分支的变换，所在块仍有 D ≥ 1/(P^{d} R^{2})，其中 P = 9/ρ。按总能量的宽度",
          "1/(12P^{d} R^{2}) 分组，同组若有非平凡平均关系，便与上式矛盾。"])
line(M,618,R,618,teal,1)
body(646,["取 dm 接近 √(2 log N / log(1/c))，再取相应进制。由最大组的大小得到，对充分大的 L，"],size=10.9)
eq(685,"a_{L}  ≥  L exp(−2√(2 log(2500/971) · log L))  ≥  L exp(−2.751√(log L)).",13.6)
line(M,705,R,705,teal,1)
body(732,["完整证明还保留了一个与 1 + √(log L) 成正比的因子。以上推导已由 Lean 核验。",
          "一般 k 的另一条下界见《任意项数》，它随 k 增大而改进对数上的幂次。"],size=10.4,color=muted)

if pg != 12 or lowest > 764:
    raise ValueError(("last page",pg,lowest))
c.showPage()
c.save()
print(OUT)
