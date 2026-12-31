"""Build vector diagrams for Paper 2 and matching embedded PNGs."""
from math import atan2, cos, sin, pi
from pathlib import Path
import fitz
from matplotlib import get_data_path
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor

OUT=Path(__file__).resolve().parent/'figures'
OUT.mkdir(exist_ok=True)
for font, style in [('S',''),('B','-Bold')]:
    pdfmetrics.registerFont(TTFont(font,str(Path(get_data_path())/'fonts/ttf'/('DejaVuSans'+style+'.ttf'))))

INK='#132f43'
PINE='#026d60'
BLUE='#204e95'
OCHRE='#935319'
MUTED='#526978'
LINE='#bacbd0'
LIGHT='#e3f3ef'
ICE='#e9f0fc'
WHITE='#ffffff'


class Drawing:
    def __init__(self,name,height):
        self.h=height
        self.path=OUT/(name+'.pdf')
        self.c=canvas.Canvas(str(self.path),pagesize=(568,height),invariant=1)
        self.c.setTitle('Matching spectra | '+name)
        self.c.setLineCap(1)

    def text(self,x,y,text,size=15,fill=INK,bold=False,align='center'):
        c=self.c
        c.setFont('B' if bold else 'S',size)
        c.setFillColor(HexColor(fill))
        fn={'center':c.drawCentredString,'left':c.drawString,'right':c.drawRightString}[align]
        fn(x,self.h-y-size*.34,text)

    def rect(self,x,y,w,h,stroke,fill,r=6,lw=1.5):
        self.c.setFillColor(HexColor(fill))
        self.c.setStrokeColor(HexColor(stroke))
        self.c.setLineWidth(lw)
        self.c.roundRect(x-w/2,self.h-y-h/2,w,h,r,fill=1,stroke=1)

    def dot(self,x,y,r=6,fill=WHITE,stroke=PINE):
        self.c.setFillColor(HexColor(fill))
        self.c.setStrokeColor(HexColor(stroke))
        self.c.setLineWidth(1.9)
        self.c.circle(x,self.h-y,r,fill=1,stroke=1)

    def edge(self,x,y,u,v,color=INK,width=2,dashed=False,arrow=None):
        c=self.c
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        if dashed:
            c.setDash(4,4)
        c.line(x,self.h-y,u,self.h-v)
        c.setDash()
        if arrow:
            t=atan2(v-y,u-x)
            points=[(u-11*cos(t+a),v-11*sin(t+a)) for a in (-.46,.46)]
            p=c.beginPath()
            p.moveTo(u,self.h-v)
            for a,b in points:
                p.lineTo(a,self.h-b)
            p.close()
            c.setFillColor(HexColor(WHITE if arrow=='open' else color))
            c.drawPath(p,fill=1,stroke=1)

    def save(self):
        self.c.showPage()
        self.c.save()
        with fitz.open(self.path) as pdf:
            pdf[0].get_pixmap(matrix=fitz.Matrix(3,3),alpha=False).save(self.path.with_suffix('.png'))


def spectra():
    a=Drawing('spectra',166)
    x=lambda k:154+30*(k-1)
    a.text(8,17,'Copies',14,MUTED,True,'left')
    for k in range(1,15):
        a.text(x(k),17,str(k),14,MUTED,True)
        if k in (5,8,11):
            a.rect(x(k),96,23,120,'#fff1d6','#fff1d6',7)
    for j,(title,col) in enumerate([('Clopen edges',PINE),('Borel edges',BLUE),('Clopen words',INK)]):
        y=53+43*j
        a.text(8,y,title,14,col,True,'left')
        for k in range(1,15):
            works=(any((k-7*b)%3==0 for b in range(k//7+1)) if j==0 else
                   (k==3 or k>=5) if j==1 else True)
            if works:
                a.dot(x(k),y,7,col,col)
            else:
                a.edge(x(k)-4,y,x(k)+4,y,MUTED,2)
    a.save()


def levels():
    a=Drawing('levels',148)
    for i in range(4):
        x=41+120*i
        a.edge(x+24,72,x+96,72,MUTED,1.7)
        a.text(x+39,55,'d' if i==0 else '1',16,INK,True)
        a.text(x+82,55,'h',16,INK,True)
    for i,name in enumerate(('T₀','A₀','T₁','A₁','T₂')):
        x=41+120*i
        color=BLUE if i%2 else PINE
        a.text(x,15,'Source' if i%2 else 'Target',13,color,True)
        a.rect(x,72,54,38,color,ICE if i%2 else LIGHT)
        a.text(x,72,name,19,color,True)
        a.text(x,120,['start','full','full','full','terminal'][i],13,MUTED)
    a.edge(549,72,565,72,OCHRE,2,True)
    a.save()


def rational_mixing():
    # Keep the legacy basename 'pruning' for the figure links in tracked editions.
    a = Drawing('pruning', 190)
    a.c.setTitle('Matching spectra | Preserving positivity by rational mixing')
    left, target, right = 88, 276, 512
    base = 158
    a.edge(36, base, 552, base, MUTED, 1.6, arrow='solid')
    a.edge(36, base, 36, 10, MUTED, 1.6, arrow='solid')
    a.text(52, 15, 'Charge of A', 14, MUTED, True, 'left')
    a.text(404, 177, 'Charge of U', 14, MUTED, True)
    a.text(19, base, '0', 14, MUTED)
    a.edge(target, 12, target, base, OCHRE, 1.6, True)
    a.text(target, 177, 't ∈ ℚ', 16, OCHRE, True)
    # Plot the least favorable case. Both endpoint charges vanish on A.
    for x, y, end, i, col, side in [(168, 42, right, '₁', PINE, 1),
                                   (429, 91, left, '₂', BLUE, -1)]:
        weight = (target - x) / (end - x)
        height = y + weight * (base - y)
        a.edge(target, height, end, base, col, 1.8, True)
        a.edge(x, y, target, height, col, 2.4)
        a.edge(x, y, (2*x + target) / 3, (2*y + height) / 3, col, 2.4, arrow='solid')
        a.dot(x, y, 5.5, col, col)
        a.text(x - 21 * side, y, 'μ' + i, 17, col, True)
        a.dot(target, height, 6, WHITE, col)
        a.text(target + 22, height - 13 * side, 'ν' + i, 17, col, True)
    for x, name in [(left, 'a'), (right, 'b')]:
        a.dot(x, base, 4, INK, INK)
        a.text(x, 177, name, 16, INK, True)
    a.save()


def assembly():
    a=Drawing('assembly',398)
    # A theta graph of clopen types, with the paired terminal sets on its tails.
    for x,y,u,v in [(284,37,284,70),(93,166,249,241),(468,151,324,151),(267,303,267,275)]:
        a.edge(x,y,u,v,PINE,2.5,False,'solid')
    for x,y,u,v in [(319,82,468,132),(319,248,468,169),(284,361,284,334),(249,151,100,151)]:
        a.edge(x,y,u,v,BLUE,2.5,False,'open')
    for x,y,u,v in [(249,82,97,132),(316,166,469,166),(302,303,302,275)]:
        a.edge(x,y,u,v,OCHRE,2,True)
    for x,y,title,col in [
            (165,84,'d − 2',OCHRE),(404,78,'β',BLUE),
            (172,127,'γ',BLUE),(385,127,'id',PINE),(365,187,'d − 2',OCHRE),
            (147,212,'α',PINE),(406,231,'β',BLUE),
            (239,288,'α',PINE),(346,288,'d − 2',OCHRE)]:
        a.text(x,y,title,17,col,True)
    for x,y,name,side in [(284,20,'Θ₀',0),(284,86,'R₁',1),(63,151,'J₀',0),
                         (284,151,'P₁',1),(502,151,'P₀',0),(284,257,'J₁',1),
                         (284,318,'R₀',0),(284,378,'Θ₁',1)]:
        col=BLUE if side else PINE
        a.rect(x,y,69,32,col,ICE if side else LIGHT)
        a.text(x,y,name,19,col,True)
    a.save()


def blocks():
    a = Drawing('blocks', 213)
    for x, label in [(48, 'Input'), (225, 'Output'), (407, 'Block load'), (510, 'Load on I')]:
        a.text(x, 14, label, 14, MUTED, True)
    a.edge(6, 30, 562, 30, LINE, 1)
    for row, subscript in enumerate('₁₂₃₄'):
        active = row < 3
        y = 54 + 44 * row
        ink = PINE if active else MUTED
        shade = LIGHT if active else WHITE
        a.rect(48, y, 76, 32, ink, shade)
        a.text(48, y, '2A' + subscript, 17, ink, True)
        a.edge(98, y, 147, y, ink, 1.8, not active, 'solid' if active else 'open')
        a.rect(199, y, 80, 32, ink, shade)
        a.text(199, y, '2B' + subscript, 17, ink, True)
        a.text(255, y, '+', 18, INK)
        a.rect(293, y, 44, 32, BLUE if active else MUTED, ICE if active else WHITE)
        a.text(293, y, 'Z', 17, BLUE if active else MUTED, True)
        a.text(407, y, '1' if active else '0', 18, ink, True)
        a.text(510, y, '1' if active else '3', 18, OCHRE, True)
    a.edge(353, 35, 353, 205, LINE, 1)
    a.save()


def games():
    a=Drawing('games',196)
    for row,y in enumerate((32,98,164)):
        color=[PINE,BLUE,OCHRE][row]
        a.edge(68,98,200,y,color,2)
        for sign in (-1,1):
            a.edge(200,y,318,y+sign*17,color,1.6)
            a.dot(318,y+sign*17,4,color,color)
            a.edge(327,y+sign*17,360,y+sign*17,color,1.6,True)
        a.dot(200,y,6,color,color)
        a.text(386,y,'Exterior '+str(row+1),15,color,True,'left')
    a.dot(68,98,9,INK,INK)
    a.text(37,65,'Center',14,INK,True)
    a.text(39,124,'side 0',14,MUTED)
    a.save()


if __name__=='__main__':
    for generate in (spectra,levels,rational_mixing,assembly,blocks,games):
        generate()
