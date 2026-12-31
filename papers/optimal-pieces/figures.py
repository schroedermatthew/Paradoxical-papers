"""Build vector diagrams for Paper 4 and matching embedded PNGs."""
from math import atan2, cos, sin
from pathlib import Path
import fitz
from matplotlib import get_data_path
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor

OUT = Path(__file__).resolve().parent/'figures'
OUT.mkdir(exist_ok=True)
FONT_DIR = Path(get_data_path()) / 'fonts/ttf'
for font, style in [('S', ''), ('B', '-Bold')]:
    pdfmetrics.registerFont(TTFont(font, str(FONT_DIR / f'DejaVuSans{style}.ttf')))

INK = '#132f43'
PINE = '#026d60'
BLUE = '#204e95'
OCHRE = '#935319'
MUTED = '#526978'
LINE = '#bacbd0'
LIGHT = '#e3f3ef'
ICE = '#e9f0fc'
GOLD = '#fff1d6'
WHITE = '#ffffff'


class Drawing:
    def __init__(self, name, height):
        self.h = height
        self.path = OUT/(name+'.pdf')
        self.c = canvas.Canvas(str(self.path), pagesize=(568, height), invariant=1)
        self.c.setTitle('Optimal piece counts | '+name)
        self.c.setLineCap(1)

    def text(self, x, y, text, size=15, fill=INK, bold=False, align='center'):
        c = self.c
        c.setFont('B' if bold else 'S', size)
        c.setFillColor(HexColor(fill))
        fn = {'center':c.drawCentredString, 'left':c.drawString, 'right':c.drawRightString}[align]
        fn(x, self.h-y-size*.34, text)

    def rect(self, x, y, w, h, stroke, fill, r=6, lw=1.5):
        self.c.setFillColor(HexColor(fill))
        self.c.setStrokeColor(HexColor(stroke))
        self.c.setLineWidth(lw)
        self.c.roundRect(x-w/2, self.h-y-h/2, w, h, r, fill=1, stroke=1)

    def dot(self, x, y, r=6, fill=WHITE, stroke=PINE):
        self.c.setFillColor(HexColor(fill))
        self.c.setStrokeColor(HexColor(stroke))
        self.c.setLineWidth(1.9)
        self.c.circle(x, self.h-y, r, fill=1, stroke=1)

    def edge(self, x, y, u, v, color=INK, width=2, dashed=False, arrow=None):
        c = self.c
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        if dashed:
            c.setDash(4, 4)
        c.line(x, self.h-y, u, self.h-v)
        c.setDash()
        if arrow:
            t = atan2(v-y, u-x)
            points = [(u-11*cos(t+a), v-11*sin(t+a)) for a in (-.46, .46)]
            p = c.beginPath()
            p.moveTo(u, self.h-v)
            for a, b in points:
                p.lineTo(a, self.h-b)
            p.close()
            c.setFillColor(HexColor(WHITE if arrow=='open' else color))
            c.drawPath(p, fill=1, stroke=1)

    def save(self):
        self.c.showPage()
        self.c.save()
        with fitz.open(self.path) as pdf:
            pdf[0].get_pixmap(matrix=fitz.Matrix(3, 3), alpha=False).save(self.path.with_suffix('.png'))


def counts():
    d = Drawing("counts", 214)
    d.text(10, 16, "Dimension", 14, MUTED, True, "left")
    for i, label in enumerate(("3", "4", "5 or more")):
        y = 64 + 57*i
        d.text(15, y, label, 16, INK, True, "left")
        d.edge(10, y-29, 557, y-29, LINE, 1)
    for m in range(2, 6):
        x = 171+109*(m-2)
        d.text(x, 16, f"{m} copies", 14, MUTED, True)
        for i, triples in enumerate((m, min(m, 3), 2)):
            y = 64 + 57*i
            for j in range(m):
                u = x-17+13*(j-(m-1)/2)
                for k in range(3):
                    d.edge(u-3.1, y+10-8*k, u+3.1, y+10-8*k, PINE, 4.7)
                if j >= triples:
                    d.rect(u, y-14, 9, 4.4, OCHRE, GOLD, 1, 1.5)
            d.text(x+38, y, str(4*m-triples), 17, INK, True)
    d.save()


def shell():
    d = Drawing("shell", 237)
    d.text(145, 14, "Where the translation fails", 15, INK, True)
    d.text(423, 14, "Two origins for one target", 15, INK, True)
    d.edge(286, 6, 286, 228, LINE, 1)
    # Original circle radius 80, translated 64 units to the right.
    d.dot(112, 120, 80, GOLD, OCHRE)
    d.dot(112, 120, 73, WHITE, WHITE)
    d.dot(176, 120, 80, LIGHT, PINE)
    d.c.setStrokeColor(HexColor(INK))
    d.c.setLineWidth(1.25)
    d.c.circle(112, 117, 80, stroke=1, fill=0)
    d.edge(144, 35, 144, 205, MUTED, 1.4, True)
    d.edge(112, 120, 175, 120, PINE, 1.8, arrow=True)
    for x, label in ((112, '0'), (176, 'v')):
        d.dot(x, 120, 3, INK, INK)
        d.text(x, 139, label, 14, INK, True)
    d.dot(35, 120, 4, OCHRE, OCHRE)
    d.text(15, 120, 'y', 16, OCHRE, True)
    d.text(142, 222, 'Outer shell in cross section', 13, MUTED)
    d.rect(422, 58, 65, 34, OCHRE, GOLD)
    d.text(422, 57, 'y', 17, OCHRE, True)
    for x, u, name in ((340, 404, "σ"), (504, 440, "τ")):
        d.edge(x, 164, u, 79, BLUE, 1.9, arrow=True)
        d.text((x+u)/2 + (-18 if x < u else 18), 112, name, 17, BLUE, True)
    d.edge(340, 165, 504, 165, PINE, 2.4, True)
    for x, label in ((340, "z"), (504, "c z")):
        d.dot(x, 165, 7, WHITE, PINE)
        d.text(x, 188, label, 16, PINE, True)
    d.text(422, 221, "One endpoint must supply y", 13, MUTED)
    d.save()


def centers():
    d = Drawing('centers', 218)
    d.text(85, 15, "Source", 15, INK, True)
    d.text(274, 15, "Motion", 15, INK, True)
    d.text(469, 15, "Target", 15, INK, True)
    for i, (start, move, end, color) in enumerate((
            ('Cap set R', 'identity', 'R in row 0', BLUE),
            ('Ball B', 't', 'β in row 0', PINE),
            ('β′ inside β', 'rotation', 'β′ in row 1', PINE),
            ('H₂ inside β', 'translation', 'β′ in row 2', OCHRE))):
        y = 54+45*i
        d.rect(85, y, 144, 33, color, WHITE)
        d.text(85, y, start, 15, color)
        d.edge(164, y, 385, y, color, 1.8, i == 3, True)
        d.rect(272, y, 32 if i == 1 else (112 if i == 3 else 88),
               22, WHITE, WHITE)
        d.text(272, y, move, 14, color, True)
        d.rect(469, y, 150, 33, color, (ICE, LIGHT, LIGHT, GOLD)[i])
        d.text(469, y, end, 15, INK)
    d.save()


def path():
    d = Drawing("path", 161)
    for j, x in enumerate((56, 208, 360, 512)):
        forced = j in (0, 3)
        d.text(x, 13, "Mark" if forced else "Two options", 14,
               OCHRE if forced else BLUE, True)
        d.rect(x, 47, 54, 31, OCHRE if forced else BLUE, GOLD if forced else ICE)
        d.text(x, 47, f"T{j}", 14, INK)
        for k in (j-1, j):
            if 0 <= k < 3:
                d.edge(x, 64, 132+k*152, 110, OCHRE if forced else BLUE,
                       2.3 if forced else 1.7, j == 3)
    for k in range(3):
        d.dot(132+k*152, 111, 8, LIGHT, PINE)
        d.text(132+k*152, 139, f"Source {k+1}", 14, PINE, True)
    d.save()


def runs():
    d = Drawing('runs', 145)
    d.text(284, 14, "A forbidden pattern", 15, INK, True)
    for x in (60, 284, 508):
        d.rect(x, 88, 98, 36, BLUE, ICE)
        d.text(x, 88, "Color p", 15, BLUE, True)
    for x in (172, 396):
        d.text(x, 51, "Earlier colors", 14, PINE, True)
        d.edge(x-63, 88, x+63, 88, PINE, 2, True)
        for u in (x-38, x-13, x+13, x+38):
            d.dot(u, 88, 4, LIGHT, PINE)
    for x in (185, 383):
        d.dot(x, 88, 6, GOLD, OCHRE)
        d.edge(x, 97, x, 115, OCHRE, 1.4)
    d.text(284, 131, "Phases close to those of earlier colors", 14, OCHRE, True)
    d.save()


if __name__ == '__main__':
    counts()
    shell()
    centers()
    path()
    runs()
