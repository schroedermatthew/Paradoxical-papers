"""Build vector diagrams for Paper 3 and matching embedded PNGs."""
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
        self.c.setTitle('One-sided matchings | '+name)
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
    drawing = Drawing('counts', 214)
    drawing.text(8, 16, 'Copies', 14, MUTED, True, 'left')
    rows = (
        ('Clopen perfect', PINE, lambda k: k % 3 == 0),
        ('Clopen side 0', PINE, lambda k: k >= 3),
        ('Clopen side 1', PINE, lambda k: k >= 2),
        ('Borel side 0', BLUE, lambda k: True),
        ('Borel side 1', BLUE, lambda k: True),
    )
    for k in range(1, 10):
        x = 159 + 48 * (k - 1)
        if k in (1, 2, 4):
            drawing.rect(x, 119, 31, 174, GOLD, GOLD, 7)
        drawing.text(x, 16, str(k), 14, MUTED, True)
    for row, (label, color, feasible) in enumerate(rows):
        y = 49 + 35 * row
        drawing.text(8, y, label, 14, color, True, 'left')
        for k in range(1, 10):
            x = 159 + 48 * (k - 1)
            if feasible(k):
                drawing.dot(x, y, 7, color, color)
            else:
                drawing.edge(x - 4, y, x + 4, y, MUTED, 2)
    drawing.save()


def phase():
    drawing = Drawing('phase', 163)
    for label, y in (('Index n', 44), ('Phase φ', 86), ('Tail λ', 132)):
        drawing.text(8, y, label, 14, MUTED if y == 44 else INK, True, 'left')
    # Only the displayed interval closes. The isolated orbit itself is infinite.
    drawing.edge(544, 29, 544, 12, MUTED)
    drawing.edge(544, 12, 106, 12, MUTED)
    drawing.edge(106, 12, 106, 29, MUTED, arrow='solid')
    for n in range(-6, 7):
        x = 325 + 36.5 * n
        drawing.text(x, 44, str(n).replace('-', '−'), 14, MUTED, True)
        phase_value = n % 3
        tail_label = (n if n < 0 else n - 1) % 3
        for y, value, repeats in ((86, phase_value, abs(n) == 6),
                                  (132, tail_label, n in (-1, 0))):
            color, tint = ((PINE, LIGHT), (BLUE, ICE), (OCHRE, GOLD))[value]
            drawing.rect(x, y, 29, 32, INK if repeats else tint, tint,
                         lw=2 if repeats else 1)
            drawing.text(x, y, str(value), 17, color, True)
    drawing.save()


def levels():
    a = Drawing('levels', 148)
    for i in range(4):
        x = 41+120*i
        a.edge(x+24, 72, x+96, 72, MUTED, 1.7)
        a.text(x+39, 55, 'd' if i==0 else '1', 16, INK, True)
        a.text(x+82, 55, 'h', 16, INK, True)
    for i, name in enumerate(('P₀', 'A₀', 'P₁', 'A₁', 'P₂')):
        x = 41+120*i
        color = BLUE if i%2 else PINE
        a.text(x, 15, 'Source' if i%2 else 'Target', 13, color, True)
        a.rect(x, 72, 54, 38, color, ICE if i%2 else LIGHT)
        a.text(x, 72, name, 19, color, True)
        a.text(x, 120, ['start', 'internal', 'internal', 'internal', 'terminal'][i], 13, MUTED)
    a.edge(549, 72, 565, 72, OCHRE, 2, True)
    a.save()


def transfer():
    drawing = Drawing('transfer', 188)
    # At each level the donor list loses the same mass the recipient gains.
    # A horizontal link identifies a common entry on the two adjacent levels.
    lists = (
        ('P₁', (1, 0, 2), (1, 0, 1)),
        ('A₁', (2, 0, 1), (1, 0, 2)),
        ('P₂', (1, 0, 2), (2, 0, 1)),
    )
    drawing.text(27, 86, '−ε', 17, INK, True)
    drawing.text(27, 160, '+ε', 17, INK, True)
    for index, (level, donor, recipient) in enumerate(lists):
        x = 118 + 185 * index
        drawing.text(x, 15, level, 19, BLUE if index == 1 else PINE, True)
        drawing.text(x - 21, 46, 'Back', 13, MUTED, True)
        drawing.text(x + 42, 46, 'Drop' if index == 2 else 'Fwd', 13, MUTED, True)
        for slot in range(3):
            center = x + 42 * (slot - 1)
            discarded = index == 2 and slot == 2
            if discarded:
                color, tint = OCHRE, GOLD
            elif donor[slot] == recipient[slot]:
                color, tint = LINE, WHITE
            elif donor[slot] == 2:
                color, tint = PINE, LIGHT
            else:
                color, tint = BLUE, ICE
            for y, values in ((86, donor), (160, recipient)):
                drawing.rect(center, y, 33, 34, color, tint)
                drawing.text(center, y, str(values[slot]), 17,
                             INK if color == LINE else color, True)
                if discarded:
                    drawing.edge(center - 11, y + 11, center + 11, y - 11, OCHRE, 1.6)
                elif slot == 2:
                    drawing.edge(center + 17, y, center + 84, y, color, 2, dashed=index == 1)
            if color != LINE and not discarded:
                drawing.edge(center, 110, center, 136, color, 2, arrow='solid')
    drawing.save()


def assembly():
    a = Drawing('assembly', 398)
    # A theta graph of clopen types, with the paired terminal sets on its tails.
    for x, y, u, v in [(284, 37, 284, 70), (93, 166, 249, 241), (468, 151, 324, 151), (267, 303, 267, 275)]:
        a.edge(x, y, u, v, PINE, 2.5, False, 'solid')
    for x, y, u, v in [(319, 82, 468, 132), (319, 248, 468, 169), (284, 361, 284, 334), (249, 151, 100, 151)]:
        a.edge(x, y, u, v, BLUE, 2.5, False, 'open')
    for x, y, u, v in [(249, 82, 97, 132), (316, 166, 469, 166), (302, 303, 302, 275)]:
        a.edge(x, y, u, v, OCHRE, 2, True)
    for x, y, title, col in [
            (165, 84, 'd − 2', OCHRE), (404, 78, 'β', BLUE),
            (172, 127, 'γ', BLUE), (385, 127, 'id', PINE), (365, 187, 'd − 2', OCHRE),
            (147, 212, 'α', PINE), (406, 231, 'β', BLUE),
            (239, 288, 'α', PINE), (346, 288, 'd − 2', OCHRE)]:
        a.text(x, y, title, 17, col, True)
    for x, y, name, side in [(284, 20, 'Θ₀', 0), (284, 86, 'R₁', 1), (63, 151, 'J₀', 0),
                         (284, 151, 'Q₁', 1), (502, 151, 'Q₀', 0), (284, 257, 'J₁', 1),
                         (284, 318, 'R₀', 0), (284, 378, 'Θ₁', 1)]:
        col = BLUE if side else PINE
        a.rect(x, y, 69, 32, col, ICE if side else LIGHT)
        a.text(x, y, name, 19, col, True)
    a.save()


if __name__ == '__main__':
    for generate in (counts, phase, levels, transfer, assembly):
        generate()
