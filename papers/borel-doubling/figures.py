"""Draw the seven vector figures for Paper 7 and rasterize them for HTML."""

from math import atan2, cos, sin
from pathlib import Path

import fitz
from matplotlib import get_data_path
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas


OUT = Path(__file__).resolve().parent / "figures"
FONT_DIR = Path(get_data_path()) / "fonts/ttf"
for font, style in (("S", ""), ("B", "-Bold")):
    pdfmetrics.registerFont(TTFont(font, str(FONT_DIR / f"DejaVuSans{style}.ttf")))

INK = "#132f43"
PINE = "#026d60"
BLUE = "#204e95"
OCHRE = "#935319"
MUTED = "#526978"
LINE = "#bacbd0"
LIGHT = "#e3f3ef"
ICE = "#e9f0fc"
GOLD = "#fff1d6"
WHITE = "#ffffff"


class Drawing:
    """Use top-left coordinates on a 568-point page, as in Papers 5 and 6."""

    def __init__(self, name, height):
        self.h = height
        self.path = OUT / f"{name}.pdf"
        self.c = canvas.Canvas(str(self.path), pagesize=(568, height), invariant=1)
        self.c.setTitle("Borel doubling | " + name)
        self.c.setLineCap(1)
        self.c.setLineJoin(1)

    def text(self, x, y, text, size=15, color=INK, bold=False):
        self.c.setFont("B" if bold else "S", size)
        self.c.setFillColor(HexColor(color))
        self.c.drawCentredString(x, self.h - y - size * .34, text)

    def box(self, x, y, width, height, stroke, fill, radius=7, weight=1.5):
        self.c.setFillColor(HexColor(fill))
        self.c.setStrokeColor(HexColor(stroke))
        self.c.setLineWidth(weight)
        self.c.roundRect(x - width / 2, self.h - y - height / 2,
                         width, height, radius, fill=1, stroke=1)

    def dot(self, x, y, radius=6, fill=WHITE, stroke=PINE):
        self.c.setFillColor(HexColor(fill))
        self.c.setStrokeColor(HexColor(stroke))
        self.c.setLineWidth(1.9)
        self.c.circle(x, self.h - y, radius, fill=1, stroke=1)

    def node(self, x, y, label, color=INK, fill=WHITE, radius=16):
        self.dot(x, y, radius, fill, color)
        self.text(x, y - .5, label, 16, color, True)

    def edge(self, x, y, u, v, color=INK, width=2, dashed=False):
        self.c.setStrokeColor(HexColor(color))
        self.c.setLineWidth(width)
        if dashed:
            self.c.setDash(4, 4)
        self.c.line(x, self.h - y, u, self.h - v)
        self.c.setDash()

    def arrow(self, x, y, u, v, color, start=7, end=19, width=2.4):
        angle = atan2(v - y, u - x)
        dx, dy = cos(angle), sin(angle)
        u, v = u - end * dx, v - end * dy
        self.edge(x + start * dx, y + start * dy, u, v, color, width)
        path = self.c.beginPath()
        path.moveTo(u, self.h - v)
        for a in (angle - .46, angle + .46):
            path.lineTo(u - 11 * cos(a), self.h - v + 11 * sin(a))
        path.close()
        self.c.setFillColor(HexColor(color))
        self.c.drawPath(path, fill=1, stroke=0)

    def save(self):
        self.c.showPage()
        self.c.save()
        with fitz.open(self.path) as pdf:
            page = pdf[0].get_pixmap(matrix=fitz.Matrix(3, 3), alpha=False)
            page.save(self.path.with_suffix(".png"))


def ranks():
    d = Drawing("ranks", 219)
    for x, title, color in ((88, "Into x", BLUE), (279, "Out of x", PINE),
                            (477, "Into y", BLUE)):
        d.text(x, 16, title, 16, color, True)
    for y, label_y, label in ((51, 49, "2 · 1st"), (162, 165, "4 · 2nd")):
        d.arrow(21, y, 177, 106, BLUE)
        d.dot(21, y, 6, ICE, BLUE)
        d.text(92, label_y, label, 15, BLUE, True)
    for y, label_y, label in ((51, 49, "1 · 1st"), (162, 165, "9 · 3rd")):
        d.arrow(177, 106, 348, y, PINE, 17, 10)
        d.dot(348, y, 6, LIGHT, PINE)
        d.text(254, label_y, label, 15, PINE, True)
    d.arrow(544, 51, 392, 106, BLUE)
    d.dot(544, 51, 6, ICE, BLUE)
    d.text(470, 49, "8 · 2nd", 15, BLUE, True)
    d.arrow(177, 106, 392, 106, OCHRE, 17, 19, 3.2)
    d.text(305, 90, "Color 6", 16, OCHRE, True)
    d.text(305, 122, "2nd → 1st", 15, OCHRE, True)
    d.node(177, 106, "x")
    d.node(392, 106, "y")
    d.edge(9, 182, 559, 182, LINE, 1)
    d.text(284, 201, "Color 6 sends (x, 2) to (y, 1).", 16, INK, True)
    d.save()


def cutoff():
    d = Drawing("cutoff", 216)
    d.text(284, 16, "Destination height at most h(z) + t", 16, OCHRE, True)
    d.edge(13, 34, 555, 34, OCHRE, 1.9, True)
    # Each parameter is measured from the head of its own arrow.
    for x, y, color, label in ((272, 116, BLUE, "t"), (473, 81, PINE, "t − 1")):
        d.edge(x, 34, x, y - 18, color, 1.7)
        d.edge(x - 5, 34, x + 5, 34, color, 1.7)
        d.text(x + 32, (34 + y - 18) / 2, label, 16, color, True)
    d.arrow(71, 151, 272, 116, BLUE, 17, 19)
    d.arrow(272, 116, 473, 81, PINE, 17, 19)
    d.text(160, 110, "incoming", 15, BLUE, True)
    d.text(381, 122, "outgoing", 15, PINE, True)
    d.node(71, 151, "u")
    d.node(272, 116, "z", BLUE, ICE)
    d.node(473, 81, "v", PINE, LIGHT)
    d.text(71, 182, "h(z) − 1", 15)
    d.text(272, 148, "h(z)", 15, BLUE)
    d.text(473, 112, "h(z) + 1", 15, PINE)
    d.box(351, 185, 389, 40, OCHRE, GOLD, 9)
    d.text(351, 185, "h(z) + t = h(v) + (t − 1)", 17, INK, True)
    d.save()


def levels():
    d = Drawing("levels", 220)
    # Only a few of the older edges in each prescribed pattern are shown.
    for x in (261, 485):
        d.box(x, 100, 143, 181, BLUE, ICE, 15)
        d.text(x, 30, "Pⱼ", 18, BLUE, True)
        for a, b in ((-40, -43), (39, -35), (-35, 39), (7, 55), (42, 28)):
            d.edge(x, 107, x + a, 107 + b, BLUE, 1.7)
            d.dot(x + a, 107 + b, 4.8, WHITE, BLUE)
    d.text(92, 24, "Level j inputs", 15, PINE, True)
    d.text(92, 178, "At most mⱼ − 1", 15, PINE, True)
    for y in (57, 107, 157):
        d.arrow(27, y, 261, 107 + (y - 107) * .19, PINE, 7, 22)
        d.dot(27, y, 6, LIGHT, PINE)
    d.arrow(261, 107, 485, 107, OCHRE, 18, 20, 2.8)
    d.text(373, 68, "One", 15, OCHRE, True)
    d.text(373, 87, "output", 15, OCHRE, True)
    for x in (261, 485):
        d.node(x, 107, "oⱼ", BLUE, WHITE, 18)
    d.text(284, 207, "Each head realizes the prescribed pattern at earlier levels.",
           15, INK)
    d.save()


def pairing():
    d = Drawing("pairing", 212)
    d.text(138, 16, "Past sizes", 16, INK, True)
    d.text(430, 16, "Pairs", 16, INK, True)
    d.edge(284, 9, 284, 202, LINE, 1)
    for x in (44, 138, 232):
        d.arrow(x, 143, 138, 61, MUTED, 17, 19, 2)
        d.node(x, 143, "1", PINE, LIGHT)
        d.edge(x + 292, 143, 430, 61, LINE, 1.8, True)
    d.node(138, 61, "4")
    d.text(138, 188, "4 = 1 + 1 + 1 + 1", 16, INK, True)
    d.edge(336, 143, 430, 143, PINE, 4)
    d.edge(430, 61, 524, 143, OCHRE, 4)
    for x, y, size, color, fill in ((336, 143, "1", PINE, LIGHT),
                                     (430, 143, "1", PINE, LIGHT),
                                     (524, 143, "1", OCHRE, GOLD),
                                     (430, 61, "4", OCHRE, GOLD)):
        d.node(x, y, size, color, fill)
    d.text(383, 185, "Siblings", 15, PINE, True)
    d.text(510, 55, "Parent", 15, OCHRE, True)
    d.text(510, 74, "and child", 15, OCHRE, True)
    d.save()


def lists():
    d = Drawing("lists", 218)
    d.text(40, 18, "Index", 15, INK, True)
    x0, gap = 98, 38
    for i in range(12):
        d.text(x0 + i * gap, 18, str(i), 15, OCHRE if i == 2 else INK, True)
    d.text(550, 18, "…", 18, INK, True)
    d.edge(9, 34, 559, 34, LINE, 1)
    for k, y in ((2, 58), (3, 103), (4, 148)):
        d.text(39, y, f"k = {k}", 16, INK, True)
        for start in range(0, 12, k):
            center = x0 + (start + (k - 1) / 2) * gap
            d.box(center, y, gap * k - 6, 34, LINE, WHITE, 10, 1.3)
        for i in range(12):
            x, position = x0 + i * gap, i % k
            if position == 0:
                d.dot(x, y, 11, PINE, PINE)
                d.text(x, y, "0", 15, WHITE, True)
            elif i == 2:
                d.node(x, y, "2", OCHRE, GOLD, 11)
            else:
                d.text(x, y, str(position), 15)
        d.text(550, y - 2, "…", 18, MUTED, True)
    d.dot(39, 193, 9, PINE, PINE)
    d.text(39, 193, "0", 13, WHITE, True)
    d.text(90, 193, "First", 15, PINE, True)
    d.text(345, 193, "Index 2 has position 2 for every k ≥ 3.", 15, OCHRE, True)
    d.save()


def exchange():
    d = Drawing("exchange", 224)
    d.edge(284, 9, 284, 215, LINE, 1)
    for offset, title, top, bottom in ((0, "Across one edge", "a + 1 + b", "c + 1 + d"),
                                       (288, "After the exchange", "a + d", "b + c")):
        left, right = 27 + offset, 253 + offset
        u, v = 96 + offset, 184 + offset
        d.text(140 + offset, 16, title, 16, INK, True)
        d.text(140 + offset, 44, top, 16, BLUE, True)
        d.text(140 + offset, 205, bottom, 16, OCHRE, True)
        if offset:
            d.edge(u, 123, v, 123, LINE, 2, True)
        else:
            d.arrow(u, 117, v, 117, BLUE, 12, 15)
            d.arrow(v, 129, u, 129, OCHRE, 12, 15)
        d.arrow(left, 64, u, 123, BLUE, 7, 16)
        d.arrow(right, 182, v, 123, OCHRE, 7, 16)
        b_color, d_color = (OCHRE, BLUE) if offset else (BLUE, OCHRE)
        d.arrow(v, 123, right, 64, b_color, 14, 9)
        d.arrow(u, 123, left, 182, d_color, 14, 9)
        for x, y, label, color in ((left + 46, 79, "a", BLUE),
                                    (right - 46, 79, "b", b_color),
                                    (right - 46, 166, "c", OCHRE),
                                    (left + 46, 166, "d", d_color)):
            d.text(x, y, label, 17, color, True)
        d.node(u, 123, "u", INK, WHITE, 13)
        d.node(v, 123, "v", INK, WHITE, 13)
        d.dot(left, 64, 6, BLUE, BLUE)
        d.dot(right, 182, 6, OCHRE, OCHRE)
        d.dot(right, 64, 6, WHITE, b_color)
        d.dot(left, 182, 6, WHITE, d_color)
    d.save()


def meeting():
    """Number the four paths, with two lanes along the single opposed edge."""
    d = Drawing("meeting", 247)
    d.arrow(42, 39, 229, 123, INK, 18, 23, 2.8)
    d.arrow(42, 207, 229, 123, BLUE, 18, 23, 2.8)
    d.arrow(229, 132, 523, 132, BLUE, 21, 19, 2.8)
    d.arrow(523, 114, 229, 114, OCHRE, 17, 23, 2.8)
    d.arrow(229, 123, 441, 29, OCHRE, 22, 19, 2.8)
    d.arrow(229, 123, 441, 217, PINE, 22, 19, 2.8)
    for x, y, text, color in ((130, 49, "1 · last", INK),
                              (130, 197, "2 · middle", BLUE),
                              (391, 151, "2 · last", BLUE),
                              (391, 94, "3 · first", OCHRE),
                              (305, 51, "3 · middle", OCHRE),
                              (305, 195, "4 · first", PINE)):
        d.text(x, y, text, 15, color, True)
    d.node(42, 39, "x")
    d.node(42, 207, "y", BLUE, ICE)
    d.node(229, 123, "z", INK, WHITE, 20)
    d.node(523, 123, "u", OCHRE, GOLD, 17)
    d.node(441, 29, "v", OCHRE, GOLD)
    d.node(441, 217, "w", PINE, LIGHT)
    d.text(504, 85, "flow 0", 14, MUTED, True)
    d.text(499, 29, "score 2", 14, OCHRE, True)
    d.text(499, 217, "score 1", 14, PINE, True)
    d.save()


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    ranks()
    cutoff()
    levels()
    pairing()
    lists()
    exchange()
    meeting()
