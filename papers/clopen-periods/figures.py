"""Draw the five vector figures for Paper 5 and rasterize them for HTML."""

from math import atan2, cos, hypot, sin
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
    """Use top-left coordinates on the same 568-point page as Paper 4."""

    def __init__(self, name, height):
        self.h = height
        self.path = OUT / f"{name}.pdf"
        self.c = canvas.Canvas(str(self.path), pagesize=(568, height), invariant=1)
        self.c.setTitle("Clopen periods | " + name)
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

    def head(self, x, y, angle, color):
        path = self.c.beginPath()
        path.moveTo(x, self.h - y)
        for a in (angle - .46, angle + .46):
            path.lineTo(x - 11 * cos(a), self.h - y + 11 * sin(a))
        path.close()
        self.c.setFillColor(HexColor(color))
        self.c.drawPath(path, fill=1, stroke=0)

    def edge(self, x, y, u, v, color=INK, width=2, dashed=False, arrow=False):
        self.c.setStrokeColor(HexColor(color))
        self.c.setLineWidth(width)
        if dashed:
            self.c.setDash(4, 4)
        self.c.line(x, self.h - y, u, self.h - v)
        self.c.setDash()
        if arrow:
            self.head(u, v, atan2(v - y, u - x), color)

    def arc(self, x, u, y, rise, color):
        """Horizontal endpoints, with arrows tangent to a symmetric arch."""
        control = y - rise * 4 / 3
        dx = (u - x) / 5
        self.c.setStrokeColor(HexColor(color))
        self.c.setLineWidth(2.3)
        self.c.bezier(x, self.h - y, x + dx, self.h - control,
                      u - dx, self.h - control, u, self.h - y)
        self.head(u, y, atan2(y - control, dx), color)

    def arrow_between(self, x, y, u, v, color, width=2.3, gap=8):
        length = hypot(u - x, v - y)
        self.edge(x, y, u - gap * (u - x) / length, v - gap * (v - y) / length,
                  color, width, arrow=True)

    def save(self):
        self.c.showPage()
        self.c.save()
        with fitz.open(self.path) as pdf:
            page = pdf[0].get_pixmap(matrix=fitz.Matrix(3, 3), alpha=False)
            page.save(self.path.with_suffix(".png"))


def threshold():
    d = Drawing("threshold", 182)
    d.text(54, 15, "Singletons", 15, INK, True)
    d.text(339, 15, "Progressions with step k = 2", 15, INK, True)
    d.edge(106, 5, 106, 149, OCHRE, 1.5, dashed=True)
    d.text(106, 166, "q = 3", 15, OCHRE, True)
    for i in range(1, 11):
        x = 28 + (i - 1) * 52
        if i < 3:
            color, fill = MUTED, WHITE
        elif i % 2:
            color, fill = BLUE, ICE
        else:
            color, fill = PINE, LIGHT
        if 3 <= i <= 8:
            sign = 1 if i % 2 else -1
            d.arc(x + 8, x + 96, 95 - 16 * sign, 36 * sign, color)
        d.dot(x, 95, 17, fill, color)
        d.text(x, 95, str(i), 16, color, True)
    for x, sign, color in ((444, 1, BLUE), (496, -1, PINE)):
        d.edge(x + 8, 95 - 16 * sign, x + 30, 95 - 45 * sign, color, 2, True)
        d.text(x + 50, 95 - 47 * sign, "⋯", 24, color, True)
    d.save()


def ends():
    d = Drawing("ends", 205)
    # At u the edge toward the end points into u, at v it points away.
    d.edge(127, 86, 500, 86, GOLD, 15)
    for x, y, u, v, tx, ty in (
            (127, 86, 30, 24, 87, 40), (127, 86, 30, 150, 87, 135),
            (127, 86, 225, 150, 169, 135), (347, 86, 415, 19, 365, 43)):
        d.arrow_between(x, y, u, v, BLUE)
        d.dot(u, v, 5, ICE, BLUE)
        d.text(tx, ty, "1", 16, BLUE, True)
    d.arrow_between(347, 86, 127, 86, BLUE, gap=18)
    d.text(237, 66, "1", 16, BLUE, True)
    d.arrow_between(347, 86, 500, 86, OCHRE)
    d.text(426, 66, "0", 16, OCHRE, True)
    d.dot(500, 86, 5, GOLD, OCHRE)
    d.edge(508, 86, 540, 86, OCHRE, 2, True)
    d.text(552, 85, "ω", 18, OCHRE, True)
    d.edge(160, 24, 306, 24, OCHRE, 1.6, arrow=True)
    d.text(232, 40, "Toward the end", 13, OCHRE)
    for x, label in ((127, "u"), (347, "v")):
        d.dot(x, 86, 15, WHITE, INK)
        d.text(x, 85, label, 17, INK, True)
    d.edge(8, 166, 560, 166, LINE, 1)
    d.text(138, 186, "At u    (1 + 1 + 1) − 1 = 2", 15, INK, True)
    d.text(417, 186, "At v    (1 + 1 + 0) − 0 = 2", 15, INK, True)
    d.save()


def cycle():
    d = Drawing("cycle", 200)
    d.text(120, 15, "A critical cycle", 15, INK, True)
    d.arc(75, 165, 88, 39, BLUE)
    d.arc(165, 75, 112, -39, BLUE)
    d.text(120, 67, "0", 15, BLUE, True)
    d.text(120, 133, "0", 15, BLUE, True)
    for x, u, label in ((65, 12, "u"), (175, 228, "v")):
        d.edge(x, 100, u, 100, MUTED, 1.9, True, True)
        d.text((x + u) / 2, 82, "1", 14, MUTED, True)
        d.dot(x, 100, 16, ICE, BLUE)
        d.text(x, 99, label, 16, BLUE, True)
    d.text(120, 183, "Only 00 keeps both edges", 14, MUTED)
    d.edge(241, 7, 241, 192, LINE, 1)
    d.text(403, 15, "Signed weights", 15, INK, True)
    for x, name in ((365, "q(v) = 0"), (440, "q(v) = 1"), (518, "Sum")):
        d.text(x, 52, name, 13, MUTED, True)
    d.edge(254, 70, 556, 70, LINE, 1)
    d.edge(478, 39, 478, 158, LINE, 1)
    for i, row in enumerate(((0, 1), (1, -1))):
        y = 94 + i * 44
        d.text(289, y, f"q(u) = {i}", 13, MUTED, True)
        for x, number in zip((365, 440), row):
            color, fill = {1: (PINE, LIGHT), -1: (OCHRE, GOLD),
                           0: (MUTED, WHITE)}[number]
            d.box(x, y, 53, 32, color, fill)
            d.text(x, y, {1: "+1", -1: "−1", 0: "0"}[number], 16, color, True)
        d.text(518, y, str(sum(row)), 16, INK, True)
    d.text(405, 183, "Sum over the two choices at v", 14, MUTED)
    d.save()


def holes():
    d = Drawing("holes", 214)
    d.box(145, 90, 267, 163, BLUE, ICE, 26)
    d.text(145, 28, "Outer hole", 15, BLUE, True)
    d.box(88, 101, 124, 108, OCHRE, GOLD, 19)
    d.text(88, 65, "Inner hole", 14, OCHRE, True)
    d.text(424, 26, "Exterior vertex v", 15, INK, True)
    # Only a portion of the incident edges is shown.
    inner = [(48, 94), (48, 137), (109, 111)]
    outer = [(202, 103), (245, 58), (244, 145)]
    for x, y in inner[:2]:
        d.edge(x, y, *inner[2], BLUE, 2.7)
    d.edge(*inner[2], *outer[0], BLUE, 2.7)
    for x, y in outer[1:]:
        d.edge(*outer[0], x, y, BLUE, 2.7)
    d.edge(*outer[0], 367, 103, BLUE, 2.7)
    d.text(310, 84, "fixed", 14, BLUE, True)
    for x, y in inner + outer:
        d.dot(x, y, 6, WHITE, BLUE)
    for x, y in ((427, 53), (503, 73), (503, 133), (427, 153)):
        d.edge(367, 103, x, y, PINE, 2.2)
        d.dot(x, y, 6, LIGHT, PINE)
    d.text(531, 103, "⋯", 23, PINE, True)
    d.dot(367, 103, 14, WHITE, INK)
    d.text(367, 102, "v", 16, INK, True)
    d.text(145, 195, "Copy every incident edge", 14, BLUE, True)
    d.text(424, 195, "At most one neighbor in a hole", 14, PINE, True)
    d.save()


def ray():
    d = Drawing("ray", 211)
    for x, color, label, dashed in (
            (22, BLUE, "First only", False), (209, PINE, "Both", False),
            (360, OCHRE, "Second only", True)):
        d.edge(x, 16, x + 37, 16, color, 3 if color == PINE else 2, dashed, True)
        d.text(x + 48 + pdfmetrics.stringWidth(label, "B", 14) / 2,
               16, label, 14, color, True)
    d.edge(9, 34, 559, 34, LINE, 1)
    # First three generator labels only. At the first vertex the lower
    # bound k-1 is attained. The second vertex offers two common choices.
    choices = (({1, 2}, {2, 3}, 2), ({1, 2, 3}, {1, 3}, 3),
               ({1, 3}, {1, 2, 3}, 1))
    for i, (first, second, chosen) in enumerate(choices):
        x = 41 + i * 151
        for label, dy in zip(sorted({1, 2, 3} - {chosen}), (-54, 54)):
            shared = label in first and label in second
            color = PINE if shared else (BLUE if label in first else OCHRE)
            d.edge(x, 110, x + 68, 110 + dy, color, 2.4, color == OCHRE, True)
            d.text(x + 29, 110 + dy * .78, str(label), 15, color, True)
        d.arrow_between(x, 110, x + 151, 110, PINE, 3.6, 10)
        d.text(x + 96, 94, str(chosen), 16, PINE, True)
    for i in range(4):
        d.dot(41 + 151 * i, 110, 8, LIGHT, PINE)
    d.edge(506, 110, 548, 110, PINE, 3.6, True, True)
    d.text(284, 193, "Each forest selects at least two of the first three labels", 14, INK)
    d.save()


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    threshold()
    ends()
    cycle()
    holes()
    ray()
