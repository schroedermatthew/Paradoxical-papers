"""Draw the five vector figures for Paper 6 and rasterize them for HTML."""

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
    """Use top-left coordinates on the same 568-point page as Paper 5."""

    def __init__(self, name, height):
        self.h = height
        self.path = OUT / f"{name}.pdf"
        self.c = canvas.Canvas(str(self.path), pagesize=(568, height), invariant=1)
        self.c.setTitle("Minimal models | " + name)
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

    def polygon(self, vertices, fill):
        path = self.c.beginPath()
        path.moveTo(vertices[0][0], self.h - vertices[0][1])
        for x, y in vertices[1:]:
            path.lineTo(x, self.h - y)
        path.close()
        self.c.setFillColor(HexColor(fill))
        self.c.drawPath(path, fill=1, stroke=0)

    def save(self):
        self.c.showPage()
        self.c.save()
        with fitz.open(self.path) as pdf:
            page = pdf[0].get_pixmap(matrix=fitz.Matrix(3, 3), alpha=False)
            page.save(self.path.with_suffix(".png"))


def diamond():
    d = Drawing("diamond", 224)
    for x, y, rows, period, stroke, fill in (
            (284, 34, "{6, 10}", "2", PINE, LIGHT),
            (94, 112, "{6}", "6", BLUE, ICE),
            (474, 112, "{10}", "10", BLUE, ICE),
            (284, 190, "∅", "∞", OCHRE, GOLD)):
        d.box(x, y, 152, 56, stroke, fill)
        # Keep the braces within the subscript, even for a singleton.
        d.text(x - pdfmetrics.stringWidth(rows, "B", 15) / 2,
               y - 13, "X", 20, stroke, True)
        d.text(x + pdfmetrics.stringWidth("X", "B", 20) / 2,
               y - 7, rows, 15, stroke, True)
        d.text(x, y + 13, "period " + period, 15, INK)
    for sign, first, second in ((-1, 10, 6), (1, 6, 10)):
        d.edge(284 + sign * 82, 48, 284 + sign * 151, 79, INK, 2.3, arrow=True)
        d.edge(284 + sign * 151, 145, 284 + sign * 82, 176, INK, 2.3, arrow=True)
        d.text(284 + sign * 176, 35, f"forget row {first}", 15, INK)
        d.text(284 + sign * 176, 189, f"forget row {second}", 15, INK)
    d.edge(284, 69, 284, 95, MUTED, 1.8, True)
    d.text(284, 112, "forget both", 15, MUTED)
    d.edge(284, 128, 284, 155, MUTED, 1.8, True, True)
    d.save()


def taper():
    d = Drawing("taper", 226)
    n = 6
    x0, y0, dx, dy = 53, 42, 69, 19
    end = x0 + n * dx
    right, bottom = end + dx, y0 + n * dy
    d.text(161, 16, "Copied weight   θ = max(0, 1 − d/N)", 15, INK, True)
    d.text(472, 16, "N = 6 steps", 15, INK, True)
    d.polygon([(x0, y0), (right, y0), (right, bottom), (end, bottom)], ICE)
    d.polygon([(x0, y0), (end, bottom), (x0, bottom)], LIGHT)
    d.edge(x0, y0, right, y0, LINE, 1)
    d.edge(x0, y0, x0, bottom, MUTED, 1.4)
    d.edge(x0, bottom, right, bottom, MUTED, 1.4)
    d.text(30, y0, "1", 15, INK, True)
    d.text(30, bottom, "0", 15, INK, True)
    d.text(139, 119, "Copied field", 15, PINE, True)
    d.text(440, 77, "Original field", 15, BLUE, True)
    # A single horizontal step and the corresponding drop in weight.
    x, y = x0 + 2 * dx, y0 + 2 * dy
    d.edge(x, y, x + dx, y, OCHRE, 1.8, True)
    d.edge(x + dx, y, x + dx, y + dy, OCHRE, 2)
    d.text(x + dx + 25, y + 4, "1/N", 15, OCHRE, True)
    d.edge(x0, y0, end, bottom, PINE, 2.8)
    d.edge(end, bottom, right, bottom, PINE, 2.8)
    for distance in range(n + 2):
        x = x0 + distance * dx
        y = min(y0 + distance * dy, bottom)
        d.dot(x, y, 4.8, WHITE, PINE)
        d.edge(x, bottom + 7, x, bottom + 11, MUTED, 1.3)
        d.text(x, bottom + 25, str(distance), 15, INK)
    d.text(284, 210, "Graph distance d from E", 15, INK, True)
    d.save()


def marks():
    d = Drawing("marks", 211)
    d.box(142, 84, 268, 154, BLUE, ICE, 22)
    d.text(142, 27, "Outer hole at scale j", 15, BLUE, True)
    d.box(82, 99, 114, 96, OCHRE, GOLD, 16)
    d.text(82, 70, "Scale i", 15, OCHRE, True)
    d.box(485, 84, 150, 154, OCHRE, GOLD, 22)
    d.text(485, 27, "Outer hole", 15, OCHRE, True)
    d.text(485, 50, "at scale i", 15, OCHRE, True)
    d.text(343, 24, "d > Lᵢ", 16, INK, True)
    d.edge(286, 46, 400, 46, INK, 1.5)
    for x in (286, 400):
        d.edge(x, 40, x, 52, INK, 1.5)
    d.text(343, 70, "i < j", 15, MUTED)
    d.edge(211, 111, 103, 111, OCHRE, 2.2, True, True)
    d.text(178, 92, "forces", 14, OCHRE, True)
    # Sample incident edges cross the boundary and stop in the exterior.
    for x, u, color, label in ((229, 313, BLUE, "g′"), (485, 373, OCHRE, "h")):
        d.edge(x, 111, u, 111, color, 2.6)
        d.dot(u, 111, 5, WHITE, color)
        d.dot(x, 111, 16, WHITE, color)
        d.text(x, 110, label, 16, color, True)
    d.dot(82, 111, 16, WHITE, OCHRE)
    d.text(82, 110, "g", 16, OCHRE, True)
    d.text(284, 188, "Scale j fixes full labels and incident edge values for k ≤ j.",
           15, INK, True)
    d.save()


def coding():
    d = Drawing("coding", 211)
    d.box(92, 55, 168, 95, BLUE, ICE, 16)
    d.text(92, 26, "Inside Pₖ", 15, BLUE, True)
    d.text(369, 26, "Outside Pₖ", 15, PINE, True)
    d.edge(92, 76, 309, 76, BLUE, 2.8)
    d.text(235, 57, "prescribed", 14, BLUE, True)
    d.edge(309, 76, 508, 76, PINE, 2.6, True, True)
    d.text(416, 57, "code at w", 14, PINE, True)
    for x, letter, color in ((92, "v", BLUE), (309, "w", PINE), (527, "z", PINE)):
        d.dot(x, 76, 16, WHITE, color)
        d.text(x, 75, letter, 16, color, True)
    d.edge(9, 115, 559, 115, LINE, 1)
    d.text(92, 135, "Keep cₖ(v)", 15, BLUE, True)
    d.text(379, 135, "Prepend the code to cₖ(w)", 15, PINE, True)
    d.box(92, 164, 165, 32, BLUE, ICE)
    d.text(92, 164, "0 1 0 1 1 0 …", 16, BLUE, True)
    d.box(286, 164, 145, 32, PINE, LIGHT)
    d.text(286, 164, "row code", 15, PINE, True)
    d.box(459, 164, 194, 32, BLUE, ICE)
    d.text(459, 164, "1 0 1 1 0 0 1 …", 16, BLUE, True)
    for x, label in ((92, "unchanged"), (286, "fixed length"), (459, "old label")):
        d.text(x, 196, label, 14, MUTED)
    d.save()


def layers():
    d = Drawing("layers", 210)
    d.text(237, 16, "Every positive generator adds 1 modulo k", 16, INK, True)
    d.text(515, 16, "k = 3", 16, INK, True)
    d.edge(9, 34, 559, 34, LINE, 1)
    d.text(55, 54, "Selection", 14, MUTED, True)
    for step, label in enumerate(("v₀", "v₁", "v₂", "v₃")):
        x = 133 + 121 * step
        d.text(x, 54, label, 16, INK, True)
        d.edge(x, 78, x, 167, LINE, 1.4, True)
    # The rows show just the common ray, with every other branch omitted.
    for y, name, color, fill, dashed in (
            (96, "First", BLUE, ICE, False), (159, "Second", OCHRE, GOLD, True)):
        d.text(55, y, name, 15, color, True)
        for step, generator in enumerate(("s₂", "s₅", "s₃")):
            x = 133 + 121 * step
            d.edge(x + 20, y, x + 101, y, color, 2.5, dashed, True)
            d.text(x + 60.5, y - 17, generator, 16, color, True)
        for step in range(4):
            x = 133 + 121 * step
            d.dot(x, y, 16, fill, color)
            d.text(x, y, str(step % 3), 16, color, True)
        d.text(542, y - 1, "⋯", 23, color, True)
    d.text(284, 196, "The layer repeats at v₃. The group vertex is new.", 15, INK)
    d.save()


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    diamond()
    taper()
    marks()
    coding()
    layers()
