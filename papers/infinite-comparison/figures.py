"""Draw the three open comparison diagrams as PDFs and 3x PNGs."""
from importlib.util import find_spec
from pathlib import Path

import fitz
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


OUT = Path(__file__).resolve().parent / "figures"
FONTS = Path(find_spec("matplotlib").origin).parent / "mpl-data/fonts/ttf"
for face, suffix in (("Regular", ""), ("Bold", "-Bold")):
    pdfmetrics.registerFont(TTFont(face, str(FONTS / f"DejaVuSans{suffix}.ttf")))

INK = "#143346"
GREEN = "#006858"
BLUE = "#234E8A"
OCHRE = "#8A4D10"
GRAY = "#4C6573"
FAINT = "#8399A4"
PALE = "#E3F3EF"
ICE = "#E9F0FC"
SAND = "#FFF1D9"
WHITE = "#FFFFFF"
WIDTH = 568


class Diagram:
    """Use page points with the origin at top left."""

    def __init__(self, stem, height):
        self.path = OUT / f"{stem}.pdf"
        self.h = height
        self.page = Canvas(str(self.path), pagesize=(WIDTH, height), invariant=1)
        self.page.setTitle("Dynamical Comparison in Infinite Dimensions | " + stem)
        self.page.setLineCap(1)
        self.page.setLineJoin(1)

    def label(self, x, y, label, size=15, ink=INK, bold=False):
        face = "Bold" if bold else "Regular"
        self.page.setFillColor(HexColor(ink))
        self.page.setFont(face, size)
        self.page.drawCentredString(x, self.h - y - size * .34, label)

    def box(self, x, y, w, h, ink, fill, corner=5, thick=1.6):
        self.page.setFillColor(HexColor(fill))
        self.page.setStrokeColor(HexColor(ink))
        self.page.setLineWidth(thick)
        self.page.roundRect(x - w / 2, self.h - y - h / 2, w, h, corner,
                            stroke=1, fill=1)

    def disc(self, x, y, r, ink, fill=WHITE):
        self.page.setFillColor(HexColor(fill))
        self.page.setStrokeColor(HexColor(ink))
        self.page.setLineWidth(2)
        self.page.circle(x, self.h - y, r, stroke=1, fill=1)

    def line(self, points, ink=GRAY, thick=1.6, dashed=False):
        u, v = points[0]
        self.page.setStrokeColor(HexColor(ink))
        self.page.setLineWidth(thick)
        if dashed:
            self.page.setDash(4, 4)
        path = self.page.beginPath()
        path.moveTo(u, self.h - v)
        for x, y in points[1:]:
            path.lineTo(x, self.h - y)
        self.page.drawPath(path)
        self.page.setDash()

    def save(self):
        self.page.showPage()
        self.page.save()
        with fitz.open(self.path) as pdf:
            raster = pdf[0].get_pixmap(matrix=fitz.Matrix(3, 3), alpha=False)
            raster.save(self.path.with_suffix(".png"))


def intervals():
    a = Diagram("intervals", 132)
    # Positions on the line are proportional to cumulative probability.
    cuts = [0, 31, 71, 100]
    positions = [28 + 5.12 * cut for cut in cuts]
    for i, (ink, fill) in enumerate(((BLUE, ICE), (GREEN, PALE), (OCHRE, SAND))):
        left, right = positions[i:i + 2]
        middle = (left + right) / 2
        length = (cuts[i + 1] - cuts[i]) / 100
        a.box(middle, 18, right - left - 10, 29, fill, fill)
        a.label(middle, 18, f"Length {length:.2f}", 15, ink, True)
        a.line([(left, 57), (right, 57)], ink, 4.4)
        mark = 28 + 128 * (i + 1)
        a.line([(mark, 57), (mark, 96)], ink, 1.8, dashed=True)
        a.disc(mark, 57, 7, ink, ink)
        a.box(mark, 112, 61, 30, ink, fill)
        a.label(mark, 112, ("1/4", "1/2", "3/4")[i], 17, ink, True)
    for x, value in zip(positions, cuts):
        a.disc(x, 57, 5.8, INK)
        a.label(x, 79, f"{value / 100:g}", 14, GRAY)
    a.save()


def labels():
    a = Diagram("labels", 224)
    cols = [247, 332, 417, 502]
    rows = [49, 87, 132, 170]
    for x, name in zip([47, 135, *cols], ["Label", "Move", "a", "b", "c", "d"]):
        a.label(x, 14, name, 16, INK, True)
    for index, (name, ink, fill) in enumerate((("q", BLUE, ICE), ("q′", GREEN, PALE))):
        middle = (rows[2 * index] + rows[2 * index + 1]) / 2
        a.box(47, middle, 62, 70, ink, fill)
        a.label(47, middle, name, 20, ink, True)
        # Each tinted block is one Cartesian product of moves and choices.
        a.box(cols[index + 1], middle, 244, 70, fill, fill)
        for i in range(index * 2, index * 2 + 2):
            y = rows[i]
            a.label(135, y, "f" + "₁₂₃₄"[i], 18, ink, True)
            for j in range(index, index + 3):
                x = cols[j]
                if i == j:
                    selected(a, x, y, ink)
                else:
                    a.disc(x, y, 6.5, ink)
    a.disc(116, 208, 6.5, GRAY)
    a.label(193, 208, "Unused choice", 15, GRAY)
    selected(a, 329, 208, INK)
    a.label(409, 208, "Chosen label", 15, INK, True)
    a.save()


def selected(a, x, y, ink):
    a.box(x, y, 27, 23, ink, ink, 4)
    a.line([(x - 7, y), (x - 2, y + 5), (x + 7, y - 5)], WHITE, 2.7)


def digits():
    a = Diagram("digits", 220)
    cols = [229, 361, 493]
    rows = [85, 139, 193]
    a.label(362, 13, "First site depends on t₂", 16, BLUE, True)
    a.label(80, 24, "Second site", 15, GREEN, True)
    a.label(80, 44, "depends on t₁", 15, GREEN, True)
    for j, x in enumerate(cols):
        a.line([(x, 45), (x, rows[-1])], BLUE, 2, dashed=True)
        a.box(x, 43, 59, 29, BLUE, ICE)
        a.label(x, 43, "C" + "₀₁₂"[j], 17, BLUE, True)
    for i, y in enumerate(rows):
        a.line([(80, y), (cols[-1], y)], GREEN, 2.3)
        a.disc(80, y, 20, GREEN, PALE)
        a.label(80, y, "R" + "₀₁₂"[i], 17, GREEN, True)
        for j, x in enumerate(cols):
            a.box(x, y, 77, 32, FAINT, WHITE)
            a.label(x, y, f"({i}, {j})", 17, INK, True)
    a.save()


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    for generate in (intervals, labels, digits):
        generate()

