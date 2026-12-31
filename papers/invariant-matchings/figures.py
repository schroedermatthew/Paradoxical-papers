"""Draw the three invariant probability diagrams as PDFs and 3x PNGs."""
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
        self.page.setTitle("Matching spectra with an invariant probability | " + stem)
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


def levels():
    a = Diagram("levels", 145)
    centers = [43, 161, 279, 397, 515]
    for i, (left, right) in enumerate(zip(centers, centers[1:])):
        a.line([(left + 17, 59), (right - 17, 59)], GRAY, 1.9)
        a.label(left + 40, 44, "d" if i == 0 else "1", 15, INK, True)
        a.label(right - 40, 44, "h", 15, INK, True)
        a.label((left + right) / 2, 76, ("X₀", "Y₀", "X₁", "Y₁")[i], 15, GRAY)
    for i, x in enumerate(centers):
        if i % 2:
            a.label(x, 14, "Source", 14, BLUE, True)
            a.disc(x, 59, 23, BLUE, ICE)
        else:
            a.label(x, 14, "Terminal" if i == 4 else "Target", 14, GREEN, True)
            a.box(x, 59, 54, 40, GREEN, PALE)
        a.label(x, 59, ("P₀", "A₀", "P₁", "A₁", "P₂")[i], 19,
                BLUE if i % 2 else GREEN, True)
    a.line([(542, 59), (564, 59)], OCHRE, 2, dashed=True)
    a.box(284, 118, 558, 39, SAND, SAND)
    for x, label in zip((44, 147, 264, 379, 500),
                        ("b₀ ≥ 0", "Y₀ − k ≥ h b₀", "b₁ ≥ h² b₀",
                         "Y₁ − k ≥ h b₁", "k = b₂ ≥ h² b₁")):
        a.label(x, 118, label, 14, OCHRE, True)
    a.save()


def routes():
    # Column numbers are positions modulo 2n. The P-coordinate advances too.
    a = Diagram("routes", 215)
    n = 4
    x = [93 + 61 * j for j in range(2 * n)]
    top, bottom = 68, 134
    a.label(26, top, "S¹", 19, BLUE, True)
    a.label(26, bottom, "S⁰", 19, GREEN, True)
    a.label(26, 42, "j", 15, GRAY, True)
    for j, col in enumerate(x):
        a.label(col, 42, str(j), 15, OCHRE if j in (0, n) else GRAY, True)
        used = j > n
        a.line([(col, bottom), (col, top)], GREEN if used else FAINT,
               3.3 if used else 1.4, dashed=not used)
    for j in range(2 * n - 1):
        used = j < n
        a.line([(x[j], bottom), (x[j + 1], top)], BLUE if used else FAINT,
               3.3 if used else 1.4, dashed=not used)
    # The unused final T₂ edge runs from position 7 to position 0.
    a.line([(x[-1], bottom), (552, bottom), (552, 203), (58, 203),
            (58, top), (x[0], top)], FAINT, 1.4, dashed=True)
    # The two external loads occupy exactly the unmatched lane endpoints.
    a.line([(x[0], top), (x[0] - 36, 14), (38, 14)], OCHRE, 3.3)
    a.line([(x[n], bottom), (x[n], 168)], OCHRE, 3.3)
    a.box(27, 14, 43, 24, OCHRE, SAND)
    a.box(x[n], 179, 45, 25, OCHRE, SAND)
    a.label(27, 14, "J₀", 16, OCHRE, True)
    a.label(x[n], 179, "J₁", 16, OCHRE, True)
    for col in x:
        a.disc(col, top, 6.7, BLUE, WHITE)
        a.box(col, bottom, 13, 13, GREEN, PALE, 1, 2)
    for u, v, name, ink, dashed in ((143, 174, "T₂", BLUE, False),
                                      (239, 270, "Identity", GREEN, False),
                                      (376, 407, "External", OCHRE, False),
                                      (499, 530, "0", GRAY, True)):
        a.line([(u, 14), (v, 14)], ink, 1.5 if dashed else 3.2, dashed=dashed)
        a.label(v + (13 if dashed else 9 + pdfmetrics.stringWidth(name, "Bold", 14) / 2),
                14, name, 14, ink, True)
    a.save()


def stars():
    # Rows are grouped by the common unions. The internal cuts differ.
    a = Diagram("stars", 238)
    left, right = 174, 394
    top, middle, end = 37, 119, 201
    a.label(left - 18, 15, "K₁", 18, BLUE, True)
    a.label(left + 17, 15, "cⱼ", 16, OCHRE, True)
    a.label(284, 15, "Identity load", 14, GRAY, True)
    a.label(right, 15, "K₀", 18, GREEN, True)
    for selected, start, stop in ((True, top, middle), (False, middle, end)):
        y = (start + stop) / 2
        ink, tint = (GREEN, PALE) if selected else (GRAY, ICE)
        a.box(284, y, 248, stop - start, tint, tint, 0, .4)
        for boundary in (start + 6, stop - 6):
            a.line([(217, boundary), (351, boundary)], ink, 1.1)
        a.label(284, y, "k − k/q" if selected else "k", 17, ink, True)
        for x, origin, letter, cut in ((left, 39, "V", start + 51),
                                        (right, 529, "W", start + 41)):
            for index, a0, a1 in ((0, start, cut), (1, cut, stop)):
                j = (1 if selected else 2) + index * 2
                y0 = (a0 + a1) / 2
                endpoint = x - 42 if x == left else x + 42
                a.line([(origin, middle), (endpoint, y0)], ink,
                       3 if selected else 1.6, dashed=not selected)
                a.box(x, y0, 84, a1 - a0, ink, WHITE, 0)
                idx = "₀₁₂₃₄"[j]
                if x == left:
                    a.label(x - 18, y0, letter + idx, 17, ink, True)
                    a.label(x + 17, y0, "+2" if j <= 2 else "−2", 14, OCHRE)
                else:
                    a.label(x, y0, letter + idx, 17, ink, True)
    for x, name, ink, tint in ((39, "O₀", GREEN, PALE), (529, "O₁", BLUE, ICE)):
        a.disc(x, middle, 23, ink, tint)
        a.label(x, middle, name, 18, ink, True)
    a.line([(93, 223), (126, 223)], GREEN, 3)
    a.label(186, 223, "Arm load  k/q", 14, GREEN, True)
    a.line([(298, 223), (331, 223)], GRAY, 1.6, dashed=True)
    a.label(384, 223, "Arm load  0", 14, GRAY, True)
    a.save()


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    for generate in (levels, routes, stars):
        generate()
