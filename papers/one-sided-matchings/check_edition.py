"""Compare the released source, figure files, PDF, HTML and build report."""
import base64
import hashlib
import json
from pathlib import Path
import re
from urllib.parse import unquote

from bs4 import BeautifulSoup
import fitz

HERE = Path(__file__).resolve().parent
PDF = HERE / "One-sided-matchings.pdf"


def require(value, message):
    if not value:
        raise ValueError(message)


def check_hash(path, digest):
    require(hashlib.sha256(path.read_bytes()).hexdigest() == digest,
            f"Stale edition or hash for {path.name}")


def check_identity_arrow(page):
    """Read the arrowhead between the two Q labels in the delivered vector art."""
    labels = {w[4]: fitz.Rect(w[:4]) for w in page.get_text("words") if w[4] in ("Q₀", "Q₁")}
    require(len(labels) == 2, "Figure 5 is missing a Q label")
    left, right = sorted(labels.values(), key=lambda box: box.x0)
    gap = fitz.Rect(left.x1, left.y0, right.x0, left.y1)
    heads = [path for path in page.get_drawings()
             if path["rect"] in gap and path["fill"] and min(path["fill"]) < 0.9
             and len(path["items"]) == 3 and all(s[0] == "l" for s in path["items"])]
    require(len(heads) == 1, "Expected one filled identity arrowhead in Figure 5")
    # Drawing.edge in figures.py starts its triangle at the tip.
    tip, a, b = [s[1] for s in heads[0]["items"]]
    towards_left = labels["Q₁"] == left
    midpoint = (gap.x0 + gap.x1) / 2
    require((tip.x < min(a.x, b.x, midpoint) if towards_left
             else tip.x > max(a.x, b.x, midpoint)), "Figure 5 identity must point from Q₀ to Q₁")


def check_edition():
    report = json.loads((HERE / "build-report.json").read_text(encoding="utf8"))
    require(report["status"] == "passed" and report["pdf_compiled"] and
            report["pdf_warnings"] == [], "Check the build and XeLaTeX log")
    for field, path in [("pdf", PDF), ("html", HERE / "offlinepaper.html"),
                        ("source", HERE / "PAPER.md"), ("latex", HERE / "latex/main.tex")]:
        check_hash(path, report[field + "_sha256"])
    try:
        check_hash(PDF, "0" * 64)
    except ValueError:
        pass
    else:
        raise ValueError("A deliberately stale hash passed")
    source = (HERE / "PAPER.md").read_text(encoding="utf8")
    soup = BeautifulSoup((HERE / "offlinepaper.html").read_bytes(), "html.parser",
                         from_encoding="utf-8")
    tex = (HERE / "latex/main.tex").read_text(encoding="utf8")
    require("PAPERMATH" not in tex and not re.search(r"![A-Z]+!", source), "Unfilled marker")
    title = re.search(r"^# (.+)", source, re.M)[1]
    authors = re.search(r"^\*\*(.+?)\*\*$", source, re.M)[1]
    require(soup.h1.get_text() == title and soup.select_one(".byline").get_text() == authors,
            "HTML title or authors differ")
    expressions = soup.select("span.tex")
    require(len(expressions) == report["expected_math_count"] and
            all(x.find("math") for x in expressions), "Unrendered math")
    require(not soup.select("merror,script,iframe,link[rel=stylesheet]"), "Invalid offline HTML")
    heads = soup.select("h2,h3")
    links = [a["href"] for a in soup.select("details nav a")]
    require(links == ["#" + h["id"] for h in heads], "Contents do not follow headings")
    refs = set(re.findall(r"^\*\*\[([A-Za-z]+\d+)\]\*\*", source, re.M))
    cites = set(re.findall(r"\[([A-Z][a-zA-Z]+\d{2})\b", source.split("## References")[0]))
    require(cites == refs, f"Check bibliography keys {refs ^ cites}")
    declarations = re.findall(r"^\*\*((?:Theorem|Lemma|Definition|Proposition|Corollary) "
                              r"(?:[AB]\.\d+|\d+))\b", source, re.M)
    require(len(set(declarations)) == len(declarations), "Repeated theorem name")
    stripped = re.sub(r"\[[A-Z][a-zA-Z]+\d{2}[^]]*\]", "", source.split("## References")[0])
    used = set(re.findall(r"\b(?:Theorem|Lemma|Definition|Proposition|Corollary) "
                          r"(?:[AB]\.\d+|\d+)\b", stripped))
    require(not used.difference(declarations), f"Missing results {used.difference(declarations)}")
    figures = re.findall(r"!\[[^\]]+\]\((figures/\w+\.png)\)", source)
    require(len(figures) == len(soup.select("figure img")) == 5, "Missing diagram")
    for index, (path, tag) in enumerate(zip(figures, soup.select("figure img")), 1):
        require(base64.b64decode(tag["src"].split(",")[1]) == (HERE / path).read_bytes(),
                f"HTML figure {index} changed")
        require(tag.get("alt") and tag.parent.figcaption.get_text().startswith(f"Figure {index}."),
                "Missing accessible description or caption")
        require(str(Path(path).with_suffix(".pdf").as_posix()) in tex, "Missing LaTeX figure")
        with fitz.open((HERE / path).with_suffix(".pdf")) as vector:
            raster = vector[0].get_pixmap(matrix=fitz.Matrix(3, 3), alpha=False)
            png = fitz.Pixmap(str(HERE / path))
            require((png.width, png.height, png.samples) == (raster.width, raster.height, raster.samples),
                    f"Regenerate {path} with the current PyMuPDF renderer")
    with fitz.open(HERE / "figures/assembly.pdf") as art:
        check_identity_arrow(art[0])
    with fitz.open(PDF) as doc:
        require(doc.metadata["title"] == title and doc.metadata["author"] == authors,
                "PDF title or authors differ")
        outline = doc.get_toc()
        expected = [h.get_text() for h in heads if h.get_text() != "Abstract"]
        require([row[1] for row in outline] == expected, "PDF outline differs from HTML")
        require(all(1 <= row[2] <= len(doc) for row in outline), "Bad bookmark target")
        pages = [page.get_text() for page in doc]
        require(all(t.strip() and "\ufffd" not in t for t in pages), "Empty page or missing glyph")
        edition = re.search(r"^\*(\d+ December 2026)\*$", source, re.M)
        require(edition and edition[1] in " ".join(pages[0].split()) and
                soup.select_one(".date").get_text(strip=True) == edition[1], "Edition missing")
        captions = [name for text in pages for name in re.findall(r"(?m)^Figure (\d+)\.", text)]
        require(captions == list("12345"), "Missing or repeated PDF figure caption")
        check_identity_arrow(doc[next(i for i, text in enumerate(pages) if re.search(r"(?m)^Figure 5\.", text))])
        for target in (
                       "../clopen-matchings/offlinepaper.html", "../matching-spectra/offlinepaper.html",
                       "../invariant-matchings/offlinepaper.html"):
            if target not in source:
                continue
            name = Path(target).parent.name + "/" + Path(target).name
            require(soup.find("a", href=target) and (HERE / unquote(target)).is_file(),
                    f"Broken HTML companion link to {name}")
            require(any(target in (link.get("file"), link.get("uri"))
                        for pg in doc for link in pg.get_links()), f"Missing PDF link to {name}")
        require(all(0 <= link["page"] < len(doc) for pg in doc for link in pg.get_links()
                    if link["kind"] == fitz.LINK_GOTO), "Bad PDF link")
        for pg in doc:
            for x0, y0, x1, y1, *_ in pg.get_text("blocks"):
                require(x0 >= 60 and x1 <= pg.rect.width - 60 and y0 > 0
                        and y1 < pg.rect.height - 45, f"Check page {pg.number+1} margins")
        print(f"Matched source, HTML, LaTeX and PDF hashes. {len(doc)} pages, "
              f"{len(outline)} PDF bookmarks, {len(links)} HTML contents links.")
    print(f"{len(expressions)} rendered formulas, {len(refs)} bibliography keys, "
          f"{len(declarations)} result labels, {len(figures)} figures.")


if __name__ == "__main__":
    check_edition()
