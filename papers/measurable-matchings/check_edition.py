"""Check the manuscript, figures, local links, build report, HTML and PDF together."""

import base64
import hashlib
import json
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit

from bs4 import BeautifulSoup
import fitz

HERE = Path(__file__).resolve().parent
PDF = HERE / "Measurable-perfect-matchings.pdf"
TITLE = "Measurable Perfect Matchings in Expanding Graphs"
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "clopen-matchings"))
from build_paper import protect_math

KINDS = ("Theorem", "Lemma", "Definition", "Proposition", "Corollary", "Claim")
RESULT = "(?:" + "|".join(KINDS) + ")"
PLURAL = {("Corollaries" if kind == "Corollary" else kind + "s"): kind for kind in KINDS}
LABEL = r"(?:[A-Z](?:\.\d+)?|\d+(?:\.\d+)?)"
KEY = r"[A-Z][A-Za-z]*\d+[a-z]?"


def require(value, message):
    if not value:
        raise ValueError(message)


def check_hash(path, digest):
    require(hashlib.sha256(path.read_bytes()).hexdigest() == digest,
            f"Stale edition or hash for {path.name}")


def sequence(values, label, start=1):
    require(values == list(range(start, start + len(values))),
            f"Check {label} sequence {values}")


def result_references(body):
    """Recognize both 'Lemma 2' and grouped citations such as 'Theorems A–C and E'."""
    yield from re.findall(rf"\b{RESULT} {LABEL}\b", body)
    separator = r"(?:\s*[-–—,]\s*|\s+(?:and|or|to|through)\s+|,\s+and\s+)"
    pattern = rf"\b({'|'.join(PLURAL)}) ({LABEL}\b(?:{separator}{LABEL}\b)*)"
    for kind, labels in re.findall(pattern, body):
        for label in re.findall(rf"\b{LABEL}\b", labels):
            yield f"{PLURAL[kind]} {label}"


def check_source(source):
    prose, expressions = protect_math(source)
    require(prose.count("## References\n") == 1, "Missing or duplicate References")
    body, bibliography = prose.split("## References\n")
    refs = re.findall(rf"^\*\*\[({KEY})\]\*\*", bibliography, re.M)
    require(refs and len(refs) == len(set(refs)), "Missing or repeated bibliography keys")
    cites = set(re.findall(rf"\[({KEY})\b", body))
    require(cites == set(refs), f"Check bibliography keys {set(refs) ^ cites}")
    body = re.sub(rf"\[{KEY}\b[^\]]*\]", "", body)
    body = body.replace("Theorem W of revisions 24 and 25", "the historical theorem")
    declarations = re.findall(rf"^\*\*({RESULT} {LABEL})\b", body, re.M)
    require(declarations and len(set(declarations)) == len(declarations),
            "Missing or repeated result labels")
    used = set(result_references(body))
    missing = used.difference(declarations)
    require(not missing, f"Missing results {missing}")
    names = [label.split()[-1] for label in declarations]
    require(all(re.fullmatch(r"[A-Z]|[1-9]\d*", name) for name in names),
            "Use single letters and global positive integers for results")
    sequence([ord(n) for n in names if n.isalpha()], "lettered result", ord('A'))
    sequence([int(n) for n in names if n.isdigit()], "numbered result")
    numbers = [int(x) for x in re.findall(r"(?m)^(?:[ ]*\\tag\{|\()(\d+)(?:\}|\) \*)", source)]
    sequence(numbers, "equation")
    require(numbers[-1] == 28, "Missing final equation")
    numbered_sections = re.findall(r"^## (\d+)\. ", body, re.M)
    require(numbered_sections, "No numbered sections")
    sequence([int(x) for x in numbered_sections], "section")
    targets = set(numbered_sections)
    section = None
    subsections = []
    for level, major, minor in re.findall(r"^(#{2,3}) (\d+)(?:\.(\d+))?\. ", body, re.M):
        if level == "##":
            sequence(subsections, f"subsection of {section}")
            section, subsections = major, []
            require(not minor, "A main section has a subsection number")
        else:
            require(major == section and minor, f"Subsection outside section {major}")
            targets.add(major + "." + minor)
            subsections.append(int(minor))
    sequence(subsections, f"subsection of {section}")
    uses = set(re.findall(r"(?:\bSection |§\s*)(\d+(?:\.\d+)?)", body))
    require(uses <= targets, f"Bad section references {uses - targets}")
    figures = re.findall(r"!\[[^\]]+\]\((figures/[\w-]+\.png)\)", body)
    require(figures, "No diagrams")
    called = {int(x) for x in re.findall(r"\bFigure (\d+)", body)}
    require(called == set(range(1, len(figures) + 1)), "Bad diagram references")
    return refs, declarations, figures, len(expressions)


def check_figures(figures, soup, tex):
    require(len(figures) == len(soup.select("figure img")), "Missing diagram")
    for index, (path, tag) in enumerate(zip(figures, soup.select("figure img")), 1):
        require(tag["src"].startswith("data:image/png;base64,") and
                base64.b64decode(tag["src"].split(",")[1], validate=True) ==
                (HERE / path).read_bytes(), f"HTML figure {index} changed")
        require(tag.get("alt") and tag.parent.figcaption.get_text().startswith(f"Figure {index}."),
                "Missing accessible description or caption")
        require(Path(path).with_suffix(".pdf").as_posix() in tex, "Missing LaTeX figure")
        with fitz.open((HERE / path).with_suffix(".pdf")) as vector:
            require(len(vector) == 1, "Figure PDF must have one page")
            raster = vector[0].get_pixmap(matrix=fitz.Matrix(3, 3), alpha=False)
            png = fitz.Pixmap(str(HERE / path))
            require((png.width, png.height, png.samples) ==
                    (raster.width, raster.height, raster.samples),
                    f"Regenerate {path} with the current PyMuPDF renderer")


def check_links(soup, doc):
    pdf_links = [link for page in doc for link in page.get_links()]
    require(all(0 <= link["page"] < len(doc) for link in pdf_links
                if link["kind"] in (fitz.LINK_GOTO, fitz.LINK_NAMED)), "Bad PDF link")
    destinations = {unquote(target.replace("\\", "/")) for link in pdf_links
                    for target in [link.get("file") or link.get("uri")] if target}
    companions = set()
    for tag in soup.select("a[href]"):
        target = tag["href"]
        url = urlsplit(target)
        if url.scheme or url.netloc or not url.path or target in companions:
            continue
        companions.add(target)
        path = HERE / unquote(url.path)
        require(path.is_file(), f"Broken HTML companion link to {target}")
        if url.fragment and path.suffix.lower() in {".htm", ".html"}:
            other = BeautifulSoup(path.read_text(encoding="utf8"), "html.parser")
            require(other.find(id=unquote(url.fragment)), f"Missing linked heading in {target}")
        require(unquote(target) in destinations, f"Missing PDF link to {target}")
    expected = {tag["href"] for tag in soup.select("a[href^='https://']")}
    require(expected and expected <= destinations, f"Missing PDF references {expected - destinations}")
    return len(companions)


def check_edition():
    report = json.loads((HERE / "build-report.json").read_text(encoding="utf8"))
    require(report["status"] == "passed" and report["pdf_compiled"] and
            report["pdf_warnings"] == [] and not report["local_link_errors"],
            "Check the build and XeLaTeX log")
    for field, path in [("pdf", PDF), ("html", HERE / "offlinepaper.html"),
                        ("source", HERE / "PAPER.md"), ("latex", HERE / "latex/main.tex")]:
        check_hash(path, report[field + "_sha256"])
    for name, digest in report["edition_inputs"].items():
        check_hash(HERE / name, digest)
    if "check_status" in report:
        check_hash(HERE / "check_examples.py", report["check_program_sha256"])
        check_hash(HERE / "checks.txt", report["check_output_sha256"])
        require(report["check_status"] == "ALL CHECKS PASSED" and
                (HERE / "checks.txt").read_text(encoding="utf8").splitlines()[-1]
                == report["check_status"], "Incomplete check output")
    try:
        check_hash(PDF, "0" * 64)
    except ValueError:
        pass
    else:
        raise ValueError("A deliberately stale hash passed")
    source = (HERE / "PAPER.md").read_text(encoding="utf-8-sig")
    refs, declarations, figures, count = check_source(source)
    soup = BeautifulSoup((HERE / "offlinepaper.html").read_bytes(), "html.parser",
                         from_encoding="utf-8")
    tex = (HERE / "latex/main.tex").read_text(encoding="utf8")
    require("PAPERMATH" not in tex and not re.search(r"![A-Z]+!", source), "Unfilled marker")
    title = re.search(r"^# (.+)", source, re.M)[1]
    authors = re.search(r"^\*\*(.+?)\*\*$", source, re.M)[1]
    date = re.search(r"^\*([^*\n]+)\*$", source, re.M)[1]
    require(title == TITLE and date == "30 December 2026",
            "Wrong paper title, number or date")
    require(soup.h1.get_text() == title and soup.select_one(".byline").get_text() == authors
            and soup.select_one(".date").get_text() == date, "HTML title, edition or authors differ")
    expressions = soup.select("span.tex")
    require(len(expressions) == count == report["expected_math_count"] and
            all(x.find("math") for x in expressions), "Unrendered math")
    require(not soup.select("merror,script,iframe,object,embed,link[rel=stylesheet]"),
            "Invalid offline HTML")
    heads = soup.select("h2,h3")
    links = [a["href"] for a in soup.select("details nav a")]
    require(links == ["#" + h["id"] for h in heads], "Contents do not follow headings")
    check_figures(figures, soup, tex)
    with fitz.open(PDF) as doc:
        require(doc.metadata["title"] == title and doc.metadata["author"] == authors,
                "PDF title or authors differ")
        outline = doc.get_toc()
        expected = [h.get_text() for h in heads if h.get_text() != "Abstract"]
        require([row[1] for row in outline] == expected, "PDF outline differs from HTML")
        require(all(1 <= row[2] <= len(doc) for row in outline), "Bad bookmark target")
        # Expand print ligatures for text comparisons.
        flags = fitz.TEXTFLAGS_TEXT & ~fitz.TEXT_PRESERVE_LIGATURES
        pages = [page.get_text(flags=flags) for page in doc]
        require(all(t.strip() and "\ufffd" not in t for t in pages), "Empty page or missing glyph")
        cover = " ".join(pages[0].split())
        require(date in cover and title in cover and authors in cover,
                "Printed title, edition or authors differ")
        captions = [name for text in pages for name in re.findall(r"(?m)^Figure (\d+)\.", text)]
        require(captions == [str(i + 1) for i in range(len(figures))],
                "Missing or repeated PDF figure caption")
        companions = check_links(soup, doc)
        toc = [row for row in outline if row[0] == 1]
        links_first = [l for l in doc[0].get_links() if l["kind"] in (fitz.LINK_GOTO, fitz.LINK_NAMED)]
        require([l["page"] + 1 for l in links_first] == [row[2] for row in toc],
                "Title page contents do not link to the sections")
        entries = [int(x) for x in pages[0].splitlines() if x.strip().isdigit()]
        require(entries == [row[2] for row in toc], "Incorrect printed contents page numbers")
        for pg in doc:
            for x0, y0, x1, y1, *_ in pg.get_text("blocks"):
                require(x0 >= 60 and x1 <= pg.rect.width - 60 and y0 > 0
                        and y1 < pg.rect.height - 45, f"Check page {pg.number+1} margins")
        print(f"Matched source, HTML, LaTeX and PDF hashes. {len(doc)} pages, "
              f"{len(outline)} PDF bookmarks, {len(links)} HTML contents links, "
              f"{companions} local companion links.")
    print(f"{len(expressions)} rendered formulas, {len(refs)} bibliography keys, "
          f"{len(declarations)} result labels, {len(figures)} diagram(s).")


if __name__ == "__main__":
    check_edition()
