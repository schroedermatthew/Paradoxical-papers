"""Build PAPER.md into offline MathML HTML and a matching LaTeX document.

Run this file from any working directory.  Rendering math invokes the existing
local render_math.cjs at build time; the resulting HTML has no JavaScript or
external stylesheet dependency.  The page fills the browser window, and the
shared wrap_math.py lets long formulas wrap.  This builder does not compile a
PDF.

Dependencies: Python-Markdown, Beautiful Soup, and the existing Node/KaTeX
installation used by ../renderer/render_math.cjs.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import html
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import unicodedata
from urllib.parse import unquote, urlsplit, urlunsplit

import markdown
from bs4 import BeautifulSoup, Comment, NavigableString, Tag


FOLDER = Path(__file__).resolve().parent
RENDERER = FOLDER.parent / 'renderer' / 'render_math.cjs'
# Shared with the research pages.  Python must not leave a cache folder there.
sys.dont_write_bytecode = True
sys.path.insert(0, str(RENDERER.parent))
from wrap_math import STYLE, formula_html, read_formula

TOKEN_PATTERN = re.compile(r"PAPERMATH(\d{6})TOKEN")
CSS = r"""
:root { color-scheme: light; }
* { box-sizing: border-box; }
html { background: #f5f4f0; }
body { margin: 0; color: #20211f; font: 17px/1.62 Georgia, 'Times New Roman', serif; }
main { max-width: none; margin: 0; padding: 2.1rem clamp(18px, 3vw, 64px) 3rem;
       background: white; }
.paper-header { text-align: center; margin-bottom: 2rem; }
.paper-contents { max-width: 66rem; margin: 1rem auto 1.5rem; padding: .65rem 1rem;
                  border-block: 1px solid #dadbd5; font-size: .93em; }
.paper-contents summary { color: #174a72; cursor: pointer; font-weight: 600; }
.paper-contents nav { columns: 23rem 2; column-gap: 2rem; margin: .6rem 0; }
.paper-contents a { display: block; break-inside: avoid; padding: .1rem 0; }
.paper-contents .sub { padding-left: 1rem; font-size: .93em; }
@media print { .paper-contents { display: none; } }
.motto { font-style: italic; font-size: .93em; margin: 0 0 1.4rem; }
h1 { font-size: 1.8rem; line-height: 1.25; font-weight: 600; margin: 0 0 1.1rem; }
.byline { margin: .3rem 0; font-size: 1.02em; }
.date, .front-note { margin: .3rem 0; font-size: .9em; }
h2 { font-size: 1.26rem; line-height: 1.3; margin: 1.9rem 0 .7rem; }
h3 { font-size: 1.07rem; line-height: 1.4; margin: 1.3rem 0 .5rem; }
h4, h5, h6 { font-size: 1em; margin: 1.1rem 0 .4rem; }
p { margin: .65em 0; }
.abstract { font-size: .92em; margin: 1.6rem 1.2rem 2rem; line-height: 1.5; }
.abstract > h2 { font-size: 1em; text-align: center; margin: 0 0 .55rem; }
.abstract p { margin: .4em 0; }
a { color: #174a72; text-underline-offset: .14em; overflow-wrap: anywhere; }
a:focus-visible { outline: 2px solid #174a72; outline-offset: 3px; }
li { margin: .32em 0; }
blockquote { margin: 1rem 1.2rem; padding-left: .9rem; border-left: 2px solid #b7b7b1; }
code { font: .84em/1.4 ui-monospace, Consolas, monospace; overflow-wrap: anywhere; }
pre { padding: .8rem; overflow-x: auto; background: #f4f4f1; border: 1px solid #ddd; }
pre code { white-space: pre; overflow-wrap: normal; }
table { border-collapse: collapse; width: 100%; font-size: .9em; margin: 1rem 0; }
th, td { border: 1px solid #ccc; padding: .4em .5em; text-align: left; vertical-align: top; }
hr { border: 0; border-top: 1px solid #ccc; margin: 1.4rem 0; }
""" + STYLE + r"""math { font-family: 'Cambria Math', 'STIX Two Math', 'Latin Modern Math', serif; }
@media (max-width: 760px) {
  html { background: white; }
  main { padding: 1.5rem 1rem 2rem; }
  h1 { font-size: 1.5rem; }
  .abstract { margin-left: .4rem; margin-right: .4rem; }
}
@page { size: letter; margin: .8in; }
@media print {
  html, body { background: white; }
  body { font-size: 11pt; line-height: 1.42; }
  main { max-width: 7in; margin: 0 auto; padding: 0; }
  h1 { font-size: 18pt; }
  h2, h3, h4 { break-after: avoid; }
  p, li { orphans: 3; widows: 3; }
  .paper-header, .eq { break-inside: avoid; }
  a { color: inherit; text-decoration: none; }
  pre { white-space: pre-wrap; }
}
"""


class BuildError(ValueError):
    """A source or conversion error that should appear in the build report."""


def source_position(source: str, offset: int) -> dict:
    return {
        "line": source.count("\n", 0, offset) + 1,
        "column": offset - source.rfind("\n", 0, offset),
    }


def is_escaped(source: str, offset: int) -> bool:
    count = 0
    offset -= 1
    while offset >= 0 and source[offset] == "\\":
        count += 1
        offset -= 1
    return bool(count % 2)


def protect_math(source: str) -> tuple[str, list[dict]]:
    """Protect paired TeX delimiters before Markdown, leaving code literal.

    Fence and inline-code recognition prevents examples such as `\\(x\\)`
    from becoming math.  Nested, mismatched, and unclosed math delimiters are
    errors, rather than silently leaving raw delimiters in the output.
    """
    if TOKEN_PATTERN.search(source):
        raise BuildError("Source contains the builder's reserved PAPERMATH token.")
    pieces: list[str] = []
    expressions: list[dict] = []
    cursor = 0
    fence: tuple[str, int] | None = None
    while cursor < len(source):
        if cursor == 0 or source[cursor - 1] == "\n":
            end = source.find("\n", cursor)
            end = len(source) if end == -1 else end + 1
            line = source[cursor:end]
            marker = re.match(r" {0,3}(`{3,}|~{3,})([^\n]*)", line)
            if fence is not None:
                pieces.append(line)
                if marker and marker.group(1)[0] == fence[0]:
                    if len(marker.group(1)) >= fence[1] and not marker.group(2).strip():
                        fence = None
                cursor = end
                continue
            if marker:
                fence = (marker.group(1)[0], len(marker.group(1)))
                pieces.append(line)
                cursor = end
                continue
        if source[cursor] == "`" and not is_escaped(source, cursor):
            run = re.match(r"`+", source[cursor:]).group(0)
            search = cursor + len(run)
            close = None
            for match in re.finditer(r"`+", source[search:]):
                if len(match.group(0)) == len(run):
                    close = search + match.end()
                    break
            if close is not None:
                pieces.append(source[cursor:close])
                cursor = close
                continue
        delimiter = source[cursor:cursor + 2]
        if delimiter in (r"\(", r"\[", r"\)", r"\]") and not is_escaped(source, cursor):
            position = source_position(source, cursor)
            if delimiter in (r"\)", r"\]"):
                raise BuildError(f"Unexpected math closer {delimiter} at {position}.")
            expected = r"\)" if delimiter == r"\(" else r"\]"
            start = cursor
            scan = cursor + 2
            while scan < len(source):
                candidate = source[scan:scan + 2]
                if candidate in (r"\(", r"\[", r"\)", r"\]") and not is_escaped(source, scan):
                    if candidate != expected:
                        raise BuildError(
                            f"Math opened at {position} expects {expected}, "
                            f"found {candidate} at {source_position(source, scan)}."
                        )
                    break
                scan += 1
            else:
                raise BuildError(f"Unclosed math delimiter {delimiter} at {position}.")
            index = len(expressions)
            expressions.append({
                "tex": source[cursor + 2:scan],
                "display": delimiter == r"\[",
                "source_start": start,
                **position,
            })
            pieces.append(f"PAPERMATH{index:06d}TOKEN")
            cursor = scan + 2
            continue
        pieces.append(source[cursor])
        cursor += 1
    if fence is not None:
        raise BuildError("Unclosed fenced code block in Markdown source.")
    return "".join(pieces), expressions


def plain_text(node: Tag, expressions: list[dict]) -> str:
    return TOKEN_PATTERN.sub(
        lambda m: expressions[int(m.group(1))]["tex"].strip(),
        node.get_text(" ", strip=True),
    )


def add_heading_ids(soup: BeautifulSoup, expressions: list[dict]) -> None:
    used: set[str] = set()
    for element in soup.find_all(attrs={"id": True}):
        identifier = str(element["id"])
        if identifier in used:
            raise BuildError(f"Duplicate explicit HTML id: {identifier}")
        used.add(identifier)
    for heading in soup.find_all(re.compile(r"^h[1-6]$")):
        if heading.get("id"):
            continue
        label = unicodedata.normalize("NFKD", plain_text(heading, expressions))
        label = label.encode("ascii", "ignore").decode("ascii").lower()
        base = re.sub(r"[^a-z0-9]+", "-", label).strip("-") or "section"
        identifier = base
        number = 2
        while identifier in used:
            identifier = f"{base}-{number}"
            number += 1
        heading["id"] = identifier
        used.add(identifier)


def organize_front_matter(soup: BeautifulSoup) -> dict:
    """Move the source's motto/title/byline/date into one paper header."""
    headings = soup.find_all("h1")
    if len(headings) != 1:
        raise BuildError("PAPER.md must contain exactly one H1 paper title.")
    title = headings[0]
    top = [x for x in soup.contents if isinstance(x, Tag)]
    if title not in top:
        raise BuildError("The H1 title must be a top-level Markdown block.")
    title_index = top.index(title)
    preceding = top[:title_index]
    if len(preceding) != 1 or preceding[0].name != "p":
        raise BuildError("Expected one motto paragraph before the H1 title.")
    metadata = []
    for node in top[title_index + 1:]:
        if node.name in ("h2", "h3", "h4", "h5", "h6"):
            break
        if node.name != "p":
            raise BuildError("Byline and date must be paragraphs before the first section.")
        metadata.append(node)
    if len(metadata) < 2:
        raise BuildError("Expected byline and date paragraphs after the H1 title.")
    header = soup.new_tag("header", attrs={"class": "paper-header"})
    preceding[0].insert_before(header)
    preceding[0]["class"] = ["motto"]
    header.append(preceding[0].extract())
    header.append(title.extract())
    date = next((node for node in metadata[1:]
                 if not node.get_text(strip=True).startswith("Use of Humans")), None)
    if date is None:
        raise BuildError("Expected a date paragraph after the byline.")
    for index, node in enumerate(metadata):
        node["class"] = ["byline" if index == 0 else "date" if node is date else "front-note"]
        header.append(node.extract())
    for heading in list(soup.find_all("h2")):
        if heading.get_text(" ", strip=True).casefold() != "abstract":
            continue
        section = soup.new_tag("section", attrs={
            "class": "abstract", "aria-labelledby": heading["id"],
        })
        siblings = []
        sibling = heading.next_sibling
        while sibling is not None and not (isinstance(sibling, Tag) and sibling.name == "h2"):
            siblings.append(sibling)
            sibling = sibling.next_sibling
        heading.insert_before(section)
        section.append(heading.extract())
        for sibling in siblings:
            section.append(sibling.extract())
    return {"header": header, "title": title, "motto": preceding[0], "metadata": metadata}


def render_math(expressions: list[dict], renderer: Path, node: str) -> dict:
    payload = [read_formula(item["tex"], item["display"]) for item in expressions]
    process = subprocess.run(
        [node, str(renderer)], input=json.dumps(payload), capture_output=True,
        text=True, encoding="utf-8", timeout=120, check=False,
    )
    if process.returncode:
        raise BuildError("Math syntax/rendering check failed:\n" + process.stderr.strip())
    result = json.loads(process.stdout)
    if len(result.get("mathml", [])) != len(expressions):
        raise BuildError("Math renderer returned an unexpected expression count.")
    result["formulas"] = payload
    return result


PUNCTUATION = {
    "\u00a0": " ", "\u202f": " ", "\u2009": " ", "\u200b": "",
    "‘": "`", "’": "'", "‚": ",", "“": "``", "”": "''", "„": "``",
    "–": "--", "—": "---", "‐": "-", "‑": "-", "…": r"\ldots{}",
}
LATIN = {"ß": r"\ss{}", "æ": r"\ae{}", "Æ": r"\AE{}", "œ": r"\oe{}",
         "Œ": r"\OE{}", "ø": r"\o{}", "Ø": r"\O{}", "ł": r"\l{}", "Ł": r"\L{}"}
ACCENTS = {"\u0300": "`", "\u0301": "'", "\u0302": "^", "\u0303": "~",
           "\u0308": '"', "\u030c": "v", "\u0327": "c", "\u030b": "H",
           "\u0328": "k", "\u0306": "u", "\u030a": "r", "\u0307": ".",
           "\u0304": "="}
MATH_CHARACTERS = {
    "α": r"\alpha", "β": r"\beta", "γ": r"\gamma", "δ": r"\delta",
    "ε": r"\varepsilon", "ζ": r"\zeta", "η": r"\eta", "θ": r"\theta",
    "ι": r"\iota", "κ": r"\kappa", "λ": r"\lambda", "μ": r"\mu",
    "ν": r"\nu", "ξ": r"\xi", "π": r"\pi", "ρ": r"\rho",
    "σ": r"\sigma", "τ": r"\tau", "υ": r"\upsilon", "φ": r"\varphi",
    "χ": r"\chi", "ψ": r"\psi", "ω": r"\omega", "Γ": r"\Gamma",
    "Δ": r"\Delta", "Θ": r"\Theta", "Λ": r"\Lambda", "Ξ": r"\Xi",
    "Π": r"\Pi", "Σ": r"\Sigma", "Φ": r"\Phi", "Ψ": r"\Psi", "Ω": r"\Omega",
    "ℕ": r"\mathbb{N}", "ℤ": r"\mathbb{Z}", "ℚ": r"\mathbb{Q}",
    "ℝ": r"\mathbb{R}", "ℂ": r"\mathbb{C}", "ℓ": r"\ell", "ℵ": r"\aleph",
    "≤": r"\leq", "≥": r"\geq", "≠": r"\ne", "≈": r"\approx", "≅": r"\cong",
    "∼": r"\sim", "≃": r"\simeq", "∞": r"\infty", "∅": r"\varnothing",
    "∈": r"\in", "∉": r"\notin", "⊂": r"\subset", "⊆": r"\subseteq",
    "⊃": r"\supset", "⊇": r"\supseteq", "∪": r"\cup", "∩": r"\cap",
    "⊔": r"\sqcup", "→": r"\to", "↦": r"\mapsto", "↔": r"\leftrightarrow",
    "⇒": r"\Rightarrow", "⇔": r"\Leftrightarrow", "×": r"\times", "·": r"\cdot",
    "−": "-", "∀": r"\forall", "∃": r"\exists", "∑": r"\sum", "∏": r"\prod",
    "□": r"\square", "∎": r"\blacksquare", "∗": "*",
}
TEX_ESCAPES = {"\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "$": r"\$",
               "&": r"\&", "%": r"\%", "#": r"\#", "_": r"\_",
               "~": r"\textasciitilde{}", "^": r"\textasciicircum{}"}


def tex_character(character: str) -> str:
    if character in TEX_ESCAPES:
        return TEX_ESCAPES[character]
    if character in PUNCTUATION:
        return PUNCTUATION[character]
    if character in LATIN:
        return LATIN[character]
    if character in MATH_CHARACTERS:
        return r"\ensuremath{" + MATH_CHARACTERS[character] + "}"
    if character.isascii():
        return character
    superscripts = "⁰¹²³⁴⁵⁶⁷⁸⁹"
    subscripts = "₀₁₂₃₄₅₆₇₈₉"
    if character in superscripts:
        return r"\ensuremath{{}^{" + str(superscripts.index(character)) + "}}"
    if character in subscripts:
        return r"\ensuremath{{}_{" + str(subscripts.index(character)) + "}}"
    decomposed = unicodedata.normalize("NFD", character)
    if len(decomposed) > 1 and decomposed[0].isascii():
        base = tex_character(decomposed[0])
        for accent in decomposed[1:]:
            if accent not in ACCENTS:
                break
            base = "\\" + ACCENTS[accent] + "{" + base + "}"
        else:
            return base
    compatible = unicodedata.normalize("NFKD", character)
    if compatible != character and compatible.isascii():
        return "".join(tex_character(c) for c in compatible)
    raise BuildError(
        f"Unsupported prose character {character!r} (U+{ord(character):04X}); "
        "use a supported text spelling or explicit TeX math in the master Markdown."
    )


def escape_tex(text: str) -> str:
    return "".join(tex_character(character) for character in text)


def tex_url(value: str) -> str:
    if "\n" in value or "\r" in value:
        raise BuildError("A hyperlink URL contains a newline.")
    return "".join("\\" + c if c in "%#&_{}" else r"\textbackslash{}" if c == "\\" else c
                   for c in value)


class TexConverter:
    def __init__(self, expressions: list[dict], source: Path, output: Path):
        self.expressions = expressions
        self.source = source
        self.output = output
        self.list_depth = 0
        self.math_seen: list[int] = []

    def text(self, value: str) -> str:
        parts = []
        cursor = 0
        for match in TOKEN_PATTERN.finditer(value):
            parts.append(escape_tex(value[cursor:match.start()]))
            index = int(match.group(1))
            self.math_seen.append(index)
            expression = self.expressions[index]
            if expression["display"]:
                # Preserve source whitespace without adding paragraph breaks in math.
                parts.append("\n\\[" + expression["tex"] + "\\]\n")
            else:
                parts.append(r"\(" + expression["tex"] + r"\)")
            cursor = match.end()
        parts.append(escape_tex(value[cursor:]))
        return "".join(parts)

    def children(self, node: Tag) -> str:
        return "".join(self.convert(child) for child in node.children)

    def anchor(self, node: Tag) -> str:
        identifier = node.get("id")
        return r"\hypertarget{" + tex_url(str(identifier)) + "}{}" if identifier else ""

    def link_url(self, value: str) -> str:
        parsed = urlsplit(value)
        if parsed.scheme.lower() in {"javascript", "vbscript"}:
            raise BuildError("Executable hyperlink scheme is not allowed.")
        if parsed.scheme or parsed.netloc or not parsed.path:
            return value
        target = (self.source.parent / unquote(parsed.path)).resolve()
        relative = Path(os.path.relpath(target, self.output.parent)).as_posix()
        return urlunsplit(("", "", relative, parsed.query, parsed.fragment))

    def convert(self, node) -> str:
        if isinstance(node, Comment):
            return ""
        if isinstance(node, NavigableString):
            return self.text(str(node))
        if not isinstance(node, Tag):
            return ""
        name = node.name.lower()
        if name in {"script", "style", "iframe", "object", "embed"}:
            raise BuildError(f"Unsupported active HTML element <{name}> in Markdown.")
        if name == "p":
            return self.anchor(node) + self.children(node).strip() + "\n\n"
        if name in {"h2", "h3", "h4", "h5", "h6"}:
            command = {"h2": "section", "h3": "subsection"}.get(name, "subsubsection")
            # Preserve the master's numbering verbatim, avoiding duplicate numbers.
            label = self.children(node)
            return ("\n" + self.anchor(node) + "\n\\" + command + "*{" + label + "}\n"
                    + "\\addcontentsline{toc}{" + command + "}{" + label + "}\n\n")
        if name == "h1":
            return self.children(node)
        if name in {"em", "i"}:
            return r"\emph{" + self.children(node) + "}"
        if name in {"strong", "b"}:
            return r"\textbf{" + self.children(node) + "}"
        if name == "a":
            content = self.children(node)
            value = str(node.get("href", ""))
            if not value:
                return self.anchor(node) + content
            if value.startswith("#"):
                return self.anchor(node) + r"\hyperlink{" + tex_url(unquote(value[1:])) + "}{" + content + "}"
            return self.anchor(node) + r"\href{" + tex_url(self.link_url(value)) + "}{" + content + "}"
        if name in {"ul", "ol"}:
            environment = "itemize" if name == "ul" else "enumerate"
            self.list_depth += 1
            if self.list_depth > 4:
                raise BuildError("LaTeX supports at most four list levels in this builder.")
            try:
                result = "\n\\begin{" + environment + "}\n"
                if name == "ol" and node.get("start"):
                    counter = ["enumi", "enumii", "enumiii", "enumiv"][self.list_depth - 1]
                    result += r"\setcounter{" + counter + "}{" + str(int(node["start"]) - 1) + "}\n"
                for child in node.children:
                    if isinstance(child, Tag) and child.name == "li":
                        result += "\\item " + self.children(child).strip() + "\n"
                return result + "\\end{" + environment + "}\n\n"
            finally:
                self.list_depth -= 1
        if name == "li":
            return self.children(node)
        if name == "blockquote":
            return "\n\\begin{quote}\n" + self.children(node) + "\\end{quote}\n\n"
        if name == "pre":
            value = node.get_text()
            if r"\end{verbatim}" in value:
                raise BuildError("Code contains a literal LaTeX verbatim terminator.")
            return "\n\\begin{verbatim}\n" + value.rstrip("\n") + "\n\\end{verbatim}\n\n"
        if name == "code":
            return r"\texttt{" + escape_tex(node.get_text()) + "}"
        if name == "br":
            return "\\\\\n"
        if name == "hr":
            return "\n\\par\\smallskip\\hrule\\smallskip\n"
        if name == "sup":
            return r"\textsuperscript{" + self.children(node) + "}"
        if name == "sub":
            return r"\textsubscript{" + self.children(node) + "}"
        if name == "section" and "abstract" in node.get("class", []):
            content = "".join(self.convert(child) for child in node.children
                              if not (isinstance(child, Tag) and child.name == "h2"))
            heading = node.find("h2", recursive=False)
            return ("\n" + (self.anchor(heading) if heading else "")
                    + "\n\\begin{abstract}\n" + content.strip() + "\n\\end{abstract}\n\n")
        if name == "table":
            rows = node.find_all("tr")
            width = max((len(row.find_all(["th", "td"], recursive=False)) for row in rows), default=0)
            if not width:
                return ""
            if width > 4:
                raise BuildError("Tables wider than four columns need explicit LaTeX support.")
            specification = "@{}" + (f"p{{{0.94 / width:.4f}\\linewidth}}" * width) + "@{}"
            rendered = "\n\\begin{center}\n\\small\n\\begin{tabular}{" + specification + "}\n\\hline\n"
            for row in rows:
                cells = row.find_all(["th", "td"], recursive=False)
                if any(c.get("colspan") or c.get("rowspan") for c in cells):
                    raise BuildError("Merged table cells are not supported.")
                values = [self.children(cell).strip() for cell in cells]
                values.extend([""] * (width - len(values)))
                rendered += " & ".join(values) + r" \\" + "\n\\hline\n"
            return rendered + "\\end{tabular}\n\\end{center}\n\n"
        if name == "img":
            raise BuildError("Images require an explicit figure conversion; no image was silently dropped.")
        if name in {"header", "div", "section", "article", "main", "span", "small", "cite"}:
            return self.anchor(node) + self.children(node)
        raise BuildError(f"Unsupported HTML element <{name}>; conversion would lose formatting.")


def make_latex(soup: BeautifulSoup, front: dict, expressions: list[dict],
               source: Path, output: Path) -> str:
    converter = TexConverter(expressions, source, output)
    title = converter.children(front["title"])
    motto = converter.children(front["motto"])
    metadata = [converter.children(node) for node in front["metadata"]]
    opening = ("\\begin{center}\n{\\itshape " + motto + "\\par}\n\\vspace{1em}\n"
               + "{\\LARGE\\bfseries " + title + "\\par}\n\\vspace{.8em}\n"
               + "{\\large " + metadata[0] + "\\par}\n\\vspace{.3em}\n"
               + metadata[1] + "\\par\n")
    for note in metadata[2:]:
        opening += "{\\small " + note + "\\par}\n"
    opening += "\\end{center}\n\\vspace{.4em}\n"
    body = "".join(converter.convert(node) for node in soup.contents if node is not front["header"])
    if sorted(converter.math_seen) != list(range(len(expressions))):
        raise BuildError("LaTeX conversion did not preserve each source math expression exactly once.")
    preamble = r"""% Generated from PAPER.md by build_paper.py; edit the Markdown source.
\documentclass[11pt]{article}
\usepackage[T1]{fontenc}
\usepackage{amsmath,amssymb}
\usepackage[letterpaper,margin=1in]{geometry}
\usepackage{hyperref}
\hypersetup{colorlinks=true,linkcolor=black,urlcolor=blue}
\setlength{\parindent}{0pt}
\setlength{\parskip}{.55em}
\setlength{\emergencystretch}{2em}
\begin{document}
"""
    return preamble + opening + body + "\n\\end{document}\n"


def make_html(soup: BeautifulSoup, title: str, rendered: dict, expressions: list[dict]) -> str:
    body = str(soup)
    # Add navigation only to the reading edition. Do not duplicate math tokens.
    headings = soup.find_all(["h2", "h3"], id=True)
    if len(headings) >= 10:
        items = []
        for heading in headings:
            label = plain_text(heading, expressions)
            cls = ' class="sub"' if heading.name == "h3" else ""
            items.append(f'<a{cls} href="#{html.escape(heading["id"])}">{html.escape(label)}</a>')
        contents = ('<details class="paper-contents"><summary>Contents</summary>'
                    '<nav aria-label="Contents">' + "\n".join(items) + '</nav></details>')
        body = body.replace("</header>", "</header>\n" + contents, 1)
    for index, expression in enumerate(expressions):
        token = f"PAPERMATH{index:06d}TOKEN"
        if body.count(token) != 1:
            raise BuildError(f"Math token {index} occurs {body.count(token)} times after Markdown; expected once.")
        formula, mathml = rendered["formulas"][index], rendered["mathml"][index]
        if expression["display"]:
            markup = formula_html(formula, mathml)
            body = body.replace(f"<p>{token}</p>", markup).replace(token, markup)
        else:
            body = re.sub(token + r"([,.;:)]*)",
                          lambda found: formula_html(formula, mathml, found.group(1)), body)
    if TOKEN_PATTERN.search(body):
        raise BuildError("Unresolved math token in HTML.")
    return ("<!doctype html>\n<html lang=\"en\"><head>\n<meta charset=\"utf-8\">\n"
            '<meta name="viewport" content="width=device-width, initial-scale=1">\n'
            + "<title>" + html.escape(title) + "</title>\n<style>\n" + CSS
            + "\n</style>\n</head><body><main><article>\n" + body
            + "\n</article></main></body></html>\n")


def validate_html(document: str, output: Path, planned: set[Path]) -> dict:
    soup = BeautifulSoup(document, "html.parser")
    errors = []
    checked = 0
    ids = [str(element["id"]) for element in soup.find_all(attrs={"id": True})]
    duplicates = sorted({identifier for identifier in ids if ids.count(identifier) > 1})
    for element in soup.find_all(["a", "img"]):
        value = element.get("href" if element.name == "a" else "src")
        if not value:
            continue
        parsed = urlsplit(str(value))
        if parsed.scheme.lower() in {"javascript", "vbscript"}:
            errors.append({"link": value, "reason": "executable scheme"})
            continue
        if parsed.scheme or parsed.netloc:
            continue
        checked += 1
        target = (output.parent / unquote(parsed.path)).resolve() if parsed.path else output.resolve()
        if target == output.resolve():
            target_ids = ids
        elif target in planned:
            target_ids = None
        elif not target.exists():
            errors.append({"link": value, "reason": "target missing"})
            continue
        elif target.suffix.lower() in {".html", ".htm"}:
            linked = BeautifulSoup(target.read_text(encoding="utf-8"), "html.parser")
            target_ids = [str(x["id"]) for x in linked.find_all(attrs={"id": True})]
        else:
            target_ids = None
        if parsed.fragment and target_ids is not None and unquote(parsed.fragment) not in target_ids:
            errors.append({"link": value, "reason": "fragment missing"})
    active = [node.name for node in soup.find_all(["script", "iframe", "object", "embed"])]
    linked_styles = [str(node.get("href", "")) for node in soup.find_all("link")]
    if active or linked_styles:
        raise BuildError("Offline HTML unexpectedly contains active elements or linked stylesheets.")
    return {
        "mathml_expressions": len(soup.find_all("span", class_="tex")),
        "heading_ids": {str(h["id"]): h.get_text(" ", strip=True)
                        for h in soup.find_all(re.compile(r"^h[1-6]$"))},
        "duplicate_ids": duplicates,
        "local_links_checked": checked,
        "local_link_errors": errors,
        "runtime_scripts": False,
        "external_stylesheets": False,
        "browser_layout_verified": False,
    }


def build(args: argparse.Namespace) -> dict:
    source = args.source.resolve()
    output = args.html.resolve()
    tex_output = args.tex.resolve()
    report_path = args.report.resolve()
    report = {
        "source": str(source), "html_output": str(output), "latex_output": str(tex_output),
        "built_at_utc": datetime.now(timezone.utc).isoformat(), "status": "failed",
        "math_syntax_errors": [], "pdf_compiled": False,
    }
    try:
        raw = source.read_bytes()
        report["source_sha256"] = hashlib.sha256(raw).hexdigest()
        source_text = raw.decode("utf-8-sig")
        protected, expressions = protect_math(source_text)
        report.update({
            "expected_math_count": len(expressions),
            "inline_math_count": sum(not item["display"] for item in expressions),
            "display_math_count": sum(item["display"] for item in expressions),
            "source_math_delimiters_consumed": True,
            "math_locations": [{k: item[k] for k in ("line", "column", "display")}
                               for item in expressions],
            "non_ascii_math_characters": sorted({c for item in expressions for c in item["tex"]
                                                  if not c.isascii()}),
        })
        rendered = render_math(expressions, args.renderer.resolve(), args.node)
        report["math_syntax_check"] = "passed: local KaTeX strict rendering"
        report["katex_version"] = rendered.get("version")
        body = markdown.markdown(
            protected, extensions=["tables", "fenced_code", "attr_list", "sane_lists"],
            output_format="html",
        )
        soup = BeautifulSoup(body, "html.parser")
        for tag in soup.find_all(True):
            for attribute, value in tag.attrs.items():
                if TOKEN_PATTERN.search(str(value)):
                    raise BuildError(f"Math is not supported inside HTML attribute {attribute}.")
        add_heading_ids(soup, expressions)
        front = organize_front_matter(soup)
        title = plain_text(front["title"], expressions)
        latex = make_latex(soup, front, expressions, source, tex_output)
        document = make_html(soup, title, rendered, expressions)
        report.update(validate_html(document, output, {output, tex_output, report_path}))
        if report["mathml_expressions"] != len(expressions):
            raise BuildError("Rendered MathML count does not equal the protected source math count.")
        if report["duplicate_ids"]:
            raise BuildError("Rendered HTML contains duplicate ids.")
        if TOKEN_PATTERN.search(latex):
            raise BuildError("Unresolved math token in LaTeX.")
        report["latex_inline_math_count"] = sum(not item["display"] for item in expressions)
        report["latex_display_math_count"] = sum(item["display"] for item in expressions)
        report["latex_math_preserved_verbatim"] = True
        report["latex_compiled"] = False
        report["latex_sections_follow_source_numbering"] = True
        if report["non_ascii_math_characters"]:
            report["latex_unicode_math_note"] = (
                "Math bodies were preserved verbatim. Check these characters in the separate "
                "Tectonic compilation; build-time KaTeX validation is not a TeX compilation."
            )
        if args.strict_links and report["local_link_errors"]:
            raise BuildError("Local HTML link validation failed; see local_link_errors.")
        output.parent.mkdir(parents=True, exist_ok=True)
        tex_output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(document, encoding="utf-8", newline="\n")
        tex_output.write_text(latex, encoding="utf-8", newline="\n")
        report["html_sha256"] = hashlib.sha256(document.encode("utf-8")).hexdigest()
        report["latex_sha256"] = hashlib.sha256(latex.encode("utf-8")).hexdigest()
        report["status"] = "passed" if not report["local_link_errors"] else "passed_with_link_warnings"
        return report
    except Exception as error:
        report["error"] = f"{type(error).__name__}: {error}"
        if "math_syntax_check" not in report:
            report["math_syntax_check"] = "failed or not reached"
            report["math_syntax_errors"].append(str(error))
        raise
    finally:
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=FOLDER / "PAPER.md")
    parser.add_argument("--html", type=Path, default=FOLDER / "offlinepaper.html")
    parser.add_argument("--tex", type=Path, default=FOLDER / "latex" / "main.tex")
    parser.add_argument("--report", type=Path, default=FOLDER / "build-report.json")
    parser.add_argument("--renderer", type=Path, default=RENDERER)
    parser.add_argument("--node", default="node", help="Node executable for build-time math validation.")
    parser.add_argument("--strict-links", action="store_true", help="Fail on broken local HTML links.")
    args = parser.parse_args()
    try:
        result = build(args)
    except Exception as error:
        print(f"Build failed: {error}\nReport: {args.report}", file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
