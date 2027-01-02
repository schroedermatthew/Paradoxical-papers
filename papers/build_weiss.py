"""Build the Weiss working papers with the shared renderer and XeLaTeX."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from bs4 import Tag

BASE = Path(__file__).resolve().parent
EDITIONS = {
    'lamplighter-queries': ('Lamplighter-queries.pdf', 'Lamplighter heights and adaptive queries'),
    'lamplighter-dimension': ('Lamplighter-dimension.pdf', 'Dimension growth and majority clocks'),
    'lamplighter-exceptional-sets': ('Exceptional-sets.pdf', 'Exceptional sets on the p-adic integers'),
    'random-finite-partitions': ('Random-partitions.pdf', 'Random increasing partitions of Borel graphs'),
    'finite-deadlines': ('Finite-deadlines.pdf', 'Finite deadlines and Borel dimension'),
    'sparse-errors': ('Sparse-errors.pdf', 'Sparse errors in amenable actions'),
    'padic-separation': ('Polynomial-separation.pdf', 'Polynomial values over the p-adic integers'),
    'cocycle-speed': ('Cocycle-speed.pdf', 'Lamp rank and mean height'),
    'occasional-bounds': ('Occasional-bounds.pdf', 'Increasing unions and Borel non-domination'),
    'invariant-sampling': ('Invariant-sampling.pdf', 'Random averaging and smoothness'),
    'locally-finite-series': ('Locally-finite-series.pdf', 'Locally finite kernels and Borel actions'),
    'subexponential-ranks': ('Subexponential-ranks.pdf', 'Subexponential branching and Borel ranks'),
    'solvable-by-locally-polycyclic': ('Solvable-by-locally-polycyclic.pdf',
                                       'Solvable by locally polycyclic groups'),
    'amenable-toasts': ('Borel-toasts.pdf', 'Borel toasts for amenable actions and graphs'),
}

sys.dont_write_bytecode = True
sys.path.insert(0, str(BASE / 'renderer'))
import build_paper as common

common.CSS += """
html, main { background: #fff; }
body { font: 18px/1.62 Georgia,serif; color: #172b38; }
article { max-width: 44rem; margin: auto; }
h1,h2,h3,.byline { text-wrap:balance; }
h1 { font-size:clamp(1.65rem,4vw,2.35rem); line-height:1.16; color:#123444 }
.date, .motto { color:#515e64; }
h2, h3, .paper-contents summary, a { color:#065f5b; }
h2 { font-size:1.55rem; margin:2.2em 0 .75em; }
h3 { font-size:1.2rem; margin:1.7em 0 .65em; }
.abstract { font-size:1em; line-height:1.56; margin:2rem 0; }
.abstract > h2 { text-align:left; font-size:1.15em; }
.abstract p { margin:.8em 0; }
p.result { padding-left:1em; border-left:.18rem solid #00726a; margin-top:1.3em; }
.result strong:first-child { color:#065f5b }
p,li { overflow-wrap:break-word; }
.eq { max-width:100%; overflow-x:auto; overflow-y:hidden; }
.tex.part { vertical-align:baseline; overflow:visible; }
.eq { padding-block:.35em; }
.tex { scrollbar-width:thin; }
@media(max-width:500px) {
 body { font-size:17px; }
 h2 { font-size:1.3rem; }
 .paper-contents nav { columns:1; }
 p.result { padding-left:.6em; }
}
@media(max-width:340px) { .eq:has(.eqno) { margin-inline:-.45em; max-width:none; font-size:.9em; }
 .eqno { margin-left:.5em; } }
@media print { body { font-size:11pt; } }
"""
common.TEX_ESCAPES.update({'ň':r'\v{n}', 'ö':r'\"{o}', '§':r'\S{}', '·':r'\textperiodcentered{}'})
PREAMBLE = r"""
\usepackage{lmodern}
\usepackage{xcolor}
\definecolor{pine}{HTML}{075F5A}
\definecolor{ink}{HTML}{153748}
\hypersetup{colorlinks=true,linkcolor=pine,urlcolor=pine,
 pdftitle={@TITLE@},
 pdfauthor={@AUTHORS@}}
\setlength{\parskip}{.44em plus .07em minus .05em}
\setlength{\emergencystretch}{4em}
\setlength{\headheight}{15pt}
\setlength{\headsep}{16pt}
\setcounter{tocdepth}{1}
\hypersetup{bookmarksdepth=2}
\widowpenalty=8000
\clubpenalty=8000
\displaywidowpenalty=8000
\raggedbottom
\makeatletter
\renewcommand*\l@section[2]{\par\noindent{\bfseries #1\hfill #2}\par}
\renewcommand{\section}{\@startsection{section}{1}{\z@}
  {-2ex plus -.3ex minus -.1ex}{.65ex}{\color{pine}\normalfont\Large\bfseries\raggedright}}
\renewcommand{\subsection}{\@startsection{subsection}{2}{\z@}
  {-1.8ex plus -.2ex minus -.1ex}{.4ex}{\color{pine}\normalfont\large\bfseries\raggedright}}
\newcommand{\ps@paper}{%
\def\@oddhead{\small\sffamily\color{pine}@SHORT@\hfil\thepage}%
\let\@evenhead\@oddhead\def\@oddfoot{}\let\@evenfoot\@oddfoot}
\makeatother
\pagestyle{paper}
\begin{document}
\thispagestyle{empty}
"""
original_html, original_tex = common.make_html, common.make_latex


def result(node):
    return node.name == 'p' and node.strong and re.match(
        r'^(Theorem|Proposition|Lemma|Definition|Corollary|Claim|Example|\([a-z]\))',
        node.strong.get_text())


class PaperTex(common.TexConverter):
    def convert(self, node):
        if isinstance(node, Tag) and node.name == 'strong' and result(node.parent):
            return '{\\leavevmode\\color{pine}\\bfseries ' + self.children(node) + '}'
        return super().convert(node)


def typeset(soup, front, expressions, source, output):
    paper, short = EDITIONS[source.parent.name]
    tex = original_tex(soup, front, expressions, source, source.parent / paper)
    title = common.plain_text(front["title"], expressions)
    authors = common.plain_text(front["metadata"][0], expressions)
    preamble = PREAMBLE.replace("@SHORT@", short).replace("@TITLE@", common.escape_tex(title)).replace(
        "@AUTHORS@", common.escape_tex(authors))
    # Preserve paragraph continuity so a display stays with the sentence introducing it.
    tex = re.sub(r'\n{2,}(?=\\\[\n)', '\n', tex)
    tex = re.sub(r'\\\]\n{2,}(?=[a-z])', lambda m: '\\]\n', tex)
    tex = tex.replace(r'\begin{document}', preamble)
    tex = tex.replace(r'\LARGE\bfseries ', r'\LARGE\color{ink}\bfseries ')
    tex = tex.replace(r'\usepackage[T1]{fontenc}',r'\usepackage{fontspec}')
    tex = tex.replace(r'\usepackage{lmodern}',r'\setmainfont{Latin Modern Roman}')
    tex = tex.replace(r'\usepackage{hyperref}', r'\usepackage{mathtools}'+'\n'+r'\usepackage{hyperref}')
    return tex


def web(soup, *args):
    for paragraph in soup.find_all('p'):
        if result(paragraph):
            paragraph['class'] = 'result'
    return original_html(soup, *args)


common.TexConverter = PaperTex
common.make_html = web
common.make_latex = typeset


def compile_pdf(folder, out, report):
    filename = EDITIONS[folder.name][0]
    out = out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    command = ['xelatex', '--disable-installer', '-no-shell-escape', '-interaction=nonstopmode',
               '-halt-on-error', '-output-directory=' + str(out), 'main.tex']
    for n in (1, 2):
        process = subprocess.run(command, cwd=folder/'latex', stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
        (out / f'pass-{n}.txt').write_bytes(process.stdout)
        if process.returncode:
            print(process.stdout.decode(errors='replace')[-1800:])
            raise RuntimeError(f'XeLaTeX pass {n} failed')
    log = (out / 'main.log').read_text(encoding='utf8', errors='replace')
    warnings = [line for line in log.splitlines() if re.search(
        r'Overfull|Underfull|Missing character:|LaTeX Warning:|Package .* Warning:', line)]
    pdf = (out / 'main.pdf').read_bytes()
    if not pdf.startswith(b'%PDF-'):
        raise ValueError('No PDF produced')
    if warnings:
        raise common.BuildError("XeLaTeX diagnostics: " + str(warnings))
    (folder / filename).write_bytes(pdf)
    report.update(pdf_compiled=True, latex_compiled=True,
                  pdf_sha256=hashlib.sha256(pdf).hexdigest(), pdf_warnings=warnings, latex_passes=2,
                  pdf_output=filename)
    print('PDF warnings', warnings[:15])


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs(folder):
    return {k: digest(folder / k) for k in (
        '../build_weiss.py', '../renderer/build_paper.py',
        '../renderer/wrap_math.py',
        '../renderer/render_math.cjs')}


def verify(folder):
    import pymupdf
    from bs4 import BeautifulSoup
    meta = json.loads((folder/'build-report.json').read_text(encoding='utf-8'))
    files = {'source': 'PAPER.md', 'html': 'offlinepaper.html', 'latex': 'latex/main.tex',
             'pdf': EDITIONS[folder.name][0]}
    for kind, file in files.items():
        if digest(folder/file) != meta[kind + '_sha256']:
            raise ValueError(f'Stale file: {folder.name}/{file}')
    if inputs(folder) != meta['edition_inputs']:
        raise ValueError('Renderer changed since build')
    if (meta['status'] != 'passed' or meta['latex_passes'] != 2 or meta['pdf_warnings']
            or not meta['pdf_compiled'] or meta['local_link_errors']):
        raise ValueError('Incomplete build')
    text = (folder/'PAPER.md').read_text(encoding='utf-8')
    _, formulas = common.protect_math(text)
    title = re.search(r'^# (.+)$', text, re.M)[1]
    rendered = (folder/'offlinepaper.html').read_text(encoding='utf-8')
    doc = BeautifulSoup(rendered, 'html.parser')
    if doc.h1.get_text(strip=True) != title or doc.find_all(['script','iframe']) or doc.select('[src]'):
        raise ValueError('Unexpected title or external HTML dependency')
    checks = common.validate_html(rendered, folder/'offlinepaper.html', set())
    if checks['local_link_errors'] or checks['duplicate_ids'] or checks['mathml_expressions'] != len(formulas):
        raise ValueError('Markup check failed')
    with pymupdf.open(folder/files['pdf']) as pdf:
        pages = [p.get_text() for p in pdf]
        headings = [h.get_text(' ', strip=True) for h in doc.select('h2') if h.get_text(strip=True) != 'Abstract']

        def compact(s):
            return re.sub(r'[^a-z0-9]', '', s.lower())

        if compact(title) not in compact(pages[0]) or len(pages) < 2 or any(len(t.strip()) < 70 for t in pages):
            raise ValueError('PDF title, length or empty page')
        outline = pdf.get_toc()
        if ([compact(t) for level,t,_ in outline if level == 1] != list(map(compact,headings))
                or any(not 1 <= page <= len(pdf) for _,_,page in outline)):
            raise ValueError(f'Bad outline: {outline}')
        print(folder.name, 'PASS', len(pages), 'pages,', len(formulas), 'formulas,',
              len(outline), 'bookmarks,', len(doc.select('a')), 'links')


def make(folder):
    paths = argparse.Namespace(source=folder/'PAPER.md', html=folder/'offlinepaper.html',
        tex=folder/'latex/main.tex', report=folder/'build-report.json',
        renderer=common.RENDERER, node='node', strict_links=True)
    report = common.build(paths)
    compile_pdf(folder, BASE.parent/'build/lamplighter-papers'/folder.name, report)
    report['edition_inputs'] = inputs(folder)
    for key, value in list(report.items()):
        if isinstance(value, str) and value.startswith(str(folder)):
            report[key] = Path(value).relative_to(folder).as_posix()
    paths.report.write_text(json.dumps(report, indent=2, ensure_ascii=False)+'\n',
                            encoding='utf-8', newline='\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Verify existing editions only')
    parser.add_argument('papers', nargs='*', help='Directory names. The default is all working papers.')
    args = parser.parse_args()
    for key in args.papers or list(EDITIONS):
        if key not in EDITIONS:
            parser.error('Unknown paper '+key)
        if not args.check:
            make(BASE/key)
        verify(BASE/key)
