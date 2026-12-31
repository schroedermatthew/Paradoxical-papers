"""Build Paper 9 from PAPER.md. Use --pdf to run XeLaTeX twice."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from bs4 import Tag

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / 'clopen-matchings'))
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
\setlength{\emergencystretch}{3em}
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
\def\@oddhead{\small\sffamily\color{pine}Comparison and orbit equivalence for actions of amenable groups\hfil\thepage}%
\let\@evenhead\@oddhead\def\@oddfoot{}\let\@evenfoot\@oddfoot}
\makeatother
\pagestyle{paper}
\newcommand{\headingroom}{\par\penalty0\relax\ifdim\dimexpr\pagegoal-\pagetotal\relax<6\baselineskip\newpage\fi}
\begin{document}
\thispagestyle{empty}
"""
original_html, original_tex = common.make_html, common.make_latex


def result(node):
    return node.name == 'p' and node.strong and re.match(
        r'^(Theorem|Proposition|Lemma|Definition|Corollary|Claim|\([a-z]\))',
        node.strong.get_text())


class PaperTex(common.TexConverter):
    def convert(self, node):
        if isinstance(node, Tag) and node.name == 'strong' and result(node.parent):
            return '{\\color{pine}\\bfseries ' + self.children(node) + '}'
        return super().convert(node)


def bookmark(match):
    # Give the PDF outline a text label. Printed titles keep the source formula.
    names = {r'\(n=2\)': 'n=2', r'\(n\)': 'n', r'\(E_0\)': 'E0'}
    return re.sub(r'\\\(.*?\\\)', lambda m: r'\texorpdfstring{' + m[0] + '}{'
                  + names[m[0]] + '}', match[0])


def typeset(soup, front, expressions, source, output):
    tex = original_tex(soup, front, expressions, source, output)
    title = common.plain_text(front["title"], expressions)
    authors = common.plain_text(front["metadata"][0], expressions)
    preamble = PREAMBLE.replace("@TITLE@", common.escape_tex(title)).replace(
        "@AUTHORS@", common.escape_tex(authors))
    tex = re.sub(r'(?m)^\\addcontentsline.*$', bookmark, tex)
    # Preserve paragraph continuity so a display stays with the sentence introducing it.
    tex = re.sub(r'\n{2,}(?=\\\[\n)', '\n', tex)
    tex = re.sub(r'\\\]\n{2,}(?=[a-z])', lambda m: '\\]\n', tex)
    # Keep section numbers and proof endings with the preceding text.
    tex = re.sub(r'\b(Sections?) (?=\d)', r'\1~', tex)
    tex = re.sub(r' ([a-z]{10,}\.) (?=\\\(\\square\\\))', r' \\mbox{\1} ', tex)
    tex = tex.replace(r' \(\square\)', r'\nobreak\hskip.4em plus 1fill\relax\(\square\)')
    tex = tex.replace(r'\begin{document}', preamble)
    tex = tex.replace(r'\hypertarget{11-open-questions}', '\\clearpage\n' + r'\hypertarget{11-open-questions}')
    tex = re.sub(r'(?m)^(?=\\hypertarget\{\d)', lambda _: '\\headingroom\n', tex)
    tex = tex.replace(r'\LARGE\bfseries ', r'\LARGE\color{ink}\bfseries ')
    return tex.replace(r'\end{abstract}', r'\end{abstract}' + '\n' +
                       r'{\small\setlength{\parskip}{0pt}\setlength{\baselineskip}{10pt}'
                       r'\tableofcontents}\clearpage')


def web(soup, *args):
    for paragraph in soup.find_all('p'):
        if result(paragraph):
            paragraph['class'] = 'result'
    return original_html(soup, *args)


common.TexConverter = PaperTex
common.make_html = web
common.make_latex = typeset


def compile_pdf(out, report):
    out = out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    command = ['xelatex', '--disable-installer', '-no-shell-escape', '-interaction=nonstopmode',
               '-halt-on-error', '-output-directory=' + str(out), 'main.tex']
    for n in (1, 2):
        process = subprocess.run(command, cwd=HERE/'latex', stdout=subprocess.PIPE,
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
    (HERE / 'Actions-of-amenable-groups.pdf').write_bytes(pdf)
    report.update(pdf_compiled=True, latex_compiled=True,
                  pdf_sha256=hashlib.sha256(pdf).hexdigest(), pdf_warnings=warnings, latex_passes=2,
                  pdf_output="Actions-of-amenable-groups.pdf")
    print('PDF warnings', warnings[:15])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pdf', action='store_true')
    parser.add_argument('--work', type=Path,
                        default=HERE.parents[1]/'build/amenable-actions-pdf')
    cli = parser.parse_args()
    paths = argparse.Namespace(
        source=HERE/'PAPER.md', html=HERE/'offlinepaper.html',
        tex=HERE/'latex/main.tex', report=HERE/'build-report.json',
        renderer=common.RENDERER,
        node='node', strict_links=True)
    report = common.build(paths)
    print(report['status'], report['mathml_expressions'], 'expressions')
    if cli.pdf:
        compile_pdf(cli.work, report)
    report['edition_inputs'] = {
        'build.py': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        '../clopen-matchings/build_paper.py': hashlib.sha256(Path(common.__file__).read_bytes()).hexdigest(),
    }
    for key, value in list(report.items()):
        if isinstance(value, str) and value.startswith(str(HERE)):
            report[key] = Path(value).relative_to(HERE).as_posix()
    paths.report.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n',
                            encoding='utf-8', newline='\n')
