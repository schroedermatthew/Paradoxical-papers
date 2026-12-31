"""Build the matching spectra paper from PAPER.md. Use --pdf to run XeLaTeX twice."""
import argparse
import base64
import hashlib
import json
from html import escape
from pathlib import Path
import re
import subprocess
import sys
from bs4 import Tag

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / 'renderer'))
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
figure { margin:1.65rem 0; padding:.75rem 0; break-inside:avoid; border-block:1px solid #c3d9d6; }
img { display:block; width:100%; max-width:42rem; margin:auto; }
figcaption { display:block; line-height:1.42; font-size:.92em; color:#284d58; margin:.65rem 0 .2rem; }
p.result { padding-left:1em; border-left:.18rem solid #00726a; margin-top:1.3em; }
.result strong:first-child { color:#065f5b }
table {display:block; width:100%; overflow:auto;}
td,th {padding:.42em .6em; text-align:left;}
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
 figure { overflow-x:auto; }
 figure:focus img { width:630px; }
 figure:focus figcaption { position:sticky; left:0; }
 figure:focus-visible { outline:2px solid #075f5a; }
 figure:not(:focus)::after { content:"Tap the diagram to enlarge"; display:block; color:#075f5a;
    font: .78rem/1.4 system-ui, sans-serif; margin-top:.6em; }
}
@media(max-width:360px) { .eq:has(mtable) { font-size:.91em; } }
@media(max-width:340px) { .eq:has(.eqno) { margin-inline:-.45em; max-width:none; font-size:.9em; }
 .eqno { margin-left:.5em; } }
@media print { body { font-size:11pt; } }
"""
common.TEX_ESCAPES.update({'ň':r'\v{n}', 'ö':r'\"{o}', '§':r'\S{}', '·':r'\textperiodcentered{}'})
PREAMBLE = r"""
\usepackage{lmodern}
\usepackage{graphicx,xcolor}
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
\renewcommand*\l@section[2]{\par\noindent{\bfseries #1\hfill #2}\par\vspace{.67em}}
\renewcommand{\section}{\@startsection{section}{1}{\z@}
  {-2ex plus -.3ex minus -.1ex}{.65ex}{\color{pine}\normalfont\Large\bfseries\raggedright}}
\renewcommand{\subsection}{\@startsection{subsection}{2}{\z@}
  {-1.8ex plus -.2ex minus -.1ex}{.4ex}{\color{pine}\normalfont\large\bfseries\raggedright}}
\newcommand{\ps@paper}{%
\def\@oddhead{\small\sffamily\color{pine}Matching spectra with an invariant probability\hfil\thepage}%
\let\@evenhead\@oddhead\def\@oddfoot{}\let\@evenfoot\@oddfoot}
\makeatother
\newcommand{\headingroom}{\par\penalty0\relax\ifdim\dimexpr\pagegoal-\pagetotal\relax<9\baselineskip\newpage\fi}
\pagestyle{paper}
\begin{document}
\thispagestyle{empty}
"""
original_html, original_tex = common.make_html, common.make_latex


def result(node):
    return node.name == 'p' and node.strong and re.match(
        r'^(Theorem|Proposition|Lemma|Definition|Corollary|Claim|\([a-e]\))',
        node.strong.get_text())


def figure_path(paragraph, suffix):
    if len(paragraph.find_all('img')) != 1 or not paragraph.em:
        raise common.BuildError("Each figure needs one image and an italic caption.")
    source = Path(paragraph.img['src'])
    if source.parent != Path('figures') or source.suffix != '.png':
        raise common.BuildError(f"Expected a PNG in figures/ for {source}")
    path = source.with_suffix(suffix)
    if not (HERE / path).is_file():
        raise common.BuildError(f"Missing figure {path}")
    return path


class Illustrated(common.TexConverter):
    def link_url(self, value):
        # The delivered PDF sits beside PAPER.md, one level above the TeX.
        if not value.startswith(('/', '#')) and ':' not in value:
            return value
        return super().link_url(value)

    def convert(self, node):
        if isinstance(node, Tag):
            if node.name == 'table' and node.th and node.th.get_text(strip=True) == 'set':
                # The first column of the §7.2 table lists up to four sets.
                table = super().convert(node).replace(
                    r'p{0.3133\linewidth}' * 3,
                    r'p{.49\linewidth}p{.25\linewidth}p{.20\linewidth}', 1)
                return table.replace(r'\small', r'\small\renewcommand{\arraystretch}{1.5}', 1)
            if node.name == 'p' and node.img:
                path = figure_path(node, '.pdf')
                return ('\n\\par\\smallskip\\noindent\\begin{minipage}{\\linewidth}\n'
                        '\\centering\\includegraphics[width=.96\\linewidth]{../'
                        + path.as_posix() + '}\n'
                        '\\par\\smallskip\\raggedright\\small\\color{ink}'
                        + self.children(node.em) + '\\end{minipage}\\par\\smallskip\n\n')
            if node.name == 'strong' and result(node.parent):
                return '{\\leavevmode\\color{pine}\\bfseries ' + self.children(node) + '}'
        return super().convert(node)


def typeset(soup, front, expressions, source, output):
    tex = original_tex(soup, front, expressions, source, output)
    title = common.plain_text(front["title"], expressions)
    authors = common.plain_text(front["metadata"][0], expressions)
    preamble = PREAMBLE.replace("@TITLE@", common.escape_tex(title)).replace(
        "@AUTHORS@", common.escape_tex(authors))
    # Preserve paragraph continuity so a display stays with the sentence introducing it.
    tex = re.sub(r'\n{2,}(?=\\\[\n)', '\n', tex)
    tex = re.sub(r'\\\]\n{2,}(?=[a-z])', lambda m: '\\]\n', tex)
    # Keep the final qualifying phrase on its own line in the printed title.
    label = common.escape_tex(title)
    if title.endswith(' with an Invariant Probability'):
        printed = label.replace(' with an Invariant Probability',
                                r'\\with an Invariant Probability')
        tex = tex.replace(label, printed, 1)
    tex = tex.replace(r'\begin{document}', preamble)
    tex = tex.replace(r'\LARGE\bfseries ', r'\LARGE\color{ink}\bfseries ')
    # The link target between two headings in a row would allow a page break there.
    heading = r'\\hypertarget\{[^\n]*\n\\(?:sub)*section\*[^\n]*\n\\addcontentsline[^\n]*\n\n*'
    tex = re.sub(r'(?m)^(?:' + heading + r'){2,}', lambda m: '\\headingroom\n' + m[0], tex)
    return tex.replace(r'\end{abstract}', r'\end{abstract}' + '\n' +
                       r'{\small\setlength{\parskip}{0pt}\setlength{\baselineskip}{10pt}'
                       r'\tableofcontents}\clearpage')


def web(soup, *args):
    for paragraph in soup.find_all('p'):
        if result(paragraph):
            paragraph['class'] = 'result'
        if paragraph.img:
            path = HERE / figure_path(paragraph, '.png')
            data = base64.b64encode(path.read_bytes()).decode('ascii')
            paragraph.img['src'] = 'data:image/png;base64,' + data
            paragraph.name = 'figure'
            paragraph['tabindex'] = '0'
            paragraph.em.name = 'figcaption'
    html = original_html(soup, *args)
    # The shared builder adds navigation only to long documents.
    if '<details class="paper-contents">' not in html:
        items = []
        for heading in soup.select("h2,h3"):
            cls = ' class="sub"' if heading.name == 'h3' else ''
            items.append(f'<a{cls} href="#{escape(heading["id"])}">{escape(heading.get_text())}</a>')
        nav = ('<details class="paper-contents"><summary>Contents</summary>'
               '<nav aria-label="Contents">' + ''.join(items) + '</nav></details>')
        html = html.replace('</header>', '</header>' + nav, 1)
    return html


common.TexConverter = Illustrated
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
        r'Overfull|Missing character:|LaTeX Warning:|Package .* Warning:', line)]
    pdf = (out / 'main.pdf').read_bytes()
    if not pdf.startswith(b'%PDF-'):
        raise ValueError('No PDF produced')
    (HERE / 'Invariant-matchings.pdf').write_bytes(pdf)
    report.update(pdf_compiled=True, latex_compiled=True,
                  pdf_sha256=hashlib.sha256(pdf).hexdigest(), pdf_warnings=warnings)
    print('PDF warnings', warnings[:15])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pdf', action='store_true')
    parser.add_argument('--work', type=Path,
                        default=HERE.parents[1]/'build/invariant-matchings/pdf')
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
    report.pop('math_locations', None)
    report['edition_inputs'] = {
        path.relative_to(HERE).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in [HERE/'build.py', *sorted((HERE/'figures').glob('*.pdf')),
                     *sorted((HERE/'figures').glob('*.png'))]
    }
    for key, value in list(report.items()):
        if isinstance(value, str) and value.startswith(str(HERE)):
            report[key] = Path(value).relative_to(HERE).as_posix()
    paths.report.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n',
                            encoding='utf-8', newline='\n')
