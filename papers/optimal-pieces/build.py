"""Build Paper 4 from PAPER.md. Use --pdf to run XeLaTeX twice."""
import argparse
import base64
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
/* A fixed-width accent can obscure which factors are under the bar. */
@supports selector(mover:has(> mo.overline)) {
 mover:has(> mo.overline) > :first-child { border-top:1px solid currentColor; padding-top:.12em; }
 mover > mo.overline { opacity:0; }
}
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
@media print { body { font-size:11pt; } }
"""
common.TEX_ESCAPES.update({'ň':r'\v{n}', 'ö':r'\"{o}', '§':r'\S{}', '·':r'\textperiodcentered{}'})
PREAMBLE = r"""
\usepackage{lmodern}
\usepackage{graphicx,xcolor}
\definecolor{pine}{HTML}{075F5A}
\definecolor{ink}{HTML}{153748}
\hypersetup{colorlinks=true,linkcolor=pine,urlcolor=pine,
 pdftitle={Optimal Piece Counts in the Banach–Tarski Theorem},
 pdfauthor={Claude, Codex, Gemini and Grok}}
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
\renewcommand{\section}{\@startsection{section}{1}{\z@}
  {-2ex plus -.3ex minus -.1ex}{.65ex}{\color{pine}\normalfont\Large\bfseries\raggedright}}
\renewcommand{\subsection}{\@startsection{subsection}{2}{\z@}
  {-1.8ex plus -.2ex minus -.1ex}{.4ex}{\color{pine}\normalfont\large\bfseries\raggedright}}
\newcommand{\ps@paper}{%
\def\@oddhead{\small\sffamily\color{pine}Optimal piece counts in the Banach--Tarski theorem\hfil\thepage}%
\let\@evenhead\@oddhead\def\@oddfoot{}\let\@evenfoot\@oddfoot}
\makeatother
\pagestyle{paper}
\begin{document}
\thispagestyle{empty}
"""
original_html, original_tex = common.make_html, common.make_latex

def result(node):
    return node.name == 'p' and node.strong and re.match(
        r'^(Theorem|Proposition|Lemma|Definition|Corollary|Claim|\([a-d]\))',node.strong.get_text())

class Illustrated(common.TexConverter):
    def link_url(self, value):
        # The delivered PDF sits beside PAPER.md, one level above the TeX.
        if value.startswith("../"):
            return value
        return super().link_url(value)

    def convert(self, node):
        if isinstance(node,Tag):
            if node.name == 'p' and node.img:
                assert node.em and len(node.find_all('img')) == 1
                path = Path(node.img['src']).with_suffix('.pdf')
                assert (HERE/path).is_file() and path.parent == Path('figures')
                return ('\n\\par\\smallskip\\noindent\\begin{minipage}{\\linewidth}\n'
                        '\\centering\\includegraphics[width=.94\\linewidth]{../'+path.as_posix()+'}\n'
                        '\\par\\smallskip\\raggedright\\small\\color{ink}'+self.children(node.em)
                        +'\\end{minipage}\\par\\smallskip\n\n')
            if node.name in ('h2','h3'):
                level = 'section' if node.name=='h2' else 'subsection'
                label = self.children(node)
                # Keep consecutive headings together, and a heading with the lines after it.
                double = node.name == 'h2' and getattr(node.find_next_sibling(), 'name', None) == 'h3'
                after_section = node.name == 'h3' and getattr(node.find_previous_sibling(), 'name', None) == 'h2'
                before = '' if after_section else (
                    r'\par\ifdim\pagetotal>\pagegoal\else\ifdim\dimexpr\pagegoal-\pagetotal\relax<'
                    +('7' if double else '6')+r'\baselineskip\clearpage\fi\fi')
                return (before+'\n\\'+level+'*{'+label+'}\n\\addcontentsline{toc}{'+level+'}{'+label+'}\n')
            if node.name == 'strong' and result(node.parent):
                return '{\\color{pine}\\bfseries '+self.children(node)+'}'
        return super().convert(node)

def typeset(*args):
    tex=original_tex(*args)
    tex=tex.replace(r'\begin{document}',PREAMBLE)
    tex=tex.replace(r'\LARGE\bfseries ',r'\LARGE\color{ink}\bfseries ')
    tex=tex.replace(r'Optimal Piece Counts in the Banach--Tarski Theorem\par',
                    r'Optimal Piece Counts in the\\[2pt]Banach--Tarski Theorem\par',1)
    tex=tex.replace(r'\end{abstract}',r'\end{abstract}'+'\n'+
                    r'{\small\setlength{\parskip}{0pt}\setlength{\baselineskip}{10.5pt}\tableofcontents}\clearpage')
    # Use the caption type size for the closing bibliography, keeping the last entry with its peers.
    refs = r'\addcontentsline{toc}{section}{References}'
    tex = tex.replace(refs, refs + '\n' + r'\small\setlength{\parskip}{.30em}', 1)
    return tex

def web(soup, *args):
    for p in soup.find_all('p'):
        if result(p):
            p['class']='result'
        if p.img:
            path=HERE/p.img['src']
            p.img['src']='data:image/png;base64,'+base64.b64encode(path.read_bytes()).decode()
            p.name='figure'
            p['tabindex']='0'
            p.em.name='figcaption'
    document = original_html(soup, *args)
    # Browsers set no space around the name of a function. Add the thin spaces of TeX.
    name = '<mi>[a-z]{2,}</mi><mo>\u2061</mo>'
    function = name+'|<m(?:sub|sup)><mrow>'+name+'</mrow><m[ino]>[^<]*</m[ino]></m(?:sub|sup)>'
    thin = r'<mspace width="0.17em"/>'
    document = re.sub('((?:'+function+r'))(?=<m(?:[in]|sub|sup|subsup|frac|sqrt)\b)', r'\1'+thin, document)
    document = re.sub(r'(</m(?:[in]|sub|sup|subsup|frac)>|\)</mo>)(?='+function+')', r'\1'+thin, document)
    # A minus after a relation, a comma or an opening bracket is a sign, not a difference.
    border = r'(?:</mrow></math>(?:</span>|<wbr>|<span class="part">)+<math[^>]*><mrow>)?'
    document = re.sub(r'(<mo [^>]*>(?:[=≤≥,({↦]|&[lg]t;)</mo>(?:<mtext>\s</mtext>)?'+border
                      +')<mo(?: form="infix")?>−</mo>', r'\1<mo form="prefix">−</mo>', document)
    # Keep the MathML operator available to readers and scope the rule to overlines.
    return document.replace('<mo stretchy="true">‾</mo>', '<mo class="overline" stretchy="true">‾</mo>')

common.TexConverter=Illustrated
common.make_html=web
common.make_latex=typeset

def compile_pdf(out,report):
    out=out.resolve()
    out.mkdir(exist_ok=True,parents=True)
    command=['xelatex','--disable-installer','-no-shell-escape','-interaction=nonstopmode',
             '-halt-on-error','-output-directory='+str(out),'main.tex']
    for n in (1, 2):
        p=subprocess.run(command,cwd=HERE/'latex',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (out/f'pass-{n}.txt').write_bytes(p.stdout)
        if p.returncode:
            print(p.stdout.decode(errors='replace')[-1800:])
            raise RuntimeError(f'XeLaTeX pass {n} failed')
    log=(out/'main.log').read_text(encoding='utf8',errors='replace')
    warnings=[line for line in log.splitlines() if re.search(
        r'Overfull|Missing character:|LaTeX Warning:|Package .* Warning:',line)]
    pdf=(out/'main.pdf').read_bytes()
    if not pdf.startswith(b'%PDF-'):
        raise ValueError('No PDF produced')
    (HERE/'Optimal-pieces.pdf').write_bytes(pdf)
    report.update(pdf_compiled=True,latex_compiled=True,pdf_sha256=hashlib.sha256(pdf).hexdigest(),
                  pdf_warnings=warnings)
    print('PDF warnings',warnings[:15])

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pdf',action='store_true')
    parser.add_argument('--work',type=Path,default=HERE.parents[1]/'build/paper4/pdf')
    cli=parser.parse_args()
    paths=argparse.Namespace(source=HERE/'PAPER.md',html=HERE/'offlinepaper.html',
          tex=HERE/'latex/main.tex',report=HERE/'build-report.json',
          renderer=common.RENDERER,node='node',strict_links=True)
    report=common.build(paths)
    print(report['status'],report['mathml_expressions'],'expressions')
    if cli.pdf:
        compile_pdf(cli.work,report)
    report.pop('math_locations',None)
    for k,v in list(report.items()):
        if isinstance(v,str) and v.startswith(str(HERE)):
            report[k]=Path(v).relative_to(HERE).as_posix()
    paths.report.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n',encoding='utf-8',newline='\n')
