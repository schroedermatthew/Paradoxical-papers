"""Check the reading editions of Paper 9 against their source and build record."""
from pathlib import Path
import hashlib
import json
import re
import unicodedata

import fitz
from bs4 import BeautifulSoup


HERE = Path(__file__).resolve().parent
RESULT = re.compile(r'^(?:Theorem|Lemma|Proposition|Corollary) (?:[A-H]|\d+)\b')


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def normalize(text):
    return ' '.join(unicodedata.normalize('NFKC', text).split())


def compact(text):
    return normalize(text).replace(' ', '')


def check_edition(folder):
    record = json.loads((folder / 'build-report.json').read_bytes())
    require(record['status'] == 'passed' and record['pdf_compiled']
            and record['latex_passes'] == 2 and not record['pdf_warnings'], 'Incomplete build')
    for name, key in [('PAPER.md', 'source'), ('offlinepaper.html', 'html'),
                      ('latex/main.tex', 'latex'), ('Actions-of-amenable-groups.pdf', 'pdf')]:
        require(digest(folder / name) == record[key + '_sha256'], 'Stale ' + name)
    for name, expected in record['edition_inputs'].items():
        require(digest(folder / name) == expected, 'Changed build input ' + name)
    source = (folder / 'PAPER.md').read_text(encoding='utf8')
    title, authors, edition = (source.splitlines()[i].strip('#* ') for i in (2, 4, 8))
    html = BeautifulSoup((folder / 'offlinepaper.html').read_text(encoding='utf8'), 'html.parser')
    for selector, value in [('title', title), ('h1', title), ('.byline', authors), ('.date', edition)]:
        require(normalize(html.select_one(selector).get_text()) == value, 'HTML ' + selector)
    formulas = html.select('span.tex')
    require(len(formulas) == record['expected_math_count'] == record['mathml_expressions']
            and all(x.find('math') for x in formulas) and not html.select('merror,script,link[rel=stylesheet]'),
            'MathML or offline resources')
    heads = html.select('h2[id],h3[id]')
    links = html.select('.paper-contents a')
    require([a['href'] for a in links] == ['#' + h['id'] for h in heads], 'HTML contents')
    for a in html.select('a[href^="#"]'):
        require(html.find(id=a['href'][1:]), 'Missing HTML target ' + a['href'])
    labels = [m.group() for text in source.splitlines() if text.startswith('**')
              for m in [RESULT.match(text[2:])] if m]
    require([s.split()[-1] for s in labels] == list('ABCDEFGH') + list(map(str, range(1, 35))),
            'Result sequence')
    rendered = [m.group() for strong in html.select('p > strong:first-child')
                for m in [RESULT.match(strong.get_text())] if m]
    require(rendered == labels, 'HTML result sequence')
    body, refs = source.split('## References\n')
    keys = re.findall(r'^\*\*\[([^]]+)\]', refs, re.M)
    require(len(set(keys)) == len(keys) and set(keys) == set(re.findall(r'\[([A-Z]\w*\d\d)[,\]]', body)),
            'Bibliography keys')
    with fitz.open(folder / 'Actions-of-amenable-groups.pdf') as pdf:
        pages = [normalize(page.get_text()) for page in pdf]
        for field, value in [('title', title), ('author', authors)]:
            require(pdf.metadata[field] == value and value in pages[0], 'PDF ' + field)
        require(edition in pages[0], 'PDF edition')
        for i, page in enumerate(pages, 1):
            # The last page holds the end of the bibliography and may be shorter.
            require(len(page) > (1500 if i < len(pages) else 500) and '\ufffd' not in page,
                    'Short page or unreadable character ' + str(i))
            if i > 1:
                require(page.startswith(title.capitalize() + ' ' + str(i) + ' '), 'Header ' + str(i))
        outline = pdf.get_toc()
        names = record['heading_ids']
        require([(level, compact(label)) for level, label, _ in outline] ==
                [(int(h.name[1]) - 1, compact(names[h['id']])) for h in heads if h['id'] != 'abstract'],
                'PDF outline')
        for _, label, page in outline:
            require(1 <= page <= len(pages) and compact(label) in compact(pages[page - 1]),
                    'Bookmark target ' + label)
        chapters = [(label, page) for level, label, page in outline if level == 1]
        contents = ''.join(label + str(page) for label, page in chapters)
        require(compact(pages[0]).endswith('Contents' + compact(contents)), 'Printed contents')
        require([a['page'] + 1 for a in pdf[0].get_links()] == [page for _, page in chapters],
                'Contents destinations')
        urls = {a['href'] for a in html.select('a[href^="https://"]')}
        require(urls == {a['uri'] for page in pdf for a in page.get_links() if 'uri' in a},
                'PDF and HTML external URLs')
        text = compact(' '.join(pages[1:]))
        for value in labels + ['[' + key + ']' for key in keys]:
            require(compact(value) in text, 'Missing PDF text ' + value)
        print(f'{len(pages)} pages, {len(outline)} bookmarks, {len(chapters)} printed contents links, '
              f'{len(links)} HTML contents links.')
        print(f'{len(formulas)} formulas, {len(labels)} result labels, {len(keys)} bibliography keys, '
              f'{len(urls)} matching external URLs.')


if __name__ == '__main__':
    check_edition(HERE)
