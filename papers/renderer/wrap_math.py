"""Shared by the page builders in this folder: formulas that wrap.

Browsers do not wrap MathML, so a long formula runs off a narrow screen.
wrap_formula() cuts each KaTeX formula into parts at gaps, commas, relations
and plus or minus signs. A formula stays on one line when it fits, and
otherwise breaks between parts, outermost first.

A builder calls read_formula() for each formula in the source, sends the list
to render_math.cjs, and passes the result to place_formulas(). STYLE belongs
in the page's style sheet.

A builder in another language runs this file and exchanges JSON with it:
{"split": [{"source": "x=1", "display": false}]} returns formulas for KaTeX.
Each split item has a string source and a boolean display flag. The returned
formulas are sent back with matching MathML and punctuation string arrays:
{"formulas": [...], "mathml": [...], "punctuation": [...]} returns the HTML.
All three arrays must have equal lengths. Invalid requests fail with no JSON
output, a nonzero exit status and an explanatory message on stderr.
"""
from html import escape
import json
import re
import sys

from lxml import etree


STYLE = '''.eq { display:block; overflow-x:auto; overflow-y:hidden; padding:8px 3px; margin:8px 0; text-align:center; }
.boxed { display:inline-block; max-width:100%; padding:6px 14px; border:1px solid #6f8577; }
.eqno { display:inline-block; margin-left:1.6em; }
.part { display:inline-block; max-width:100%; }
.eq > .part, .boxed > .part { margin:3px 0; }
.gap { word-spacing:1.5em; }
'''

RELATIONS = set('=≠<>≤≥≈≡∼≃≅∈∉∋⊂⊆⊃⊇→↦⟼⟶⟷⇒⟹⟺')
BINARY = set('+−±⊗⊕∪∩⊔∖⋊')
SCRIPTS = {'msub', 'msup', 'msubsup', 'munder', 'mover', 'munderover'}
OPEN, CLOSE, BARS = set('([{⌈⌊'), set(')]}⌉⌋'), set('|∣∥‖')
# Chrome and Edge ignore mathvariant, so script, blackboard and similar letters
# are written as their own Unicode characters. The exceptions predate the block.
# Each style lists where its capitals, small letters and digits start.
LETTERS = {
    'script': (0x1D49C, None, None),
    'double-struck': (0x1D538, 0x1D552, 0x1D7D8),
    'fraktur': (0x1D504, 0x1D51E, None),
    'sans-serif': (0x1D5A0, 0x1D5BA, 0x1D7E2),
    'bold': (0x1D400, 0x1D41A, 0x1D7CE),
}
LETTER_EXCEPTIONS = {
    'script': dict(zip('BEFHILMR', 'ℬℰℱℋℐℒℳℛ')),
    'double-struck': dict(zip('CHNPQRZ', 'ℂℍℕℙℚℝℤ')),
    'fraktur': dict(zip('CHIRZ', 'ℭℌℑℜℨ')),
}
# Break outermost first: wide gaps, commas, relations, signs; then inside brackets.
LEVELS = [('gap', 0), ('comma', 0), ('relation', 0), ('binary', 0),
          ('comma', 1), ('relation', 1), ('binary', 1), ('relation', 2), ('binary', 2)]


def split_tag(tex):
    """Return (formula, equation number, boxed) for one display formula."""
    number = re.search(r'\\tag\{([^{}]*)\}', tex)
    tex = re.sub(r'\\tag\{[^{}]*\}', '', tex).strip()
    boxed = False
    if tex.startswith(r'\boxed{') and tex.endswith('}'):
        depth = 0
        for position, character in enumerate(tex):
            depth += {'{': 1, '}': -1}.get(character, 0)
            if depth == 0 and character == '}':
                break
        if position == len(tex) - 1:
            tex, boxed = tex[len(r'\boxed{'):-1], True
    return tex, number.group(1) if number else None, boxed


def break_points(items):
    """Label the places where a new part may start, with their bracket depth."""
    def symbol(item):
        base = item[0] if item.tag in ('msup', 'msub', 'msubsup') and len(item) else item
        return (base.text or '').strip() if base.tag in ('mo', 'mi') else ''

    symbols, stack, points = [symbol(item) for item in items], [], {}
    for index, (item, text) in enumerate(zip(items, symbols)):
        depth, before = len(stack), items[index - 1] if index else None
        if item.tag == 'mspace' and float(item.get('width', '0em')[:-2]) >= 1:
            points[index] = ('gap', depth)
        elif index and item.tag == 'mo' and text in RELATIONS:
            points[index] = ('relation', depth)
        elif index and item.tag == 'mo' and text in BINARY and (
                before.tag != 'mo' or symbols[index - 1] in CLOSE | {'⟩'} | BARS):
            points[index] = ('binary', depth)
        elif index and symbols[index - 1] == ',' and item.tag != 'mspace':
            points[index] = ('comma', depth)
        if text in OPEN or text == '⟨':
            stack.append(text)
        elif text in CLOSE or text == '⟩':
            if stack:
                stack.pop()
        elif text in BARS:
            following = next((t for t in symbols[index + 1:] if t in BARS or t in ('⟨', '⟩')), '')
            if stack and stack[-1] == '⟨' and text in '|∣':
                if following != '⟩':
                    stack.pop()
            elif stack and stack[-1] == text:
                stack.pop()
            else:
                stack.append(text)
    return points


def plain_letter(node):
    """Replace a mathvariant attribute by the matching Unicode character."""
    style, letter = node.get('mathvariant'), node.text or ''
    if style not in LETTERS or not re.fullmatch('[A-Za-z0-9]', letter):
        return
    kind = 0 if letter.isupper() else 1 if letter.islower() else 2
    start = LETTERS[style][kind]
    special = LETTER_EXCEPTIONS.get(style, {}).get(letter)
    if special or start:
        node.text = special or chr(start + ord(letter) - ord('Aa0'[kind]))
        node.set('mathvariant', 'normal')


def wrap_formula(mathml, display):
    """Cut one KaTeX formula into MathML parts that a browser can wrap."""
    row = etree.fromstring(mathml).find('.//{*}semantics')[0]
    for node in list(row.iter()):
        node.tag = etree.QName(node).localname
        plain_letter(node)
        # KaTeX adds an invisible mark after a name like max. As a child of a
        # subscript it is invalid, and browsers then misplace the subscript.
        if node.text == '\u2061' and node.getparent().tag in SCRIPTS:
            node.getparent().remove(node)
    items = list(row) if row.tag == 'mrow' else [row]
    points = break_points(items)
    attributes = ' displaystyle="true"' if display else ''
    if not items:
        return f'<math{attributes}></math>'

    def build(start, stop, level):
        while level < len(LEVELS):
            cuts = [i for i in range(start + 1, stop) if points.get(i) == LEVELS[level]]
            if cuts:
                break
            level += 1
        else:
            if items[start].tag == 'mo' and start in points:
                items[start].set('form', 'infix')
            inner = ''.join(etree.tostring(item, encoding='unicode', with_tail=False)
                            for item in items[start:stop])
            inner = inner.replace(' xmlns="http://www.w3.org/1998/Math/MathML"', '')
            return f'<math{attributes}><mrow>{inner}</mrow></math>'
        pieces, bounds = '', [start, *cuts, stop]
        for left, right in zip(bounds, bounds[1:]):
            if points.get(left) == ('gap', 0) and items[left].tag == 'mspace' and left > start:
                pieces += '<span class="gap"> </span>'
                left += 1
            elif pieces:
                pieces += '<wbr>'
            if left < right:
                pieces += f'<span class="part">{build(left, right, level + 1)}</span>'
        return pieces

    return build(0, len(items), 0)


def formula_html(expression, mathml, punctuation=''):
    """Build one formula; punctuation after an inline formula stays with it."""
    body = wrap_formula(mathml, expression['display'])
    source = escape(expression['source'].strip(), quote=True)
    if not expression['display']:
        return f'<span class="tex part" data-tex="{source}">{body}{punctuation}</span>'
    if expression['boxed']:
        body = f'<span class="boxed">{body}</span>'
    if expression['number']:
        body += f'<wbr><span class="eqno">({escape(expression["number"])})</span>'
    return f'<span class="tex eq" data-tex="{source}">{body}</span>'


def read_formula(source, display):
    """Describe one formula; the 'tex' entry is what KaTeX receives."""
    tex, number, boxed = split_tag(source) if display else (source, None, False)
    return {'tex': tex, 'display': display, 'source': source,
            'number': number, 'boxed': boxed}


def _require_equal_lengths(**arrays):
    lengths = {name: len(items) for name, items in arrays.items()}
    if len(set(lengths.values())) > 1:
        detail = ', '.join(f'{name}={length}' for name, length in lengths.items())
        raise ValueError(f'Formula array length mismatch: {detail}')


def place_formulas(body, prefix, expressions, mathml):
    """Replace the tokens {prefix}000000TOKEN, ... in the page by formulas."""
    _require_equal_lengths(expressions=expressions, mathml=mathml)
    for index, (expression, rendered) in enumerate(zip(expressions, mathml)):
        token = f'{prefix}{index:06d}TOKEN'
        if expression['display']:
            formula = formula_html(expression, rendered)
            body = body.replace(f'<p>{token}</p>', formula).replace(token, formula)
        else:
            body = re.sub(token + r'([,.;:)]*)',
                          lambda found: formula_html(expression, rendered, found.group(1)), body)
    return body


def _request_array(request, name):
    value = request.get(name)
    if not isinstance(value, list):
        raise ValueError(f'Expected JSON array "{name}"')
    return value


def main():
    request = json.loads(sys.stdin.buffer.read().decode('utf-8'))
    if not isinstance(request, dict):
        raise ValueError('Expected a JSON object request')
    if 'split' in request:
        sources = _request_array(request, 'split')
        for index, item in enumerate(sources):
            if (not isinstance(item, dict) or not isinstance(item.get('source'), str)
                    or not isinstance(item.get('display'), bool)):
                raise ValueError(f'split[{index}] must have a string "source" and boolean "display"')
        answer = {'formulas': [read_formula(f['source'], f['display']) for f in sources]}
    else:
        formulas = _request_array(request, 'formulas')
        mathml = _request_array(request, 'mathml')
        punctuation = _request_array(request, 'punctuation')
        _require_equal_lengths(formulas=formulas, mathml=mathml, punctuation=punctuation)
        answer = {'style': STYLE, 'html': [formula_html(*item) for item in zip(
            formulas, mathml, punctuation)]}
    sys.stdout.buffer.write(json.dumps(answer).encode('utf-8'))


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        print(f'wrap_math: {error}', file=sys.stderr)
        raise SystemExit(1)
