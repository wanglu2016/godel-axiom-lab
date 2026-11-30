"""Build an offline edition from the same models and notes used for verification."""
import argparse
import json
import re
from html import escape
from pathlib import Path

import classical
import lp

ROOT = Path(__file__).resolve().parent


def inline(s):
    s = escape(s)
    s = re.sub(r'\*\*(.+?)\*\*', r'<strong>\1</strong>', s)
    return re.sub(r'\[([^\]]+)\]\(([^)]+)\)', lambda m:
                  '<a href="{}">{}</a>'.format(m[2].removeprefix('../'), m[1]), s)


def render_notes():
    sections = []
    body = []
    table = []
    title = None

    def finish_table():
        if not table:
            return
        rows = []
        for i, row in enumerate(table):
            tag = 'th' if i == 0 else 'td'
            rows.append('<tr>' + ''.join(f'<{tag}>{inline(c)}</{tag}>' for c in row) + '</tr>')
        body.append('<div class="tablewrap"><table>' + ''.join(rows) + '</table></div>')
        table.clear()

    def finish_section():
        if title:
            sections.append(f'<details id="note-{len(sections)}"><summary>{escape(title)}</summary>'
                            + ''.join(body) + '</details>')
        body.clear()

    for line in (ROOT / 'research/experiments.md').read_text().splitlines():
        if line.startswith('|'):
            if not re.fullmatch(r'[ |:-]+', line):
                table.append([s.strip() for s in line.strip('|').split('|')])
            continue
        finish_table()
        if line.startswith('## '):
            finish_section()
            title = line[3:]
        elif line.strip() and title:
            body.append(f'<p>{inline(line)}</p>')
    finish_table()
    finish_section()
    return '\n'.join(sections)


def lab_data():
    result = {}
    for worlds in [1, 2]:
        frame = classical.Frame(worlds, 1)
        result[worlds] = {}
        for mode in ["original", "scott", "filtered"]:
            records = []
            for families in frame.interpretations():
                axioms, god, ne = frame.evaluate(families, mode)
                flags = sum(1 << i for i, held in enumerate(axioms.values()) if held)
                codes = [sum(1 << p for p in family) for family in families]
                records.append([flags, god, ne, codes])
            result[worlds][mode] = records
    # Independent reference counts in the two-world original-essence setting.
    rows = result[2]["original"]
    for mask, expected in [(31, 0), (15, 2), (30, 1), (0, 256)]:
        assert sum((r[0] & mask) == mask for r in rows) == expected
    assert result[2]["filtered"] == result[2]["scott"]
    return json.dumps(result, separators=(',', ':'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    classical.verify()
    minimum, _ = lp.verify()
    assert minimum == 3
    template = (ROOT / 'research/page.html').read_text()
    page = template.replace('<!--NOTES-->', render_notes()).replace('/*MODEL_DATA*/null', lab_data())
    output = ROOT / 'index.html'
    if args.check:
        if output.read_text() != page:
            raise SystemExit("index.html is stale. Run python3 build.py")
        print("Verified classical witnesses, LP minimum, model tables and offline page.")
    else:
        output.write_text(page)


if __name__ == '__main__':
    main()
