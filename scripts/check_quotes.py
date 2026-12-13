#!/usr/bin/env python3
"""Check every German quotation in the repository against the eKGWB.

Usage: python3 scripts/check_quotes.py CACHE_DIR

CACHE_DIR holds pages of the digital critical edition saved from Nietzsche Source
(http://www.nietzschesource.org/), for example `NF-1881,11.html` for notebook 11 of 1881 or
`FW.html` for *The Gay Science*. The script does not download them, and CI does not run it.

A quotation is any text in straight double quotes, in the README, changelog, citation file,
`docs/`, the Lean sources and the site, that contains German, except the titles of other authors' works
listed in `OTHER_AUTHORS`. Quotations may wrap across lines. Each is split at ellipses (`…`) and
at bracketed insertions (`[ist]`); each piece must occur in the text of some cached page,
compared with whitespace collapsed and quotation marks removed. Every quotation that does not
match is listed, with the files that use it. The exit status is 1 if any is listed.
"""

import html
import re
import subprocess
import sys
from pathlib import Path

GERMAN = re.compile(
    r"[äöüßÄÖÜ]|\b(der|die|das|des|dem|den|und|nicht|ist|ein|eine|einen|sich|zu|es|nie|nichts|"
    r"alle|alles|kein|keine|als|wir|sie|er|auch|nur|so|wie|aus|von|auf|mit|ob|wäre|hat|gibt|"
    r"giebt|Kraft|Welt|Zeit|Zustand|Gleichgewicht|Werden|Augenblick|Wiederkunft|Ruhe|Ziel)\b"
)
QUOTE = re.compile(r'"([^"]{2,600}?)"')
# Titles of works by other authors, quoted in the bibliographies. Not Nietzsche's words.
OTHER_AUTHORS = {
    "Automating Gödel's Ontological Proof of God's Existence with Higher-order Automated "
    "Theorem Provers",
    "Reflections on Recurrence: A Re-examination of Nietzsche's Doctrine, "
    "*die Ewige Wiederkehr des Gleichen*",
    "Sur le problème des trois corps et les équations de la dynamique",
    "Über verschiedene für die Anwendung bequeme Formen der Hauptgleichungen der mechanischen "
    "Wärmetheorie",
}
MARKS = re.compile(r"[\"„“”«»‚‘’']")


def normalize(text: str) -> str:
    text = MARKS.sub("", text)
    text = text.replace("\u00a0", " ").replace("\u00ad", "")
    text = " ".join(text.split())
    return re.sub(r" ([,.;:!?])", r"\1", text)


def page_text(path: Path) -> str:
    raw = path.read_text(encoding="utf-8", errors="replace")
    raw = re.sub(r"(?is)<(script|style)\b.*?</\1>", " ", raw)
    raw = re.sub(r"(?s)<[^>]+>", " ", raw)
    return normalize(html.unescape(raw))


def pieces(quote: str) -> list[str]:
    parts = re.split(r"…|\.\.\.|\[[^\]]*\]", quote)
    return [p.strip(" ,;:.!?()") for p in parts if len(p.strip(" ,;:.!?()")) >= 3]


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    cache = Path(sys.argv[1])
    pages = [page_text(p) for p in sorted(cache.glob("*.html"))]
    if not pages:
        print(f"no cached pages in {cache}", file=sys.stderr)
        return 2
    corpus = "\n".join(pages)

    files = subprocess.run(
        ["git", "ls-files", "README.md", "CHANGELOG.md", "CITATION.cff", "docs/*.md",
         "EternalRecurrence/*.lean", "site/*.html"],
        capture_output=True, text=True, check=True,
    ).stdout.split()
    uses: dict[str, set[str]] = {}
    for f in files:
        text = Path(f).read_text(encoding="utf-8")
        if f.endswith(".html"):
            # Only the page's text: attribute values, scripts and styles also use straight quotes.
            text = re.sub(r"<(script|style)\b.*?</\1>", " ", text, flags=re.S)
            text = html.unescape(re.sub(r"<[^>]+>", " ", text))
        for q in QUOTE.findall(text):
            q = " ".join(q.split())
            if GERMAN.search(q) and q not in OTHER_AUTHORS:
                uses.setdefault(q, set()).add(f)

    unmatched = []
    for q in sorted(uses):
        missing = [p for p in pieces(q) if normalize(p) not in corpus]
        if missing:
            unmatched.append((q, missing))
    checked = len(uses) - len(unmatched)
    print(f"quotes: {checked} of {len(uses)} German quotations match the cached eKGWB pages")
    for q, missing in unmatched:
        print(f"  unmatched: \"{q}\"  ({', '.join(sorted(uses[q]))})")
        for p in missing:
            print(f"      piece not found: {p}")
    return 1 if unmatched else 0


if __name__ == "__main__":
    sys.exit(main())
