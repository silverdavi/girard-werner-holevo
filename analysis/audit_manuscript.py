"""House-rules audit for the manuscript source and compiled PDFs.

Checks:
1. Source hygiene: zero '$', zero em-dashes ('---' or U+2014), banned vocabulary, signposts,
   private/internal identifiers, literal grouped numbers/percentages, sentence-per-line,
   canonical author block, standing declarations, no inline hex in plot scripts, macro provenance,
   and booktabs/threeparttable table format.
2. Build hygiene (when --check-pdf is passed): zero LaTeX errors/warnings/overfull/underfull/undefined,
   zero BibTeX warnings, zero '??', main.pdf author block, complete anonymity of main_anon.pdf
   (text, raw bytes, PDF Author metadata, declarations), 1-page XCharter cover_letter.pdf,
   figure ordering, and all floats referenced.
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAPER = ROOT / "paper_source"
FIGURES = ROOT / "figures"

SECTIONS = sorted((PAPER / "sections").glob("*.tex"))
TABLES = sorted((PAPER / "tables").glob("*.tex"))
TEX = [
    PAPER / "main.tex",
    PAPER / "main_anon.tex",
    PAPER / "macros.tex",
    PAPER / "numbers.tex",
    PAPER / "references.bib",
    PAPER / "cover_letter.tex",
    *SECTIONS,
    *TABLES,
]
PROSE = [
    *SECTIONS,
    *TABLES,
    PAPER / "main.tex",
    PAPER / "cover_letter.tex",
    ROOT / "CLAIM.md",
    ROOT / "README.md",
    FIGURES / "FIGURE_GUIDE.md",
]

VOCABULARY = [
    "delve", "leverag", "seamless", "robust", "unlock", "foster", "elevate", "vibrant",
    "realm", "testament", "ever-evolving", "crucial", "navigate", "tapestry", "bustling",
    "game-changer", "cutting-edge", "embark", "pivotal", "comprehensive", "notably",
    "intricate", "nuanced", "landscape", "underscore", "showcase", "highlights",
    "furthermore", "moreover", "in conclusion", "important to note", "worth noting",
    "importantly", "in essence", "ultimately", "honest", "key", "fundamental", "genuinely",
    "clearly", "plainly", "truly", "novel", "utilize", "remarkably", "somehow",
]
SIGNPOSTS = [
    r"in this section",
    r"this section (adds|presents|describes|shows)",
    r"this paper asks",
    r"is organi[sz]ed as follows",
    r"the remainder of",
    r"the rest of (this|the) paper",
    r"we now turn",
]
PRIVATE = [
    r"/Users/\w+",
    r"/home/\w+",
    r"\bW\d{1,2}[AB]?_[A-Z]\d{2}\b",
    r"\bwave\s*\d",
    r"Remiza AI",
    r"Remiza Research",
    r"TODO",
    r"FIXME",
    r"XXX",
]
IDENTITY = ["Silver", "David", "Remiza", "Poughkeepsie", "remiza.ai", "0000-0002-3071-304X"]

AUTHOR_BLOCK = r"""\ifdefined\anon
  \author{}
\else
  \author{David H. Silver \\[3pt]
    {\normalsize Remiza, Poughkeepsie, NY, USA} \\[1pt]
    {\small \texttt{david@remiza.ai} \,\textperiodcentered\, ORCID 0000-0002-3071-304X}}
\fi
\date{}"""
FUNDING = "The author received no funding for this work."
INTERESTS = "The author declares no competing interests."


def strip_comment(line: str) -> str:
    return re.sub(r"(?<!\\)%.*", "", line)


def run_cmd(*command: str) -> str:
    return subprocess.run(command, check=True, capture_output=True, text=True).stdout


def audit_sources() -> list[str]:
    failures: list[str] = []

    def fail(rule: str, where: str, detail: str = "") -> None:
        failures.append(f"[{rule}] {where} {detail}".rstrip())

    for path in TEX:
        for number, raw in enumerate(path.read_text().splitlines(), 1):
            if "$" in raw:
                fail("dollar", f"{path.name}:{number}")
            if "---" in raw or "\u2014" in raw:
                fail("em-dash", f"{path.name}:{number}")

    for path in PROSE:
        text = path.read_text()
        body = "\n".join(
            line for line in text.splitlines()
            if not re.fullmatch(r"\|[-|: ]+\|", line.strip())
        )
        if "\u2014" in body or "---" in body:
            fail("em-dash", path.name)
        for number, raw in enumerate(text.splitlines(), 1):
            line = strip_comment(raw) if path.suffix == ".tex" else raw
            prose = re.sub(
                r"\\(file|label|cref|Cref|ref|eqref|citep|citet|input|includegraphics)"
                r"(\[[^\]]*\])*\{[^}]*\}",
                " ",
                line,
            )
            prose = re.sub(r"`[^`]*`", " ", prose)
            low = prose.lower()
            for word in VOCABULARY:
                if re.search(rf"(?<![a-z\\_]){re.escape(word)}(?![a-z])", low):
                    fail("vocabulary", f"{path.name}:{number}", word)
            for pattern in SIGNPOSTS:
                if re.search(pattern, low):
                    fail("signpost", f"{path.name}:{number}", pattern)
            for pattern in PRIVATE:
                if re.search(pattern, line):
                    fail("private-token", f"{path.name}:{number}", pattern)

    for path in SECTIONS:
        for number, raw in enumerate(path.read_text().splitlines(), 1):
            line = strip_comment(raw)
            if re.search(r"\d\{,\}\d|\d,\d{3}\b", line):
                fail("literal-number", f"{path.name}:{number}", "grouped digits")
            if re.search(r"\d\s*\\%", line):
                fail("literal-number", f"{path.name}:{number}", "percentage")
            if re.search(r"\\times\s*10\^", line):
                fail("literal-number", f"{path.name}:{number}", "scientific notation")
            if "\\PH{" in line:
                fail("placeholder", f"{path.name}:{number}")
            if re.search(r"(?<=[a-z\)\}])[.?!] +(?=[A-Z]|\\[A-Z]|\\cite|\\Cref)", line):
                if not re.search(r"et al\. |Fig\. |Thm\. |Lem\. |Prop\. ", line):
                    fail("one-sentence-per-line", f"{path.name}:{number}")

    main_tex = (PAPER / "main.tex").read_text()
    if AUTHOR_BLOCK not in main_tex:
        fail("author-block", "main.tex", "canonical author block mismatch")
    title = re.search(r"\\title\{(.*)\}", main_tex).group(1)
    if ":" in title:
        fail("title", "main.tex", "colon in title")
    if "\\def\\anon{}\\input{main}" not in (PAPER / "main_anon.tex").read_text():
        fail("anon-driver", "main_anon.tex")

    decl = (PAPER / "sections" / "07_declarations.tex").read_text()
    for sentence in (FUNDING, INTERESTS):
        if sentence not in decl:
            fail("declarations", "07_declarations.tex", sentence)
    if "\\else" not in decl or FUNDING not in decl.split("\\else", 1)[1] or INTERESTS not in decl.split("\\else", 1)[1]:
        fail("declarations", "07_declarations.tex", "not guarded by \\ifdefined\\anon")

    for path in sorted((ROOT / "analysis").glob("plot_*.py")):
        if re.search(r"#[0-9A-Fa-f]{6}\b|#[0-9A-Fa-f]{3}\b", path.read_text()):
            fail("inline-hex", path.name)

    defined = set(re.findall(r"\\newcommand\{\\(\w+)\}", (PAPER / "numbers.tex").read_text()))
    used: set[str] = set()
    for path in [*SECTIONS, *TABLES, PAPER / "cover_letter.tex"]:
        used |= set(re.findall(r"\\(num[A-Z]\w*)", path.read_text()))
    for name in sorted(used - defined):
        fail("undefined-number-macro", name)
    for line in (PAPER / "numbers.tex").read_text().splitlines():
        if line.startswith("\\newcommand") and "% metrics.json:" not in line:
            fail("provenance", "numbers.tex", line[:60])

    for table in TABLES:
        text = table.read_text()
        if re.search(r"\\begin\{tabularx?\}.*\{[^}]*\|", text) or "\\hline" in text or "\\vline" in text:
            fail("table-rules", table.name)
        if "threeparttable" not in text or "\\toprule" not in text:
            fail("table-format", table.name)

    return failures


def audit_pdfs() -> list[str]:
    failures: list[str] = []

    def fail(rule: str, detail: str) -> None:
        failures.append(f"[{rule}] {detail}")

    pdfs = {
        "main": PAPER / "main.pdf",
        "anon": PAPER / "main_anon.pdf",
        "cover": PAPER / "cover_letter.pdf",
    }
    for name, path in pdfs.items():
        if not path.exists():
            fail("missing-pdf", str(path))
    if failures:
        return failures

    for log in (PAPER / "main.log", PAPER / "main_anon.log", PAPER / "cover_letter.log"):
        text = log.read_text(errors="replace")
        for pattern, rule in (
            (r"^!", "error"),
            (r"Warning", "warning"),
            (r"Overfull", "overfull"),
            (r"Underfull", "underfull"),
            (r"undefined", "undefined"),
            (r"multiply defined", "duplicate-label"),
        ):
            hits = [line for line in text.splitlines() if re.search(pattern, line)]
            if hits:
                fail(rule, f"{log.name}: {len(hits)} line(s), first: {hits[0][:110]}")

    for name in ("main", "main_anon"):
        blg = (PAPER / f"{name}.blg").read_text(errors="replace")
        if re.search(r"Warning|error message", blg):
            fail("bibtex", f"{name}.blg reports a warning or error")

    text = {name: run_cmd("pdftotext", "-layout", str(path), "-") for name, path in pdfs.items()}
    info = {name: run_cmd("pdfinfo", str(path)) for name, path in pdfs.items()}

    for name in ("main", "anon"):
        if "??" in text[name]:
            fail("unresolved", f"{name}: '??' in PDF text")
        if re.search(r"\[\d*\?\d*\]", text[name]):
            fail("unresolved", f"{name}: '[?]' in PDF text")

    if "David H. Silver" not in text["main"] or "0000-0002-3071-304X" not in text["main"]:
        fail("author", "main.pdf lacks canonical author block")
    if FUNDING not in text["main"] or INTERESTS not in text["main"]:
        fail("declarations", "main.pdf lacks standing declarations")

    raw_anon = pdfs["anon"].read_bytes()
    for token in IDENTITY:
        if token in text["anon"]:
            fail("anonymity", f"main_anon.pdf text contains {token!r}")
        if token.encode() in raw_anon:
            fail("anonymity", f"main_anon.pdf raw bytes contain {token!r}")
    author = re.search(r"^Author:[ \t]*(.*)$", info["anon"], re.M)
    if author and author.group(1).strip():
        fail("anonymity", f"main_anon.pdf Author metadata is {author.group(1)!r}")
    if "received no funding" in text["anon"] or "competing interests" in text["anon"]:
        fail("anonymity", "main_anon.pdf prints named declarations")

    pages_cover = int(re.search(r"^Pages:\s*(\d+)", info["cover"], re.M).group(1))
    if pages_cover != 1:
        fail("cover-letter", f"cover_letter.pdf has {pages_cover} pages (must be 1)")
    cover_flat = " ".join(text["cover"].split())
    if "Communications in Mathematical Physics" not in cover_flat:
        fail("cover-letter", "journal name missing from cover letter")
    if "received no funding for this work" not in cover_flat:
        fail("cover-letter", "funding declaration missing from cover letter")
    if "no competing interests" not in cover_flat:
        fail("cover-letter", "competing-interests declaration missing from cover letter")
    fonts = run_cmd("pdffonts", str(pdfs["cover"]))
    if "Charter" not in fonts:
        fail("cover-letter", "XCharter font not embedded in cover_letter.pdf")

    sources = "".join(p.read_text() for p in SECTIONS)
    included = re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{\.\./figures/(fig(\d+)\w*)\}", sources)
    order = [int(n) for _, n in included]
    if order != list(range(1, len(order) + 1)):
        fail("figure-order", f"figures included out of order: {order}")
    for stem, _ in included:
        for suffix in (".pdf", ".png"):
            if not (FIGURES / f"{stem}{suffix}").exists():
                fail("figure-file", f"{stem}{suffix} missing")

    labels = re.findall(
        r"\\label\{((?:fig|tab):[^}]*)\}",
        sources + "".join(p.read_text() for p in TABLES),
    )
    for label in labels:
        if not re.search(r"\\[Cc]ref\{[^}]*" + re.escape(label), sources):
            fail("unreferenced-float", label)

    if not failures:
        main_pages = re.search(r"^Pages:\s*(\d+)", info["main"], re.M).group(1)
        print(
            f"audit_manuscript (PDF): pass (main.pdf {main_pages} pages, main_anon.pdf anonymous, "
            f"cover_letter.pdf 1 page, {len(order)} figures in order, {len(labels)} floats referenced)"
        )
    return failures


def main() -> int:
    check_pdf = "--check-pdf" in sys.argv
    failures = audit_sources()
    if not failures:
        print(f"audit_manuscript (source): pass ({len(TEX)} TeX files, {len(PROSE)} prose files)")
    if check_pdf:
        failures.extend(audit_pdfs())
    if failures:
        print(f"audit_manuscript: {len(failures)} failure(s)")
        for item in failures:
            print("  " + item)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
