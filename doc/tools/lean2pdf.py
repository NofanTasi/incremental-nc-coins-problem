#!/usr/bin/env python3
"""
lean2pdf.py — Literate Lean 4 to PDF weave generator (Option 1).

Reads a valid Lean 4 source file (.lean) whose prose is written inside
module doc-comments `/-! ... -/` (Markdown + LaTeX math + raw LaTeX blocks),
highlights the interleaved Lean 4 code blocks with a custom Pygments Lean 4
lexer, emits a LuaLaTeX (.tex) document using JuliaMono for full Unicode
coverage, and compiles it twice with `lualatex` to produce a PDF.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

from pygments import highlight
from pygments.formatter import Formatter
from pygments.formatters import LatexFormatter
from pygments.lexer import RegexLexer, bygroups, words
from pygments.style import Style
from pygments.token import (
    Comment,
    Keyword,
    Name,
    Number,
    Operator,
    Punctuation,
    String,
    Text,
    Whitespace,
)


class Lean4Lexer(RegexLexer):
    """Pygments lexer tailored for Lean 4 declarations, tactics, and Unicode math."""

    name = "Lean4"
    aliases = ["lean4"]
    filenames = ["*.lean"]

    declarations = (
        "import",
        "namespace",
        "end",
        "open",
        "scoped",
        "section",
        "variable",
        "variables",
        "def",
        "abbrev",
        "lemma",
        "theorem",
        "example",
        "structure",
        "inductive",
        "class",
        "instance",
        "where",
        "noncomputable",
        "private",
        "protected",
    )

    term_keywords = (
        "fun",
        "let",
        "have",
        "show",
        "from",
        "if",
        "then",
        "else",
        "match",
        "with",
        "do",
        "return",
        "by",
        "calc",
    )

    tactics = (
        "intro",
        "intros",
        "rintro",
        "revert",
        "exact",
        "refine",
        "apply",
        "rw",
        "erw",
        "simp",
        "dsimp",
        "unfold",
        "only",
        "at",
        "split_ifs",
        "by_cases",
        "rcases",
        "obtain",
        "subst",
        "ext",
        "funext",
        "congr",
        "constructor",
        "induction",
        "omega",
        "decide",
        "linarith",
        "ring",
        "trivial",
    )

    builtin_types = (
        "Prop",
        "Type",
        "Sort",
        "Nat",
        "Int",
        "Fin",
        "Finset",
        "Bijective",
        "True",
        "False",
        "true",
        "false",
    )

    tokens = {
        "root": [
            (r"\s+", Whitespace),
            (r"/--", Comment.Doc, "block_comment"),
            (r"/-", Comment.Multiline, "block_comment"),
            (r"--.*?$", Comment.Single),
            (r'"(\\\\|\\[^\\]|[^"\\])*"', String),
            (
                r"\b(def|lemma|theorem|abbrev|structure|inductive)(\s+)([A-Za-z_][A-Za-z0-9_']*)",
                bygroups(Keyword.Declaration, Whitespace, Name.Function),
            ),
            (words(declarations, prefix=r"\b", suffix=r"\b"), Keyword.Declaration),
            (words(term_keywords, prefix=r"\b", suffix=r"\b"), Keyword),
            (words(tactics, prefix=r"\b", suffix=r"\b"), Keyword.Pseudo),
            (words(builtin_types, prefix=r"\b", suffix=r"\b"), Keyword.Type),
            (r"[ℕℤℚℝ𝔹]", Keyword.Type),
            (r"\b\d+\b", Number.Integer),
            (
                r"(?::=|=>|→|←|↔|↦|∀|∃|λ|×|≤|≥|≠|∉|∈|⊆|∅|∧|∨|¬|⟨|⟩|\|>|<;>|\bby\b|#|\+|-|\*|/|%|=|<|>|\|)",
                Operator,
            ),
            (r"[()\[\]{}.,:;·]", Punctuation),
            (r"[A-Za-z_][A-Za-z0-9_₀-₉']*", Name),
            (r".", Text),
        ],
        "block_comment": [
            (r"[^/-]+", Comment.Multiline),
            (r"/-", Comment.Multiline, "#push"),
            (r"-/", Comment.Multiline, "#pop"),
            (r"[/-]", Comment.Multiline),
        ],
    }


class Lean4PaperStyle(Style):
    """High-contrast, print-friendly academic color palette for Lean 4."""

    default_style = ""
    styles = {
        Comment: "italic #52606D",
        Comment.Doc: "italic #3E4C59",
        Comment.Multiline: "italic #52606D",
        Comment.Single: "italic #52606D",
        Keyword: "bold #6B21A8",
        Keyword.Declaration: "bold #1D4ED8",
        Keyword.Pseudo: "#0F766E",
        Keyword.Type: "#B45309",
        Name.Function: "bold #0F172A",
        Number: "#9A3412",
        Operator: "#334155",
        String: "#15803D",
    }


LATEX_SPECIAL_MAP = {
    "\\": r"\textbackslash{}",
    "{": r"\{",
    "}": r"\}",
    "$": r"\$",
    "&": r"\&",
    "#": r"\#",
    "%": r"\%",
    "~": r"\textasciitilde{}",
    "^": r"\textasciicircum{}",
}


def escape_lean_inline(code: str, cmd: str = "leancode") -> str:
    """Escape inline Lean code for LuaLaTeX while allowing clean line breaks at `_`."""
    out = []
    for ch in code:
        if ch == "_":
            out.append(r"\_\allowbreak{}")
        elif ch in LATEX_SPECIAL_MAP:
            out.append(LATEX_SPECIAL_MAP[ch])
        else:
            out.append(ch)
    return f"\\{cmd}{{" + "".join(out) + "}"


def split_literate_lean(source: str):
    """
    Split a Lean 4 file into an ordered list of ('prose', text) and ('code', text)
    chunks, extracting `/-! ... -/` module doc-comments at nesting depth 0.
    """
    chunks = []
    n = len(source)
    i = 0
    code_start = 0

    while i < n:
        # Line comment `-- ...` inside code
        if source.startswith("--", i):
            nl = source.find("\n", i + 2)
            i = n if nl == -1 else nl + 1
            continue

        # String literal inside code
        if source[i] == '"':
            i += 1
            while i < n:
                if source[i] == "\\":
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            continue

        # Literate prose block `/-! ... -/`
        if source.startswith("/-!", i):
            code_piece = source[code_start:i]
            if code_piece.strip():
                chunks.append(("code", code_piece))
            i += 3
            prose_start = i
            depth = 1
            while i < n and depth > 0:
                if source.startswith("/-", i):
                    depth += 1
                    i += 2
                elif source.startswith("-/", i):
                    depth -= 1
                    if depth == 0:
                        prose_piece = source[prose_start:i]
                        chunks.append(("prose", prose_piece))
                        i += 2
                        code_start = i
                        break
                    i += 2
                else:
                    i += 1
            continue

        # Regular block comment `/- ... -/` or docstring `/-- ... -/` inside code
        if source.startswith("/-", i):
            i += 2
            depth = 1
            while i < n and depth > 0:
                if source.startswith("/-", i):
                    depth += 1
                    i += 2
                elif source.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue

        i += 1

    tail = source[code_start:]
    if tail.strip():
        chunks.append(("code", tail))
    return chunks


def extract_metadata(prose: str):
    """Extract optional @title:, @author:, @date: directives from the first prose block."""
    meta = {}
    remaining_lines = []
    for line in prose.splitlines():
        m = re.match(r"^\s*@(title|author|date)\s*:\s*(.+?)\s*$", line)
        if m:
            meta[m.group(1)] = m.group(2)
        else:
            remaining_lines.append(line)
    return meta, "\n".join(remaining_lines)


class PlaceholderStore:
    def __init__(self):
        self.items = []

    def put(self, latex_str: str) -> str:
        idx = len(self.items)
        self.items.append(latex_str)
        return f"ZZPH{idx:05d}ENDZZ"

    def restore(self, text: str) -> str:
        # Restore in reverse order in case placeholders nest inside outer blocks
        for idx in range(len(self.items) - 1, -1, -1):
            token = f"ZZPH{idx:05d}ENDZZ"
            text = text.replace(token, self.items[idx])
        return text


RAW_VERBATIM_ENVS = {"thebibliography", "tikzpicture", "tabular", "align*", "equation*"}


def convert_inline_backticks_outside_urls(latex_block: str, store: PlaceholderStore) -> str:
    """
    Inside raw LaTeX environments like `abstract`, `theorem`, `lemma`, `definition`, `remark`,
    convert inline `` `code` `` to `\\leancode{...}` while leaving `\\url{...}`, `\\path{...}`,
    and `\\href{...}{...}` untouched.
    """
    # Protect \url{...}, \path{...}, and first arg of \href{...}
    def protect_cmd(m):
        return store.put(m.group(0))

    s = re.sub(r"\\(?:url|path)\{[^{}]*\}", protect_cmd, latex_block)
    s = re.sub(r"\\href\{[^{}]*\}", protect_cmd, s)
    s = re.sub(r"`([^`\n]+)`", lambda m: store.put(escape_lean_inline(m.group(1))), s)
    return s


def protect_latex_environments(text: str, store: PlaceholderStore) -> str:
    """Find top-level \\begin{env}...\\end{env} blocks and store them as placeholders."""
    pattern = re.compile(r"\\begin\{([A-Za-z0-9*]+)\}")
    out = []
    pos = 0
    while True:
        m = pattern.search(text, pos)
        if not m:
            out.append(text[pos:])
            break
        out.append(text[pos : m.start()])
        env = m.group(1)
        begin_tok = f"\\begin{{{env}}}"
        end_tok = f"\\end{{{env}}}"
        depth = 1
        scan = m.end()
        while depth > 0 and scan < len(text):
            next_b = text.find(begin_tok, scan)
            next_e = text.find(end_tok, scan)
            if next_e == -1:
                scan = len(text)
                break
            if next_b != -1 and next_b < next_e:
                depth += 1
                scan = next_b + len(begin_tok)
            else:
                depth -= 1
                scan = next_e + len(end_tok)
        raw_block = text[m.start() : scan]
        if env not in RAW_VERBATIM_ENVS:
            raw_block = convert_inline_backticks_outside_urls(raw_block, store)
        out.append(store.put(raw_block))
        pos = scan
    return "".join(out)


def convert_inline_markdown(text: str, store: PlaceholderStore, code_cmd: str = "leancode") -> str:
    """Convert inline Markdown (`code`, **bold**, *italic*, [link](url)) while preserving LaTeX."""
    # 1. Inline code spans `...`
    text = re.sub(r"`([^`\n]+)`", lambda m: store.put(escape_lean_inline(m.group(1), code_cmd)), text)

    # 2. Protect inline math $...$ and \(...\)
    text = re.sub(r"\$(?:\\.|[^$\\])+\$", lambda m: store.put(m.group(0)), text)
    text = re.sub(r"\\\((?:.|\n)*?\\\)", lambda m: store.put(m.group(0)), text)

    # 3. Markdown links [label](url)
    def repl_link(m):
        label = m.group(1)
        url = m.group(2)
        return store.put(f"\\href{{{url}}}{{{label}}}")

    text = re.sub(r"\[([^\[\]\n]+)\]\((https?://[^\s)]+)\)", repl_link, text)

    # 4. Protect raw LaTeX commands with braces (e.g., \cite{...}, \ref{...}, \label{...}, \emph{...})
    text = re.sub(
        r"\\[A-Za-z]+\*?(?:\[[^\]]*\])?(?:\{[^{}]*\})*",
        lambda m: store.put(m.group(0)),
        text,
    )

    # 5. Bold **...** and Italic *...*
    text = re.sub(r"\*\*([^\*\n]+)\*\*", r"\\textbf{\1}", text)
    text = re.sub(r"(?<!\*)\*([^\*\n]+)\*(?!\*)", r"\\emph{\1}", text)

    return text


def render_prose_to_latex(prose: str) -> str:
    """Convert a literate `/-! ... -/` Markdown+LaTeX block into LaTeX."""
    store = PlaceholderStore()

    # 1. Protect display math \[...\] and $$...$$ (converting any `code` spans inside)
    def protect_disp(m):
        return store.put(re.sub(r"`([^`\n]+)`", lambda mb: escape_lean_inline(mb.group(1)), m.group(0)))

    prose = re.sub(r"\\\[(?:.|\n)*?\\\]", protect_disp, prose)
    prose = re.sub(r"\$\$(?:.|\n)*?\$\$", protect_disp, prose)

    # 2. Protect raw LaTeX \begin{...}...\end{...} environments
    prose = protect_latex_environments(prose, store)

    # 3. Parse line-by-line for headings, lists, and paragraphs
    lines = prose.splitlines()
    out_blocks = []
    i = 0
    n = len(lines)

    while i < n:
        line = lines[i]
        stripped = line.strip()

        if not stripped:
            i += 1
            continue

        # Standalone raw command like \appendix
        if stripped in (r"\appendix", r"\newpage", r"\clearpage"):
            out_blocks.append(stripped)
            i += 1
            continue

        # Markdown Headings (#, ##, ###, ####) with optional {#label}
        hm = re.match(r"^(#{1,4})\s+(.+?)(?:\s+\{#([A-Za-z0-9:_-]+)\})?\s*$", stripped)
        if hm:
            level = len(hm.group(1))
            title_txt = convert_inline_markdown(hm.group(2).strip(), store, code_cmd="leancodehead")
            label_id = hm.group(3)
            cmd = {
                1: "section*",
                2: "section",
                3: "subsection",
                4: "subsubsection",
            }[level]
            sec_latex = f"\\{cmd}{{{title_txt}}}"
            if label_id:
                sec_latex += f"\\label{{{label_id}}}"
            out_blocks.append(sec_latex)
            i += 1
            continue

        # Unordered list (- ... or * ...), supporting 2-space nested sublists
        if re.match(r"^[-*]\s+", stripped):
            top_items = []
            while i < n:
                raw_ln = lines[i]
                s = raw_ln.strip()
                if not s:
                    break
                indent = len(raw_ln) - len(raw_ln.lstrip(" "))
                m_item = re.match(r"^[-*]\s+(.*)$", s)
                if m_item and indent == 0:
                    top_items.append({"text": [m_item.group(1)], "sub": []})
                    i += 1
                elif m_item and indent >= 2 and top_items:
                    top_items[-1]["sub"].append([m_item.group(1)])
                    i += 1
                elif indent >= 4 and top_items and top_items[-1]["sub"]:
                    top_items[-1]["sub"][-1].append(s)
                    i += 1
                elif indent >= 2 and top_items:
                    top_items[-1]["text"].append(s)
                    i += 1
                else:
                    break
            rendered_items = []
            for entry in top_items:
                item_str = "  \\item " + convert_inline_markdown(" ".join(entry["text"]), store)
                if entry["sub"]:
                    sub_strs = [
                        "    \\item " + convert_inline_markdown(" ".join(sp), store)
                        for sp in entry["sub"]
                    ]
                    item_str += (
                        "\n  \\begin{itemize}[nosep,topsep=2pt,itemsep=1pt]\n"
                        + "\n".join(sub_strs)
                        + "\n  \\end{itemize}"
                    )
                rendered_items.append(item_str)
            out_blocks.append(
                "\\begin{itemize}[nosep,topsep=3pt,itemsep=2pt]\n"
                + "\n".join(rendered_items)
                + "\n\\end{itemize}"
            )
            continue

        # Ordered list (1. ...)
        if re.match(r"^\d+\.\s+", stripped):
            items = []
            while i < n:
                s = lines[i].strip()
                m_item = re.match(r"^\d+\.\s+(.*)$", s)
                if m_item:
                    items.append([m_item.group(1)])
                    i += 1
                    while i < n and lines[i].strip() and not re.match(
                        r"^(?:[-*]|\d+\.|#{1,4})\s+", lines[i].strip()
                    ) and lines[i].startswith("  "):
                        items[-1].append(lines[i].strip())
                        i += 1
                else:
                    break
            rendered_items = [
                "  \\item " + convert_inline_markdown(" ".join(parts), store)
                for parts in items
            ]
            out_blocks.append(
                "\\begin{enumerate}[nosep,topsep=3pt,itemsep=2pt]\n"
                + "\n".join(rendered_items)
                + "\n\\end{enumerate}"
            )
            continue

        # Regular paragraph
        para_lines = []
        while i < n:
            s = lines[i].strip()
            if (
                not s
                or re.match(r"^(?:#{1,4}|[-*]|\d+\.)\s+", s)
                or s in (r"\appendix", r"\newpage", r"\clearpage")
            ):
                break
            para_lines.append(s)
            i += 1
        para_txt = convert_inline_markdown(" ".join(para_lines), store)
        out_blocks.append(para_txt)

    result = "\n\n".join(out_blocks)
    return store.restore(result)


def render_code_to_latex(code: str, formatter: Formatter, lexer: Lean4Lexer) -> str:
    """Highlight a Lean 4 code chunk with Pygments and wrap it in a tcolorbox."""
    # Filter lines marked with `-- @omit`
    kept_lines = [ln for ln in code.splitlines() if "-- @omit" not in ln]
    cleaned = "\n".join(kept_lines).strip("\n")
    if not cleaned.strip():
        return ""
    highlighted = highlight(cleaned + "\n", lexer, formatter)
    box_env = "leanboxshort" if len(cleaned.splitlines()) <= 14 else "leanbox"
    return f"\\begin{{{box_env}}}\n{highlighted}\\end{{{box_env}}}"


LATEX_PREAMBLE_TEMPLATE = r"""\documentclass[10pt,a4paper]{article}

\usepackage[margin=0.95in]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools}
\usepackage{fontspec}
\usepackage{booktabs}
\usepackage{array}
\usepackage{enumitem}
\usepackage{xcolor}
\usepackage{tikz}
\usepackage{placeins}
\usepackage{fancyvrb}
\usepackage[most]{tcolorbox}
\usepackage{hyperref}
\def\UrlBreaks{\do\/\do-\do\_\do\.}

\setmonofont{JuliaMono}[
  Path = __FONT_DIR__/,
  Extension = .ttf,
  UprightFont = *-Regular,
  BoldFont = *-Bold,
  ItalicFont = *-RegularItalic,
  BoldItalicFont = *-BoldItalic,
  Scale = 0.80,
  Ligatures = NoCommon,
  RawFeature = -tlig
]

\definecolor{leanbg}{HTML}{F8FAFC}
\definecolor{leanframe}{HTML}{CBD5E1}
\definecolor{leanaccent}{HTML}{2563EB}
\definecolor{inlinebg}{HTML}{F1F5F9}

\newcommand{\leancode}[1]{{\normalfont\ttfamily__INLINE_WEIGHT__\footnotesize #1}}
\newcommand{\leancodehead}[1]{{\upshape\ttfamily #1}}
\pdfstringdefDisableCommands{\def\leancode#1{#1}\def\leancodehead#1{#1}\def\allowbreak{}}

\tcbset{
  leanstyle/.style={
    enhanced,
    colback=leanbg,
    colframe=leanframe,
    boxrule=0.4pt,
    borderline west={2.2pt}{0pt}{leanaccent},
    arc=2pt,
    left=6pt,
    right=6pt,
    top=4pt,
    bottom=4pt,
    before skip=6pt,
    after skip=8pt
  }
}

\newtcolorbox{leanbox}{leanstyle, breakable}
\newtcolorbox{leanboxshort}{leanstyle, unbreakable}

__PYGMENTS_DEFS__

\hypersetup{
  colorlinks=true,
  linkcolor=blue!60!black,
  urlcolor=blue!60!black,
  citecolor=blue!60!black
}

\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{definition}[theorem]{Definition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
\newtheorem{example}[theorem]{Example}

\setlength{\parindent}{0pt}
\setlength{\parskip}{5.5pt plus 2pt minus 1pt}
\emergencystretch=2em

__TITLE_BLOCK__

\begin{document}

__MAKETITLE__

__BODY__

\end{document}
"""


def split_prose_directives(prose: str):
    """
    Split a prose block on `@divert: <name>` lines, returning a list of
    (target_bucket_or_None, sub_prose) segments.
    """
    segments = []
    cur_bucket = None
    cur_lines = []
    for line in prose.splitlines():
        m = re.match(r"^\s*@divert\s*:\s*([A-Za-z0-9_]+)\s*$", line)
        if m:
            if cur_lines:
                segments.append((cur_bucket, "\n".join(cur_lines)))
                cur_lines = []
            cur_bucket = m.group(1)
        else:
            cur_lines.append(line)
    if cur_lines or not segments:
        segments.append((cur_bucket, "\n".join(cur_lines)))
    return segments


def build_tex_and_pdf(
    lean_path: Path,
    tex_out: Path,
    pdf_out: Path,
    font_dir: Path,
    inline_weight: str = "bold",
):
    source = lean_path.read_text(encoding="utf-8")
    chunks = split_literate_lean(source)

    lexer = Lean4Lexer()
    formatter = LatexFormatter(style=Lean4PaperStyle, verboptions="fontsize=\\footnotesize")
    pygments_defs = formatter.get_style_defs()

    meta = {}
    meta_extracted = False
    pre_title_code = []
    buckets = {"main": []}
    active_bucket = "main"

    for kind, content in chunks:
        if kind == "prose":
            if not meta_extracted:
                meta, content = extract_metadata(content)
                meta_extracted = True
            for new_bucket, sub_prose in split_prose_directives(content):
                if new_bucket is not None:
                    active_bucket = new_bucket
                    buckets.setdefault(active_bucket, [])
                # Handle @emit: <bucket> lines inside sub_prose
                sub_parts = re.split(r"(?m)^\s*@emit\s*:\s*([A-Za-z0-9_]+)\s*$", sub_prose)
                # sub_parts alternates: [prose0, emit_name1, prose1, emit_name2, prose2, ...]
                for idx, part in enumerate(sub_parts):
                    if idx % 2 == 1:
                        buckets.setdefault(active_bucket, []).append(("__EMIT__", part))
                    else:
                        rendered = render_prose_to_latex(part)
                        if "@lean-header" in rendered:
                            header_tex = "\n\n".join(pre_title_code)
                            pre_title_code = []
                            rendered = rendered.replace("@lean-header", header_tex)
                        if rendered.strip():
                            buckets.setdefault(active_bucket, []).append(("tex", rendered))
        else:
            rendered = render_code_to_latex(content, formatter, lexer)
            if rendered.strip():
                if not meta_extracted:
                    pre_title_code.append(rendered)
                else:
                    buckets.setdefault(active_bucket, []).append(("tex", rendered))

    def flatten_bucket(name: str, seen=None):
        if seen is None:
            seen = set()
        if name in seen:
            return []
        seen.add(name)
        out = []
        for item_kind, val in buckets.get(name, []):
            if item_kind == "__EMIT__":
                out.extend(flatten_bucket(val, seen))
            else:
                out.append(val)
        return out

    body_parts = flatten_bucket("main")
    if pre_title_code:
        body_parts = pre_title_code + body_parts

    title_lines = []
    maketitle = ""
    if "title" in meta:
        title_lines.append(f"\\title{{\\textbf{{{meta['title']}}}}}")
        if "author" in meta:
            title_lines.append(f"\\author{{{meta['author']}}}")
        title_lines.append(f"\\date{{{meta.get('date', r'\today')}}}")
        maketitle = r"\maketitle"

    weight_cmd = r"\bfseries" if inline_weight == "bold" else ""
    tex_source = (
        LATEX_PREAMBLE_TEMPLATE.replace("__FONT_DIR__", font_dir.resolve().as_posix())
        .replace("__INLINE_WEIGHT__", weight_cmd)
        .replace("__PYGMENTS_DEFS__", pygments_defs)
        .replace("__TITLE_BLOCK__", "\n".join(title_lines))
        .replace("__MAKETITLE__", maketitle)
        .replace("__BODY__", "\n\n".join(body_parts))
    )

    tex_out.parent.mkdir(parents=True, exist_ok=True)
    tex_out.write_text(tex_source, encoding="utf-8")
    print(f"[lean2pdf] Wrote LaTeX to {tex_out}")

    if pdf_out is not None:
        pdf_out.parent.mkdir(parents=True, exist_ok=True)
        work_dir = tex_out.parent
        cmd = [
            "lualatex",
            "-interaction=nonstopmode",
            "-halt-on-error",
            tex_out.name,
        ]
        for pass_num in (1, 2):
            res = subprocess.run(
                cmd,
                cwd=work_dir,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            if res.returncode != 0:
                print(res.stdout[-4000:], file=sys.stderr)
                raise RuntimeError(f"lualatex failed on pass {pass_num}")
        built_pdf = work_dir / (tex_out.stem + ".pdf")
        if built_pdf.resolve() != pdf_out.resolve():
            shutil.move(str(built_pdf), str(pdf_out))
        print(f"[lean2pdf] Built PDF at {pdf_out}")


def main():
    parser = argparse.ArgumentParser(description="Weave a Literate Lean 4 file into LaTeX and PDF.")
    parser.add_argument("lean_file", type=Path, help="Input literate .lean file")
    parser.add_argument("--tex", type=Path, required=True, help="Output .tex file")
    parser.add_argument("--pdf", type=Path, default=None, help="Output .pdf file")
    parser.add_argument(
        "--font-dir",
        type=Path,
        default=Path(__file__).resolve().parent / "fonts",
        help="Directory containing JuliaMono .ttf files",
    )
    parser.add_argument(
        "--inline-weight",
        choices=("regular", "bold"),
        default="bold",
        help="Font weight for inline prose code spans (default: bold; pass 'regular' to revert)",
    )
    args = parser.parse_args()
    build_tex_and_pdf(args.lean_file, args.tex, args.pdf, args.font_dir, args.inline_weight)


if __name__ == "__main__":
    main()
