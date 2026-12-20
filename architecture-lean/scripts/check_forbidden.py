#!/usr/bin/env python3
"""Reject forbidden Lean proof shortcuts in all project *.lean files.

The scanner strips Lean line comments, nested block comments (including doc
comments), quoted identifiers (`«...»`), character literals, raw strings,
standard string literals, and the literal text of interpolated strings before
searching for the whole-word tokens:

    axiom, sorry, sorryAx, admit, native_decide, ofReduceBool

Interpolation expressions inside `s!"..."` / `m!"..."` are scanned as code, so
a shortcut cannot hide inside `{...}`. The scanner also catches direct
references to `sorryAx` and `ofReduceBool` (the axiom behind `native_decide`).
Identifiers such as `my_sorry_free` are not flagged because matching uses word
boundaries.
"""
from __future__ import annotations

import os
import re
import sys
import tempfile
from pathlib import Path

FORBIDDEN = re.compile(r"\b(axiom|sorry|sorryAx|admit|native_decide|ofReduceBool)\b")
CHAR_LITERAL = re.compile(
    r"'(?:\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|u\{[0-9A-Fa-f]+\}|.)|[^'\\\n])'"
)


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'!?"


def strip_lean_comments_and_strings(source: str) -> str:
    """Replace comments and string/character literals with spaces.

    Newlines are preserved so line numbers in findings remain accurate.
    """
    out: list[str] = []
    n = len(source)

    def blank(segment: str) -> None:
        for ch in segment:
            out.append("\n" if ch == "\n" else " ")

    def code(i: int, stop_on_close_brace: bool = False) -> int:
        brace_depth = 0
        # True when the previous significant token ended in `!` (e.g. the
        # prefix of `s! "..."`); whitespace and comments do not clear it.
        bang_before = False
        while i < n:
            ch = source[i]
            nxt = source[i + 1] if i + 1 < n else ""

            if stop_on_close_brace and ch == "}" and brace_depth == 0:
                out.append(" ")
                return i + 1

            # Nested block comment, including /-- documentation comments.
            if ch == "/" and nxt == "-":
                depth = 1
                blank("/-")
                i += 2
                while i < n and depth > 0:
                    if source[i] == "/" and i + 1 < n and source[i + 1] == "-":
                        depth += 1
                        blank("/-")
                        i += 2
                    elif source[i] == "-" and i + 1 < n and source[i + 1] == "/":
                        depth -= 1
                        blank("-/")
                        i += 2
                    else:
                        blank(source[i])
                        i += 1
                continue

            # Line comment.
            if ch == "-" and nxt == "-":
                while i < n and source[i] != "\n":
                    blank(source[i])
                    i += 1
                continue

            # Quoted identifier «...»: opaque token, even if it contains
            # braces, quotes, comment markers, or forbidden-looking words.
            if ch == "«":
                close = source.find("»", i + 1)
                if close == -1:
                    out.append(ch)
                    bang_before = False
                    i += 1
                else:
                    segment = source[i:close + 1]
                    blank(segment)
                    # Preserve the possibility of an interpolator prefix that
                    # is itself a quoted identifier ending in `!`.
                    bang_before = close > i + 1 and source[close - 1] == "!"
                    i = close + 1
                continue

            # Character literal (e.g. '"', '\n', '\u{41}').
            if ch == "'" and (i == 0 or not _is_ident_char(source[i - 1])):
                match = CHAR_LITERAL.match(source, i)
                if match is not None:
                    blank(match.group(0))
                    i = match.end()
                    bang_before = False
                    continue

            # Raw string: r"..." or r#"..."# (with any matching hash count).
            if ch == "r" and (i == 0 or not _is_ident_char(source[i - 1])):
                j = i + 1
                while j < n and source[j] == "#":
                    j += 1
                if j < n and source[j] == '"':
                    hashes = j - i - 1
                    i = j + 1
                    closing = '"' + "#" * hashes
                    end = source.find(closing, i)
                    if end == -1:
                        blank(source[i:])
                        i = n
                    else:
                        blank(source[i:end + len(closing)])
                        i = end + len(closing)
                    bang_before = False
                    continue

            # Whitespace and comments are trivia: keep `bang_before` intact so
            # `s! "..."` / `s! /- gap -/ "..."` are recognized as interpolated.
            if ch.isspace():
                out.append(ch)
                i += 1
                continue

            # Interpolated string: keep scanning {...} expressions as code.
            if ch == '"' and bang_before:
                out.append(" ")
                i += 1
                while i < n:
                    c = source[i]
                    if c == "\\":
                        blank(source[i:i + 2])
                        i += 2
                    elif c == '"':
                        out.append(" ")
                        i += 1
                        break
                    elif c == "{":
                        # Every `{` starts an interpolation expression. In
                        # particular, Lean treats `{{ ... }}` as an outer
                        # interpolation containing a nested `{ ... }` expression
                        # (e.g. record syntax), so do not special-case `{{`.
                        out.append(" ")
                        i += 1
                        i = code(i, stop_on_close_brace=True)
                    elif c == "}":
                        out.append(" ")
                        i += 1
                    else:
                        blank(c)
                        i += 1
                bang_before = False
                continue

            # Standard string literal.
            if ch == '"':
                out.append(" ")
                i += 1
                while i < n:
                    c = source[i]
                    if c == "\\":
                        blank(source[i:i + 2])
                        i += 2
                    elif c == '"':
                        out.append(" ")
                        i += 1
                        break
                    else:
                        blank(c)
                        i += 1
                bang_before = False
                continue

            if stop_on_close_brace:
                if ch == "{":
                    brace_depth += 1
                elif ch == "}":
                    brace_depth -= 1

            out.append(ch)
            i += 1
            bang_before = ch == "!"
        return i

    code(0)
    return "".join(out)


def scan_source(path: str, source: str) -> list[tuple[str, int, str]]:
    stripped = strip_lean_comments_and_strings(source)
    findings: list[tuple[str, int, str]] = []
    for lineno, line in enumerate(stripped.splitlines(), start=1):
        for match in FORBIDDEN.finditer(line):
            findings.append((path, lineno, match.group(1)))
    return findings


def lean_files(root: Path) -> list[Path]:
    files: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames if d not in {".lake", ".git", "__pycache__"}]
        for name in sorted(filenames):
            if name.endswith(".lean"):
                files.append(Path(dirpath) / name)
    return sorted(files)


def self_test() -> int:
    bad = r'''
-- sorry in a line comment is fine
/- nested /- axiom -/ still a comment: admit -/
def message := "sorry axiom admit native_decide"
def rawDoc := r#"quote " and -- not comment: sorry"#
def quotedChar := '"'
def my_sorry_free_identifier := 1
theorem t1 : True := by sorry
theorem t2 : True := by
  first | admit | trivial
private axiom badAxiom : False
example : 1 = 1 := by native_decide
def badChar : Char := '"'
theorem t3 : True := by sorry
def interp := s!"value {by sorry : String}"
theorem t4 : False := sorryAx False true
def viaReduce : Bool := Lean.ofReduceBool "x" true
def spacedInterp := s! "value {(by sorry : String)}"
def spacedInterp2 := s! "{sorryAx String true}"
def commentInterp := s! /- gap -/ "value {(by sorry : String)}"
def newlineInterp := s!
  "value {(by sorry : String)}"
def lineCommentInterp := s! -- gap
  "value {sorryAx String true}"
def nestedBraceInterp := s! "{{ (⟨0⟩ : Foo) with x := (by sorry : Nat) }}"
def «}» : Nat := 1
def guillemetInterp := s! "{ «}» + (by sorry : Nat) }"
'''
    findings = scan_source("<self-test-bad>", bad)
    tokens = [token for _, _, token in findings]
    expected_tokens = [
        "sorry", "admit", "axiom", "native_decide", "sorry", "sorry",
        "sorryAx", "ofReduceBool", "sorry", "sorryAx", "sorry",
        "sorry", "sorryAx", "sorry", "sorry",
    ]
    if tokens != expected_tokens:
        print(
            f"self-test failed: expected tokens {expected_tokens}, got {findings}",
            file=sys.stderr,
        )
        return 1
    good = r'''
-- axiom sorry admit native_decide in prose
/-! Documentation mentioning `sorry` and `axiom` and `native_decide`. -/
def axiomCount := 10
def quotedChar : Char := '"'
def rawDoc := r#"a "quoted" word: sorry axiom admit native_decide"#
def message := "sorry axiom admit native_decide"
def interp := s!"value {1 + 1}"
def spacedClean := s! "value {("sorry")}"
def commentClean := s! /- gap -/ "value {1 + 1}"
def nestedClean := s! "{{ (⟨0⟩ : Foo) with x := 1 }}"
def «sorry» : Nat := 1
def guillemetClean := s! "{ «}» + 1 }"
theorem clean : True := by trivial
'''
    clean_findings = scan_source("<self-test-good>", good)
    if clean_findings:
        print(f"self-test failed on clean input: {clean_findings}", file=sys.stderr)
        return 1
    # Also verify on-disk scanning behaviour with a temporary directory.
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Bad.lean"
        path.write_text(bad, encoding="utf-8")
        found = [
            f
            for p in lean_files(Path(tmp))
            for f in scan_source(str(p), p.read_text(encoding="utf-8"))
        ]
        if [token for _, _, token in found] != expected_tokens:
            print(f"self-test failed on-disk: expected {expected_tokens}, got {found}", file=sys.stderr)
            return 1
    print(
        f"self-test passed: {len(expected_tokens)} forbidden tokens detected; "
        "comments/strings/char/raw literals handled; interpolation expressions scanned"
    )
    return 0


def main(argv: list[str]) -> int:
    if len(argv) > 1 and argv[1] == "--self-test":
        return self_test()
    root = Path(argv[1]).resolve() if len(argv) > 1 else Path(__file__).resolve().parent.parent
    files = lean_files(root)
    all_findings: list[tuple[str, int, str]] = []
    for path in files:
        all_findings.extend(scan_source(str(path.relative_to(root)), path.read_text(encoding="utf-8")))
    if all_findings:
        print(f"forbidden proof shortcuts found in {len(all_findings)} place(s):", file=sys.stderr)
        for path, lineno, token in all_findings:
            print(f"  {path}:{lineno}: {token}", file=sys.stderr)
        return 1
    print(f"scanned {len(files)} Lean files; no axiom/sorry/sorryAx/admit/native_decide/ofReduceBool in code")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
