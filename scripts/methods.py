#!/usr/bin/env python3
"""The index of proof methods: METHODS.tsv, its rendering METHODS.md, a check and a search.

  python3 scripts/methods.py gen    [--root DIR]     write METHODS.md
  python3 scripts/methods.py check  [--root DIR]     exit 1 when a row does not resolve, when METHODS.md
                                                     is not the generated file, or when a module that
                                                     declares a tactic or command has no row and is not
                                                     in scripts/methods-unregistered.txt
  python3 scripts/methods.py record [--root DIR]     rewrite scripts/methods-unregistered.txt; entries
                                                     are only ever removed unless --grow is given
  python3 scripts/methods.py find WORD... [--root DIR]...   rows by words of the goal and its synonyms

Columns of METHODS.tsv: id, family, goal (what the reader wants to prove), synonyms (comma-separated),
entry, document, example, status (stable or experimental). `-` is empty.

An entry is `path#name`. The name is a declaration, or the leading token of a tactic or command, that
occurs in the file; `*` stands for the whole module and an empty name for a directory. A path
`package:path` lies in a package beside this repository; it is checked when that checkout exists.
"""
import os
import re
import subprocess
import sys

COLS = ["id", "family", "goal", "synonyms", "entry", "document", "example", "status"]
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GITHUB = "https://github.com/spitters/"
HEAD = re.compile(r'^(?:@\[[^\]]*\] *)?(?:scoped )?(?:syntax|macro|elab)\b')
KIND = re.compile(r':\s*(?:tactic|command)\b')
SKIP = re.compile(r'(Test|Tests|Draft|Skeleton|Demo|Examples?)(/|\.lean$)')
STOP = {"a", "an", "the", "of", "to", "in", "is", "and", "or", "for", "with", "by", "that", "how", "at",
        "most", "from", "on", "as", "it", "its", "into", "makes", "using"}


def rows(root):
    with open(os.path.join(root, "METHODS.tsv"), encoding="utf-8") as f:
        lines = f.read().rstrip("\n").split("\n")
    if lines[0].split("\t") != COLS:
        sys.exit("METHODS.tsv: the header line is not " + " ".join(COLS))
    out = []
    for n, line in enumerate(lines[1:], 2):
        cells = line.split("\t")
        if len(cells) != len(COLS):
            sys.exit(f"METHODS.tsv:{n}: {len(cells)} columns, expected {len(COLS)}")
        out.append(dict(zip(COLS, cells), line=n))
    return out


def locate(root, path):
    """(file, checkable): the file of a path, and whether its repository is present."""
    if ":" in path:
        pkg, rest = path.split(":", 1)
        base = os.path.join(os.path.dirname(root), pkg)
        return os.path.join(base, rest), os.path.isdir(base)
    return os.path.join(root, path), True


def declares(text, name):
    n = re.escape(name)
    return bool(re.search(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|partial)\s+)*'
                          r'(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+(?:[\w.]*\.)?'
                          + n + r'(?![\w.\'])', text, re.M)
                or re.search(r'^(?:@\[[^\]]*\]\s*)?(?:scoped )?(?:syntax|macro|elab)\b[^\n]*"' + n + r'\s*"', text, re.M))


def declares_tactic(text):
    """Whether the text has a `syntax`, `macro` or `elab` command for a tactic or a command."""
    lines = text.split("\n")
    for i, line in enumerate(lines):
        if HEAD.match(line):
            j = i + 1
            while j < len(lines) and j < i + 8 and lines[j][:1] in (" ", "\t"):
                j += 1
            if KIND.search(" ".join(lines[i:j]).split("=>")[0]):
                return True
    return False


def tactic_modules(root):
    files = subprocess.run(["git", "-C", root, "ls-files", "*.lean"], capture_output=True, text=True).stdout.split()
    out = []
    for f in files:
        p = os.path.join(root, f)
        if SKIP.search(f) or not os.path.exists(p):
            continue
        with open(p, encoding="utf-8", errors="replace") as h:
            if declares_tactic(h.read()):
                out.append(f)
    return out


def link(root, path):
    if ":" in path:
        pkg, rest = path.split(":", 1)
        branch = "master" if pkg == "catcrypt-compiler" else "main"
        return f"{GITHUB}{pkg}/blob/{branch}/{rest}"
    return path


def render(root, rs):
    out = ["# Methods by goal", "",
           "Each entry names what one wants to prove and the declaration to start from. The file is generated",
           "from `METHODS.tsv` by `scripts/methods.py gen`; `scripts/methods.py find <words>` searches the goals",
           "and their synonyms.", ""]
    if os.path.realpath(root) != os.path.realpath(HERE):
        out[-1:] = ["The methods of the library CatCrypt-core are in its own index, "
                    "[METHODS.md](../CatCrypt-core/METHODS.md); the search covers both.", ""]
    fams = []
    for r in rs:
        if r["family"] not in fams:
            fams.append(r["family"])
    for fam in fams:
        out += [f"## {fam}", ""]
        for r in (r for r in rs if r["family"] == fam):
            path, name = r["entry"].split("#", 1)
            label = name if name not in ("", "*") else os.path.basename(path.rstrip("/")).removesuffix(".lean")
            s = f"- **{r['goal'][0].upper() + r['goal'][1:]}**: [`{label}`]({link(root, path)})"
            more = [f"[{t}]({link(root, r[c])})" for c, t in (("document", "document"), ("example", "example")) if r[c] != "-"]
            if more:
                s += ", " + ", ".join(more)
            if r["status"] == "experimental":
                s += " (experimental)"
            out.append(s + ".")
            out.append(f"  Also: {r['synonyms']}.")
        out.append("")
    return "\n".join(out)


def check(root):
    rs, bad, seen = rows(root), [], set()
    for r in rs:
        at = f"METHODS.tsv:{r['line']}: {r['id']}"
        if r["id"] in seen:
            bad.append(f"{at}: duplicate id")
        seen.add(r["id"])
        if r["status"] not in ("stable", "experimental"):
            bad.append(f"{at}: status {r['status']}")
        if "-" in (r["goal"], r["synonyms"]):
            bad.append(f"{at}: a goal and synonyms are required")
        if "#" not in r["entry"]:
            bad.append(f"{at}: the entry has no `#`")
            continue
        path, name = r["entry"].split("#", 1)
        f, here = locate(root, path)
        if here:
            if name == "":
                if not os.path.isdir(f):
                    bad.append(f"{at}: no directory {path}")
            elif not os.path.isfile(f):
                bad.append(f"{at}: no file {path}")
            elif name != "*":
                with open(f, encoding="utf-8") as h:
                    if not declares(h.read(), name):
                        bad.append(f"{at}: {path} does not declare {name}")
        for c in ("document", "example"):
            if r[c] != "-":
                f, here = locate(root, r[c])
                if here and not os.path.isfile(f):
                    bad.append(f"{at}: no {c} {r[c]}")
    md = os.path.join(root, "METHODS.md")
    if not os.path.exists(md) or open(md, encoding="utf-8").read() != render(root, rs):
        bad.append("METHODS.md is out of date: run scripts/methods.py gen")
    known = {l.strip() for l in open(os.path.join(root, "scripts/methods-unregistered.txt"), encoding="utf-8")}
    entries = {r["entry"].split("#")[0] for r in rs}
    for f in tactic_modules(root):
        if f not in entries and f not in known:
            bad.append(f"{f} declares a tactic or command and no row of METHODS.tsv names it as entry; "
                       "add a row, or a line in scripts/methods-unregistered.txt when it is part of a registered method")
    print("\n".join(bad) if bad else f"methods: {len(rs)} rows resolve")
    return 1 if bad else 0


def record(root, grow):
    p = os.path.join(root, "scripts/methods-unregistered.txt")
    entries = {r["entry"].split("#")[0] for r in rows(root)}
    now = [f for f in tactic_modules(root) if f not in entries]
    if os.path.exists(p) and not grow:
        old = {l.strip() for l in open(p, encoding="utf-8")}
        now = [f for f in now if f in old]
    with open(p, "w", encoding="utf-8") as h:
        h.write("".join(f + "\n" for f in sorted(now)))
    print(f"recorded {len(now)} modules")
    return 0


def stem(w):
    for s in ("ations", "ation", "ings", "ing", "ies", "ity", "ed", "es", "s"):
        if w.endswith(s) and len(w) - len(s) >= 4:
            return w[:len(w) - len(s)]
    return w


def words(t):
    return {stem(w) for w in re.findall(r"[a-z0-9]+", t.lower()) if w not in STOP}


def find(roots, query):
    q, hits = words(" ".join(query)), []
    for root in roots:
        for r in rows(root):
            goal, syn = words(r["goal"] + " " + r["id"]), words(r["synonyms"])
            score = sum(3 if w in goal else 2 if w in syn else 1 if any(len(w) > 4 and (x.startswith(w) or w.startswith(x))
                        for x in goal | syn if len(x) > 4) else 0 for w in q)
            if score:
                hits.append((score, os.path.basename(root), r))
    hits.sort(key=lambda h: -h[0])
    for score, repo, r in hits[:6]:
        print(f"{r['goal']}\n    {repo}/{r['entry']}" + (f"\n    document: {r['document']}" if r["document"] != "-" else ""))
    if not hits:
        print("no method matches; the families are: " + ", ".join(sorted({r["family"] for x in roots for r in rows(x)})))
    return 0 if hits else 1


def main():
    args, roots = sys.argv[1:], []
    while "--root" in args:
        i = args.index("--root")
        roots.append(os.path.abspath(args[i + 1]))
        del args[i:i + 2]
    roots = roots or [HERE]
    grow = "--grow" in args
    args = [a for a in args if a != "--grow"]
    if args[:1] == ["gen"]:
        for r in roots:
            with open(os.path.join(r, "METHODS.md"), "w", encoding="utf-8") as h:
                h.write(render(r, rows(r)))
        return 0
    if args[:1] == ["check"]:
        return max(check(r) for r in roots)
    if args[:1] == ["record"]:
        return max(record(r, grow) for r in roots)
    if args[:1] == ["find"] and len(args) > 1:
        return find(roots, args[1:])
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
