#!/usr/bin/env python3
"""link.py <first.ndjson> <second.ndjson> <out.ndjson>

Joins two exports (format lean4export 3.1.0) into one: every record of the first, byte for byte, then what the
second adds. A declaration of the second whose name the first declares is left out (the first's is used), and so
is the axiom `sorryAx`: so a theorem that is a hole in the second and is proved in the first is the first's,
proof and all. Of the names, universe levels and expressions of the second, only those that a kept declaration
reaches are written, with new indices after the first's; a name or a level that the first has keeps the first's
index.

Nothing here is trusted. The result is checked as any export is: the Lean kernel, `lake comparator` and the
other checkers go through every declaration of it, and a declaration of the second that does not fit what the
first declares under the same name is an error there.
"""
import json
import os
import subprocess
import sys

DECLS = ("thm", "def", "opaque", "axiom", "quot", "inductive")
HEADS = (b'{"thm"', b'{"def"', b'{"opaque"', b'{"axiom"', b'{"quot"', b'{"inductive"')


def declared(rec):
    """The name indices a declaration record declares."""
    for kind in DECLS:
        if kind in rec:
            d = rec[kind]
            if kind == "inductive":
                return [t["name"] for t in d["types"]] + [c["name"] for c in d["ctors"]] + [r["name"] for r in d["recs"]]
            return [d["name"]]
    return None


def children(r):
    """The expression indices an expression record points to."""
    if "app" in r:
        return (r["app"]["fn"], r["app"]["arg"])
    for k in ("lam", "forallE"):
        if k in r:
            return (r[k]["type"], r[k]["body"])
    if "letE" in r:
        return (r["letE"]["type"], r["letE"]["value"], r["letE"]["body"])
    if "proj" in r:
        return (r["proj"]["struct"],)
    return ()


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__.split("\n")[0])
    first, second, out = sys.argv[1:4]

    # ---- the first export: its names, levels and declared names, and how many expressions it has
    names = {}        # (parent index, "s" or "n", component) -> index
    parts = {0: None}  # index -> (parent index, component), to spell a name
    levels = {}       # ("param", n) | ("succ", l) | ("max", a, b) | ("imax", a, b) -> index
    have = set()      # the name indices the first declares
    max_n = max_l = 0
    max_e = -1
    n_lines = 0
    with open(first, "rb") as f:
        for raw in f:
            n_lines += 1
            if raw.startswith(b'{"in"'):
                r = json.loads(raw)
                i = r["in"]
                key = (r["str"]["pre"], "s", r["str"]["str"]) if "str" in r else (r["num"]["pre"], "n", r["num"]["i"])
                names[key] = i
                parts[i] = (key[0], key[2])
                max_n = max(max_n, i)
            elif raw.startswith(b'{"il"'):
                r = json.loads(raw)
                i = r["il"]
                if "param" in r:
                    key = ("param", r["param"])
                elif "succ" in r:
                    key = ("succ", r["succ"])
                elif "max" in r:
                    key = ("max",) + tuple(r["max"])
                else:
                    key = ("imax",) + tuple(r["imax"])
                levels[key] = i
                max_l = max(max_l, i)
            elif raw.startswith(HEADS):
                have.update(declared(json.loads(raw)))
            elif raw.startswith(b'{"meta"') or not raw.strip():
                pass
            else:
                k = raw.rfind(b'"ie":')
                if k < 0:
                    sys.exit(f"link: a record of {first} that is no name, level, expression or declaration: {raw[:80]!r}")
                j = e = k + 5
                while raw[e:e + 1].isdigit():
                    e += 1
                max_e = max(max_e, int(raw[j:e]))
    print(f"link: {first}: {n_lines} records, {max_n} names, {max_l} levels, {max_e + 1} expressions, "
          f"{len(have)} declared names", file=sys.stderr)

    def spell(i):
        out_parts = []
        while i:
            pre, comp = parts[i]
            out_parts.append(str(comp))
            i = pre
        return ".".join(reversed(out_parts))

    # ---- the second export, read whole
    recs = []
    with open(second, "r", encoding="utf-8") as f:
        for line in f:
            if line.strip():
                r = json.loads(line)
                if "meta" not in r:
                    recs.append(r)

    # names of the second: the first's index where the first has the name, else a number below zero for now
    nmap = {0: 0}
    fresh = -1
    new_names = {}    # the number below zero -> the record
    for r in recs:
        if "in" in r:
            i = r["in"]
            if "str" in r:
                key = (nmap[r["str"]["pre"]], "s", r["str"]["str"])
            else:
                key = (nmap[r["num"]["pre"]], "n", r["num"]["i"])
            if key in names:
                nmap[i] = names[key]
            else:
                names[key] = nmap[i] = fresh
                parts[fresh] = (key[0], key[2])
                new_names[fresh] = r
                fresh -= 1

    # which declarations are kept
    kept = []
    dropped = dropped_sorry = 0
    for r in recs:
        ds = declared(r)
        if ds is None:
            continue
        mine = [nmap[x] for x in ds]
        if any(x in have for x in mine):
            if not all(x in have for x in mine):
                sys.exit(f"link: {spell(mine[0])}: the first export declares a part of this declaration only")
            dropped += 1
        elif spell(mine[0]) == "sorryAx":
            dropped_sorry += 1
        else:
            kept.append(r)
            have.update(mine)
    kept_ids = {id(r) for r in kept}

    # what the kept declarations reach
    by_e = {}
    by_l = {}
    for r in recs:
        if "ie" in r:
            by_e[r["ie"]] = r
        elif "il" in r:
            by_l[r["il"]] = r
    use_e = set()
    use_l = set()
    use_n = set()
    stack = []

    def root(e):
        if e not in use_e:
            use_e.add(e)
            stack.append(e)

    for r in kept:
        kind = next(k for k in DECLS if k in r)
        d = r[kind]
        if kind == "inductive":
            for t in d["types"]:
                use_n.update([t["name"], *t["all"], *t["ctors"], *t["levelParams"]])
                root(t["type"])
            for c in d["ctors"]:
                use_n.update([c["name"], c["induct"], *c["levelParams"]])
                root(c["type"])
            for rec in d["recs"]:
                use_n.update([rec["name"], *rec["all"], *rec["levelParams"]])
                root(rec["type"])
                for rule in rec["rules"]:
                    use_n.add(rule["ctor"])
                    root(rule["rhs"])
        else:
            use_n.update([d["name"], *d["levelParams"], *d.get("all", [])])
            root(d["type"])
            if "value" in d:
                root(d["value"])
    while stack:
        r = by_e[stack.pop()]
        for c in children(r):
            if c not in use_e:
                use_e.add(c)
                stack.append(c)
        if "const" in r:
            use_n.add(r["const"]["name"])
            use_l.update(r["const"]["us"])
        elif "sort" in r:
            use_l.add(r["sort"])
        elif "proj" in r:
            use_n.add(r["proj"]["typeName"])
        else:
            for k in ("lam", "forallE", "letE"):
                if k in r:
                    use_n.add(r[k]["name"])
    todo = [x for x in use_l if x]
    while todo:
        r = by_l[todo.pop()]
        if "param" in r:
            use_n.add(r["param"])
        else:
            for c in ([r["succ"]] if "succ" in r else r.get("max", r.get("imax", []))):
                if c and c not in use_l:
                    use_l.add(c)
                    todo.append(c)
    # the prefixes of a used name are used
    by_n = {r["in"]: r for r in recs if "in" in r}
    todo = [x for x in use_n if x]
    while todo:
        r = by_n[todo.pop()]
        pre = r["str"]["pre"] if "str" in r else r["num"]["pre"]
        if pre and pre not in use_n:
            use_n.add(pre)
            todo.append(pre)

    # ---- the joined export: the first as it is, then what the second adds
    if os.path.exists(out):
        os.remove(out)
    subprocess.run(["cp", "--reflink=auto", first, out], check=True)
    dump = lambda r: json.dumps(r, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    next_n, next_l, next_e = max_n + 1, max_l + 1, max_e + 1
    final_n = {0: 0}   # index in the second -> index in the output
    lmap = {0: 0}
    emap = {}
    added_n = added_l = added_e = 0

    def binder(b):
        b["name"] = final_n[b["name"]]
        b["type"] = emap[b["type"]]
        b["body"] = emap[b["body"]]
        if "value" in b:
            b["value"] = emap[b["value"]]

    with open(out, "a", encoding="utf-8") as o:
        with open(out, "rb") as chk:
            if os.path.getsize(out):
                chk.seek(-1, os.SEEK_END)
                if chk.read(1) != b"\n":
                    o.write("\n")
        for r in recs:
            if "in" in r:
                i = r["in"]
                if i not in use_n:
                    continue
                m = nmap[i]
                if m >= 0:
                    final_n[i] = m
                    continue
                if "str" in r:
                    r["str"]["pre"] = final_n[r["str"]["pre"]]
                else:
                    r["num"]["pre"] = final_n[r["num"]["pre"]]
                final_n[i] = r["in"] = next_n
                next_n += 1
                added_n += 1
                o.write(dump(r) + "\n")
            elif "il" in r:
                i = r["il"]
                if i not in use_l:
                    continue
                if "param" in r:
                    r["param"] = final_n[r["param"]]
                    key = ("param", r["param"])
                elif "succ" in r:
                    r["succ"] = lmap[r["succ"]]
                    key = ("succ", r["succ"])
                elif "max" in r:
                    r["max"] = [lmap[x] for x in r["max"]]
                    key = ("max",) + tuple(r["max"])
                else:
                    r["imax"] = [lmap[x] for x in r["imax"]]
                    key = ("imax",) + tuple(r["imax"])
                if key in levels:
                    lmap[i] = levels[key]
                    continue
                levels[key] = lmap[i] = r["il"] = next_l
                next_l += 1
                added_l += 1
                o.write(dump(r) + "\n")
            elif "ie" in r:
                i = r["ie"]
                if i not in use_e:
                    continue
                if "app" in r:
                    r["app"]["fn"] = emap[r["app"]["fn"]]
                    r["app"]["arg"] = emap[r["app"]["arg"]]
                elif "const" in r:
                    r["const"]["name"] = final_n[r["const"]["name"]]
                    r["const"]["us"] = [lmap[x] for x in r["const"]["us"]]
                elif "sort" in r:
                    r["sort"] = lmap[r["sort"]]
                elif "lam" in r:
                    binder(r["lam"])
                elif "forallE" in r:
                    binder(r["forallE"])
                elif "letE" in r:
                    binder(r["letE"])
                elif "proj" in r:
                    r["proj"]["typeName"] = final_n[r["proj"]["typeName"]]
                    r["proj"]["struct"] = emap[r["proj"]["struct"]]
                elif "bvar" in r or "natVal" in r or "strVal" in r:
                    pass
                else:
                    sys.exit(f"link: an expression of {second} of a kind this script does not know: {r}")
                emap[i] = r["ie"] = next_e
                next_e += 1
                added_e += 1
                o.write(dump(r) + "\n")
            elif id(r) in kept_ids:
                kind = next(k for k in DECLS if k in r)
                d = r[kind]
                if kind == "inductive":
                    for t in d["types"]:
                        t["name"] = final_n[t["name"]]
                        t["all"] = [final_n[x] for x in t["all"]]
                        t["ctors"] = [final_n[x] for x in t["ctors"]]
                        t["levelParams"] = [final_n[x] for x in t["levelParams"]]
                        t["type"] = emap[t["type"]]
                    for c in d["ctors"]:
                        c["name"] = final_n[c["name"]]
                        c["induct"] = final_n[c["induct"]]
                        c["levelParams"] = [final_n[x] for x in c["levelParams"]]
                        c["type"] = emap[c["type"]]
                    for rec in d["recs"]:
                        rec["name"] = final_n[rec["name"]]
                        rec["all"] = [final_n[x] for x in rec["all"]]
                        rec["levelParams"] = [final_n[x] for x in rec["levelParams"]]
                        rec["type"] = emap[rec["type"]]
                        for rule in rec["rules"]:
                            rule["ctor"] = final_n[rule["ctor"]]
                            rule["rhs"] = emap[rule["rhs"]]
                else:
                    d["name"] = final_n[d["name"]]
                    d["levelParams"] = [final_n[x] for x in d["levelParams"]]
                    d["type"] = emap[d["type"]]
                    if "value" in d:
                        d["value"] = emap[d["value"]]
                    if "all" in d:
                        d["all"] = [final_n[x] for x in d["all"]]
                o.write(dump(r) + "\n")
    print(f"link: {second}: {len(kept)} declarations added, {dropped} left out (declared in the first), "
          f"{dropped_sorry} axiom sorryAx left out", file=sys.stderr)
    print(f"link: added {added_n} names, {added_l} levels, {added_e} expressions; the joined export has {next_e} "
          f"expressions", file=sys.stderr)
    print(f"link: {out}: {os.path.getsize(out)} bytes", file=sys.stderr)


if __name__ == "__main__":
    main()
