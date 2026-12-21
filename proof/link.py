#!/usr/bin/env python3
"""link.py <first.ndjson> <second.ndjson> <out.ndjson>

Joins two exports (format lean4export 3.1.0) into one: every record of the first, then the records of the second
with their indices moved past those of the first. A declaration of the second whose name the first declares is
left out (the first's is used), and so is the axiom `sorryAx`: so a theorem that is a hole in the second and is
proved in the first is the first's, proof and all.

Nothing here is trusted. The result is checked as any export is: the Lean kernel, `lake comparator` and the
other checkers go through every declaration of it, and a declaration of the second that does not fit what the
first declares under the same name is an error there.

How the indices are joined: a name of the second that the first has (the same components) gets the first's
index, so that one name has one index; so do the universe levels. An expression of the second gets a new index.
"""
import json
import os
import shutil
import sys

DECLS = ("thm", "def", "opaque", "axiom", "quot", "inductive")


def declared(rec):
    """The name indices a declaration record declares."""
    for kind in DECLS:
        if kind in rec:
            d = rec[kind]
            if kind == "inductive":
                return [t["name"] for t in d["types"]] + [c["name"] for c in d["ctors"]] + [r["name"] for r in d["recs"]]
            return [d["name"]]
    return None


def main():
    first, second, out = sys.argv[1:4]
    names = {}      # (parent index, "s" or "n", component) -> index, as in the output
    parts = {0: None}  # index -> (parent index, component), to spell a name
    levels = {}     # ("param", n) | ("succ", l) | ("max", a, b) | ("imax", a, b) -> index
    have = set()    # the name indices the first declares
    max_n = max_l = 0
    max_e = -1
    n_lines = 0
    with open(first, "rb") as f:
        for raw in f:
            n_lines += 1
            if raw.startswith(b'{"in"'):
                r = json.loads(raw)
                i = r["in"]
                if "str" in r:
                    key = (r["str"]["pre"], "s", r["str"]["str"])
                else:
                    key = (r["num"]["pre"], "n", r["num"]["i"])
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
            elif raw.startswith((b'{"thm"', b'{"def"', b'{"opaque"', b'{"axiom"', b'{"quot"', b'{"inductive"')):
                have.update(declared(json.loads(raw)))
            elif raw.startswith(b'{"meta"') or not raw.strip():
                pass
            else:
                # an expression: its index is after `"ie":`, at the head of the record or at its end
                k = raw.rfind(b'"ie":')
                if k < 0:
                    sys.exit(f"link: a record of {first} that is no name, level, expression or declaration: {raw[:80]!r}")
                j = k + 5
                e = j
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

    # the first, as it is; a copy that shares the blocks where the file system can
    if os.path.exists(out):
        os.remove(out)
    try:
        import subprocess
        subprocess.run(["cp", "--reflink=auto", first, out], check=True)
    except Exception:
        shutil.copyfile(first, out)

    nmap = {0: 0}
    lmap = {0: 0}
    off_e = max_e + 1
    next_n = max_n + 1
    next_l = max_l + 1
    kept = dropped = dropped_sorry = 0
    dump = lambda r: json.dumps(r, sort_keys=True, separators=(",", ":"), ensure_ascii=False)

    def binder(b):
        b["name"] = nmap[b["name"]]
        b["type"] += off_e
        b["body"] += off_e
        if "value" in b:
            b["value"] += off_e

    with open(second, "r", encoding="utf-8") as f, open(out, "a", encoding="utf-8") as o:
        with open(out, "rb") as chk:
            chk.seek(-1, os.SEEK_END)
            if chk.read(1) != b"\n":
                o.write("\n")
        for line in f:
            if not line.strip():
                continue
            r = json.loads(line)
            if "meta" in r:
                continue
            if "in" in r:
                i = r["in"]
                if "str" in r:
                    key = (nmap[r["str"]["pre"]], "s", r["str"]["str"])
                    r["str"]["pre"] = key[0]
                else:
                    key = (nmap[r["num"]["pre"]], "n", r["num"]["i"])
                    r["num"]["pre"] = key[0]
                if key in names:
                    nmap[i] = names[key]
                    continue
                names[key] = nmap[i] = r["in"] = next_n
                parts[next_n] = (key[0], key[2])
                next_n += 1
                o.write(dump(r) + "\n")
            elif "il" in r:
                i = r["il"]
                if "param" in r:
                    r["param"] = nmap[r["param"]]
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
                o.write(dump(r) + "\n")
            elif "ie" in r:
                r["ie"] += off_e
                if "app" in r:
                    r["app"]["fn"] += off_e
                    r["app"]["arg"] += off_e
                elif "const" in r:
                    r["const"]["name"] = nmap[r["const"]["name"]]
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
                    r["proj"]["typeName"] = nmap[r["proj"]["typeName"]]
                    r["proj"]["struct"] += off_e
                elif "bvar" in r or "natVal" in r or "strVal" in r:
                    pass
                else:
                    sys.exit(f"link: an expression of {second} of a kind this script does not know: {line[:120]}")
                o.write(dump(r) + "\n")
            else:
                ds = declared(r)
                if ds is None:
                    sys.exit(f"link: a record of {second} of a kind this script does not know: {line[:120]}")
                mine = [nmap[x] for x in ds]
                if any(x in have for x in mine):
                    if not all(x in have for x in mine):
                        sys.exit(f"link: {spell(mine[0])}: the first export declares a part of this declaration only")
                    dropped += 1
                    continue
                if spell(mine[0]) == "sorryAx":
                    dropped_sorry += 1
                    continue
                have.update(mine)
                kind = next(k for k in DECLS if k in r)
                d = r[kind]
                if kind == "inductive":
                    for t in d["types"]:
                        t["name"] = nmap[t["name"]]
                        t["all"] = [nmap[x] for x in t["all"]]
                        t["ctors"] = [nmap[x] for x in t["ctors"]]
                        t["levelParams"] = [nmap[x] for x in t["levelParams"]]
                        t["type"] += off_e
                    for c in d["ctors"]:
                        c["name"] = nmap[c["name"]]
                        c["induct"] = nmap[c["induct"]]
                        c["levelParams"] = [nmap[x] for x in c["levelParams"]]
                        c["type"] += off_e
                    for rec in d["recs"]:
                        rec["name"] = nmap[rec["name"]]
                        rec["all"] = [nmap[x] for x in rec["all"]]
                        rec["levelParams"] = [nmap[x] for x in rec["levelParams"]]
                        rec["type"] += off_e
                        for rule in rec["rules"]:
                            rule["ctor"] = nmap[rule["ctor"]]
                            rule["rhs"] += off_e
                else:
                    d["name"] = nmap[d["name"]]
                    d["levelParams"] = [nmap[x] for x in d["levelParams"]]
                    d["type"] += off_e
                    if "value" in d:
                        d["value"] += off_e
                    if "all" in d:
                        d["all"] = [nmap[x] for x in d["all"]]
                kept += 1
                o.write(dump(r) + "\n")
    print(f"link: {second}: {kept} declarations added, {dropped} left out (declared in the first), "
          f"{dropped_sorry} axiom sorryAx left out", file=sys.stderr)
    print(f"link: {out}: {os.path.getsize(out)} bytes", file=sys.stderr)


if __name__ == "__main__":
    main()
