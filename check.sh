#!/bin/bash
# check.sh [--incremental] [--jobs=N] [--lean-kernel] [--out=<folder>] [--config=<file>]
#
# Checks the theorem of this repository, from its Lean source to two further checkers (VERIFY.md), and with it the
# additional theorem, if check.conf names one (its lines also-...): the same steps, one build, one export. What it holds the
# tree against is written in check.conf: the statement, the files a reader reads, Lean's version, and the two projects
# the statement is written with (con-leche and Kraken: an address and a commit, or a folder and its hash; without a
# line for Kraken its files count as this repository's).
#   1. binary      a copy of checker/bin/doppio is made; its sha256 is the one that check.conf names. This copy is run;
#   2. build       `lake build`, from nothing: Lean checks every proof, and warns of no `sorry`. The two projects are
#                  those of check.conf;
#   3. statement   Lean reads the statement written in check.conf, in which {sha256} stands for the sha256 of
#                  step 1, in a file that imports only statement-imports. The files of this repository that this
#                  file sees, as Lake lists them, are exactly those of statement-reads (what a reader reads) and of
#                  statement-data (the bytes of the binary: files whose compiled form hands on constants and nothing
#                  that could change how another file is read). Lean also says which axioms the theorem rests on:
#                  propext, Quot.sound, Classical.choice and no other. The additional theorem's statement is read in
#                  a file of its own, which may see the files of also-reads too; the main statement is read without them;
#   4. export      `leanexport`: the theorem (both theorems) and everything the proof rests on, as the terms a kernel
#                  checks, in one file. The file holds the theorem, and its axioms are again those three and no other;
#   5. con-leche   con-leche, built from the commit that check.conf names, checks every declaration of the export
#                  (its default call);
#   6. comparison  con-leche compares the two: the theorem of the export has the statement of step 3, over the same
#                  definitions (`--compare`; both theorems in one call, so both speak of one and the same constant
#                  for the binary's bytes). So nothing that another file declares can change how it is read;
#   7. doppio        the copy of checker/bin/doppio, the program the theorem is about, checks every declaration of
#                  the export. The file on the disk is still that of step 1.
# 7 runs beside 5 and 6. With --lean-kernel, a step 8: the Lean kernel once more, on the export
# (`leanchecker --from-export`, one thread).
#
# --incremental   go on from compiled files that are there (without it the script refuses to start when it finds
#                 any, so that a passing run is a build from nothing; the last line says which of the two it was).
#                 With it, what lies in .lake is trusted: only a run without it is a check of the source.
# --jobs=N        con-leche's worker threads (its default: one per hardware thread; fewer threads, less memory). With
#                 more than one it can fail to answer on a file that one worker rejects: then --jobs=1.
# --out=<folder>  where the logs and the export go: a folder that does not exist yet (default: check-out-<time>
#                 in this repository). Nothing is removed at the end.
# --config=<file> another check.conf.
# Exit status: 0 every step passed. 1 a step refuses. 3 nothing refuses, and a checker did not accept (it declined
# or gave up). 2 a usage or tool error.
set -uf -o pipefail
unset ELAN_TOOLCHAIN CDPATH LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false
caller=$PWD
top=$(cd "$(dirname "$0")" && pwd)
incremental=0; kernel=0; jobs=(); out=""; conf=$top/check.conf
for a in "$@"; do
  case "$a" in
    --incremental) incremental=1 ;;
    --lean-kernel) kernel=1 ;;
    --jobs=*) jobs=("$a") ;;
    --out=*) out=${a#--out=}; case "$out" in /*) ;; *) out=$caller/$out ;; esac ;;
    --config=*) conf=${a#--config=}; case "$conf" in /*) ;; *) conf=$caller/$conf ;; esac ;;
    *) echo "check: unknown argument $a (the head of check.sh lists the options)"; exit 2 ;;
  esac
done
cd "$top" || exit 2
for tool in lake git sha256sum python3 awk grep sed find paste sort xargs cut tr fold head tail; do
  command -v "$tool" > /dev/null || { echo "check: $tool is not on PATH"; exit 2; }
done
# shellcheck disable=SC2046
unset $(git rev-parse --local-env-vars)
py=(python3 -I -X utf8)

# the settings
[ -f "$conf" ] || { echo "check: no $conf"; exit 2; }
twice=$(awk 'NF {n[$1]++} END {for (k in n) if (n[k] > 1) {print k; exit}}' "$conf")
[ -z "$twice" ] || { echo "check: $conf gives $twice more than once"; exit 2; }
odd=$(awk 'NF && $1 !~ /^#/ {print $1}' "$conf" | grep -vxE 'target|module|theorem|statement|statement-imports|statement-reads|statement-data|also-(module|theorem|statement|imports|reads)|con-leche|kraken|lean|binary|sha256|doppio-arguments' | head -1)
[ -z "$odd" ] || { echo "check: $conf has a line for $odd, which this script does not know"; exit 2; }
setting() { awk -v k="$1" '$1 == k {$1 = ""; sub(/^ +/, ""); print; exit}' "$conf"; }
target=$(setting target); module=$(setting module)
theorem=$(setting theorem); statement=$(setting statement)
binary=$(setting binary); want=$(setting sha256); lean=$(setting lean)
read -r -a imports <<< "$(setting statement-imports)"
read -r -a reads <<< "$(setting statement-reads)"
read -r -a data <<< "$(setting statement-data)"
also=$(setting also-theorem); also_module=$(setting also-module); also_statement=$(setting also-statement)
read -r -a also_imports <<< "$(setting also-imports)"
read -r -a also_reads <<< "$(setting also-reads)"
read -r cl_where cl_hash <<< "$(setting con-leche)"
read -r kr_where kr_hash <<< "$(setting kraken)"
read -r -a doppio_args <<< "$(setting doppio-arguments)"
for v in target module theorem statement binary want lean cl_hash; do
  case "$v" in want) k=sha256 ;; cl_hash) k=con-leche ;; *) k=$v ;; esac
  [ -n "${!v}" ] || { echo "check: $conf lacks a line for $k, or the line is not whole"; exit 2; }
done
[ "${#imports[@]}" -gt 0 ] || { echo "check: $conf lacks a line for statement-imports"; exit 2; }
[ "${#reads[@]}" -gt 0 ] || { echo "check: $conf lacks a line for statement-reads"; exit 2; }
case "$statement" in *"{sha256}"*) ;; *) echo "check: the statement of $conf does not hold {sha256}: it is about no file"; exit 2 ;; esac
case "$statement$also_statement" in *--*|*/-*) echo "check: the statement of $conf holds a comment"; exit 2 ;; esac
# the additional theorem: all of its lines or none; and it is about the same file: its statement holds the word that stands
# before the sha256 in the main statement (the constant for the binary's bytes)
if awk '$1 ~ /^also-/ {f = 1} END {exit !f}' "$conf"; then
  for k in also-theorem also-module also-statement also-imports; do
    [ -n "$(setting "$k")" ] || { echo "check: $conf has a line for an additional theorem and lacks one for $k"; exit 2; }
  done
  [ "$also" != "$theorem" ] || { echo "check: $conf names $theorem twice"; exit 2; }
  about=${statement%%"{sha256}"*}; about=$(awk '{print $NF}' <<< "${about%0x}")
  case " $also_statement " in *" $about "*) ;; *) echo "check: the also-statement of $conf does not hold $about, which the main statement gives the sha256 of: it may be about another file"; exit 2 ;; esac
fi
[ -n "$out" ] || out=$top/check-out-$(date +%Y%m%d-%H%M%S)
case "$top$out" in *:*|*$'\n'*) echo "check: a folder with a colon or a line end in its name is not taken: $top, $out"; exit 2 ;; esac
mkdir "$out" || exit 2
export LAKE_CACHE_DIR=$out/no-cache

name=$(basename "$conf")
start=$(date +%s)
took() { echo "$(( $(date +%s) - $1 )) s"; }
fail() { echo "check: $1"; echo "FAILED (logs: $out)"; exit 1; }
broke() { echo "check: $1"; echo "check: this is an error of a tool or of the call, not a verdict (logs: $out)"; exit 2; }
listed() { local x=$1; shift; for y in "$@"; do [ "$x" = "$y" ] && return 0; done; return 1; }

# held PROJECT WHERE HASH FOLDER: the project is what check.conf says: a package that Lake fetches from the address WHERE
# at the commit HASH, or the folder WHERE of this repository, whose files together have the sha256 HASH
held() {
  "${py[@]}" -c '
import json, sys
project, where, commit = sys.argv[1:4]
p = [p for p in json.load(open("lake-manifest.json"))["packages"] if p["name"].strip("\u00ab\u00bb").lower() == project.lower()]
want = dict(type="git", url=where, rev=commit, subDir=None) if "://" in where else dict(type="path", dir=where)
want.update(configFile="lakefile.toml", manifestFile="lake-manifest.json", inherited=False)
bad = ["the package stands there %d times" % len(p)] if len(p) != 1 else [f"{k} is {p[0].get(k)!r}" for k, v in want.items() if p[0].get(k) != v]
if bad:
    print("; ".join(bad))
    sys.exit(1)
' "$1" "$2" "$3" > "$out/held-$1.txt" 2>&1 \
    || fail "2 build: lake-manifest.json does not name $1 as $name does ($2 $3): $(tail -1 "$out/held-$1.txt")"
  case "$2" in
    *://*)
      [ "$(git -C "$4" rev-parse HEAD)" = "$3" ] || fail "2 build: $4 is not at the commit $3"
      [ -z "$(git -C "$4" status --porcelain --untracked-files=all --ignored | grep -vE '^!! "?(.*/)?\.lake/')" ] || fail "2 build: $4 has changed or added files"
      echo "check: 2 build: $1 is $2 at $3" ;;
    *)
      odd=$(find "$4" -name .lake -prune -o \( ! -type f ! -type d -o ! -readable \) -print | head -1)
      [ -z "$odd" ] || fail "2 build: $odd is no plain file that can be read: the sum would not hold it"
      [ "$(cd "$4" && find . -name .lake -prune -o \( -type f -o -type l \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -d' ' -f1)" = "$3" ] \
        || fail "2 build: the files of $4 together do not have the sha256 that $name gives for $1"
      echo "check: 2 build: $1 is the folder $2, whose files together have the sha256 $3" ;;
  esac
}
# sees MODULE...: the modules that these see, themselves included, as Lake lists them
sees() {
  local i
  printf '%s\n' "$@"
  for i in "$@"; do lake query "+${i}:transImports" || return 1; done
}

# 1. the binary: a copy, so that the file that is hashed is the file that runs
[ -f "$binary" ] || broke "1 binary: there is no $binary"
doppio=$out/doppio
cp -- "$binary" "$doppio" && chmod 755 "$doppio" || broke "1 binary: $binary cannot be copied"
have=$(sha256sum < "$doppio" | cut -d' ' -f1)
[ "$have" = "$want" ] || fail "1 binary: $binary has the sha256 $have, $name names $want"
echo "check: 1 binary: $binary has the sha256 $have"

# 2. the build
[ "$(cat lean-toolchain)" = "$lean" ] || fail "2 build: lean-toolchain does not name $lean"
while read -r f; do
  case "$f" in
    ./"${kr_where:-no such folder}"/*) ;;
    *lakefile.lean) fail "2 build: $f: a lakefile that is a program is not taken" ;;
    *) if grep -nE 'buildDir|packagesDir|lakeDir|leanLibDir|nativeLibDir|binDir|irDir|Args|plugins|dynlibs|enableArtifactCache|\\' "$f"; then
         fail "2 build: $f says where compiled files lie or what Lean loads"
       fi ;;
  esac
done < <(find . -name .lake -prune -o -name 'lakefile.*' -print)
[ ! -e .lake/package-overrides.json ] || fail "2 build: .lake/package-overrides.json puts other packages in place"
compiled=$(find -L . \( -name .lake -o -name '*.olean' -o -name '*.olean.*' -o -name '*.ilean' -o -name '*.trace' \) -print -quit)
if [ -n "$compiled" ] && [ "$incremental" = "0" ]; then
  echo "check: 2 build: compiled files or packages are here already ($compiled ...): run this in a fresh clone, or say --incremental"
  exit 2
fi
how="from nothing"; [ -z "$compiled" ] || how="from compiled files that were here"
t0=$(date +%s)
lake build "$target" "+$module" "${imports[@]/#/+}" ${also:+"+$also_module" "${also_imports[@]/#/+}"} > "$out/build.log" 2>&1 \
  || { tail -20 "$out/build.log"; fail "2 build: lake build $target failed"; }
if grep -i -m 1 'manifest out of date' "$out/build.log"; then fail "2 build: the lakefile and lake-manifest.json name different packages"; fi
said_lean=$(lake env lean --version)
case "$said_lean" in "Lean (version ${lean#*:v},"*) ;; *) fail "2 build: the Lean that runs is '$said_lean', $(basename "$conf") names $lean" ;; esac
if grep -q 'declaration uses.*sorry' "$out/build.log"; then
  grep -m 10 'declaration uses.*sorry' "$out/build.log"; fail "2 build: a declaration uses sorry"
fi
echo "check: 2 build: lake build $target, $how: $(took "$t0"), $(sed -n 's/^Build completed successfully (\([0-9]* jobs\)).*/\1/p' "$out/build.log"); no warning of a sorry; $(lake env lean --version)"
package=.lake/packages/con-leche
case "$kr_where" in *://*) kr_folder=.lake/packages/Kraken ;; *) kr_folder=$kr_where ;; esac
"${py[@]}" -c '
import json, sys
for p in json.load(open("lake-manifest.json"))["packages"]:
    if p.get("configFile") != "lakefile.toml" or p.get("manifestFile") != "lake-manifest.json":
        sys.exit("%s: %s, %s" % (p["name"], p.get("configFile"), p.get("manifestFile")))
' 2> "$out/packages.err" || fail "2 build: lake-manifest.json builds a package by another file than its lakefile.toml: $(tail -1 "$out/packages.err")"
held con-leche "$cl_where" "$cl_hash" "$package"
[ -z "$kr_where" ] || held Kraken "$kr_where" "$kr_hash" "$kr_folder"

# 3. the statement: the files it is read with, as Lake names them
# files_of TAG IMPORT...: the files of this repository that a file with these imports sees go to $out/reads<TAG>.txt
files_of() {
local tag=$1 seen; shift
sees "$@" > "$out/sees-unsorted$tag.txt" 2> "$out/sees.err" \
  || { head -5 "$out/sees.err"; broke "3 statement: the imports of $* cannot be listed"; }
grep . "$out/sees-unsorted$tag.txt" | LC_ALL=C sort -u > "$out/sees$tag.txt"
mapfile -t seen < "$out/sees$tag.txt"
seen=("${seen[@]/#/+}"); seen=("${seen[@]/%/:lean}")
lake query "${seen[@]}" > "$out/sources$tag.txt" 2> "$out/sources.err" \
  || { head -5 "$out/sources.err"; fail "3 statement: Lake finds no source file for a module that the statement sees"; }
# which of them are this repository's: all but those of the two projects that step 2 held
paste -d '\n' "$out/sees$tag.txt" "$out/sources$tag.txt" | "${py[@]}" -c '
import json, os, sys
top, held = os.path.realpath("."), [os.path.realpath(d) + os.sep for d in sys.argv[1:]]
roots = [""] + [p["dir"].rstrip("/") + "/" for p in json.load(open("lake-manifest.json"))["packages"] if p["type"] == "path"]
lines = sys.stdin.read().split("\n")
for m, f in zip(lines[0::2], lines[1::2]):
    real = os.path.realpath(f)
    tail = os.sep + m.replace("\u00ab", "").replace("\u00bb", "").replace(".", os.sep) + ".lean"
    if not f.endswith(tail):
        print(f"{m}: Lake answers with {f}", file=sys.stderr)
        sys.exit(1)
    if not any(real.startswith(h) for h in held):
        path = os.path.relpath(real, top) if real.startswith(top + os.sep) else real
        print(m, path, "at its place" if any(path == d + tail[1:] for d in roots) else "elsewhere", sep="\t")
' "$package" ${kr_folder:+"$kr_folder"} > "$out/reads$tag.tsv" 2> "$out/reads.err" \
  || { head -3 "$out/reads.err"; broke "3 statement: the files that the statement sees cannot be told apart"; }
cut -f1 "$out/reads$tag.tsv" > "$out/reads$tag.txt"
}
# placed TAG: each of these files lies where its name says
placed() {
  local m path place
  while IFS=$'\t' read -r m path place; do
    [ "$place" = "at its place" ] || fail "3 statement: the module $m is the file $path, which is not where its name says"
  done < "$out/reads$1.tsv"
}
files_of "" "${imports[@]}"
while read -r m; do
  listed "$m" "${reads[@]}" "${data[@]}" \
    || fail "3 statement: it is read with the module $m, which $name names neither in statement-reads nor in statement-data (all of them: $out/reads.txt)"
done < "$out/reads.txt"
placed ""
for m in "${reads[@]}" "${data[@]}"; do
  grep -qxF -- "$m" "$out/reads.txt" || fail "3 statement: $name names $m, which the statement does not see (all that it sees: $out/reads.txt)"
done
if [ -n "$also" ]; then
  files_of Also "${also_imports[@]}"
  while read -r m; do
    listed "$m" "${reads[@]}" "${data[@]}" "${also_reads[@]}" \
      || fail "3 statement: the additional statement is read with the module $m, which $name names neither in statement-reads, nor in statement-data, nor in also-reads (all of them: $out/readsAlso.txt)"
  done < "$out/readsAlso.txt"
  placed Also
  for m in "${also_reads[@]}"; do
    grep -qxF -- "$m" "$out/readsAlso.txt" || fail "3 statement: also-reads of $name names $m, which the additional statement does not see (all that it sees: $out/readsAlso.txt)"
    ! listed "$m" "${reads[@]}" "${data[@]}" || fail "3 statement: $m stands in also-reads and in another list of $name"
  done
fi
# the data: no file that a reader reads sees it, and its compiled form hands on constants and nothing else
if [ "${#data[@]}" -gt 0 ]; then
  sees "${reads[@]}" "${also_reads[@]}" > "$out/readers-see.txt" 2> "$out/sees.err" || broke "3 statement: the imports of the files to read cannot be listed"
  for m in "${data[@]}"; do
    ! listed "$m" "${reads[@]}" || fail "3 statement: $m stands in statement-reads and in statement-data"
    ! grep -qxF -- "$m" "$out/readers-see.txt" || fail "3 statement: a file of statement-reads${also:+ or also-reads} sees $m, which is listed as data"
  done
  cat > "$out/data.lean" << 'EOF'
import Lean
open Lean
/-- What may stand in the compiled form of a file of data beside its constants: notes of the compiler, of Lean's own
bookkeeping, and comments. A notation, a macro, an instance, an attribute, an option, code that runs at an import: each stands under
another name. -/
def allowed : List String := ["Lean.exportedAxiomsExt", "Lean.privateConstKindsExt", "Lean.modPkgExt",
  "Lean.deprecatedModuleExt", "Lean.extraModUses", "Lean.namespacesExt", "Lean.declRangeExt", "Lean.docStringExt",
  "Lean.moduleDocExt", "Lean.IR.declMapExt", "Lean.Compiler.LCNF.baseExt", "Lean.Compiler.LCNF.monoExt",
  "Lean.Compiler.LCNF.impureSigExt", "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt"]
def main (modules : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut bad := false
  for m in modules do
    let f ← findOLean m.toName
    let parts ← #[f, f.addExtension "server", f.addExtension "private"].filterM fun p => p.pathExists
    for (d, _) in ← readModuleDataParts parts do
      for (ext, entries) in d.entries do
        if entries.size > 0 && !allowed.contains (privateToUserName ext).toString then
          IO.println s!"{m}: {ext} ({entries.size})"
          bad := true
  return if bad then 1 else 0
EOF
  lake env lean --run "$out/data.lean" "${data[@]}" > "$out/data.log" 2>&1; rc=$?
  if [ "$rc" != "0" ]; then
    head -5 "$out/data.log"
    if grep -qE '^[^ ]+: [^ ]+ \([0-9]+\)$' "$out/data.log"; then fail "3 statement: a file of statement-data hands on more than constants"; fi
    broke "3 statement: the compiled files of statement-data cannot be read"
  fi
fi
# (_root_: a theorem named A.b is otherwise read inside the namespace A, where a constant A.X takes the place of X)
# in_words TAG THEOREM MODULE STATEMENT IMPORT...: the STATEMENT, read by Lean with these imports alone; then the theorem and its
# axioms, as Lean says them (they go to `said`)
in_words() {
  local tag=$1 t=$2 mod=$3 says=${4//\{sha256\}/$have} i a; shift 4
  { for i in "$@"; do echo "import $i"; done; echo "universe u v w"; echo "theorem _root_.$t : $says := sorry"; echo "#check @$t"; } > "$out/DoppioStatement$tag.lean"
  lake env lean -R "$out" -o "$out/DoppioStatement$tag.olean" "$out/DoppioStatement$tag.lean" > "$out/statement$tag.log" 2>&1 \
    || { head -20 "$out/statement$tag.log"; fail "3 statement: Lean cannot read the statement of $name with $* alone: $says"; }
  { echo "import $mod"; echo "universe u v w"; echo "#check @$t"; echo "#print axioms $t"; echo "example : $says :="; echo "  @$t"; } > "$out/theorem$tag.lean"
  lake env lean -R "$out" "$out/theorem$tag.lean" > "$out/theorem$tag.log" 2>&1 \
    || { head -40 "$out/theorem$tag.log"; fail "3 statement: $t is not a theorem with the statement of $name: $says"; }
  echo "check: 3 statement: ${tag:+the additional theorem }$t : $says"
  echo "check: 3 statement: as Lean reads it:"
  grep -v 'declaration uses' "$out/statement$tag.log" | sed 's/^/    /'
  said=$(tr '\n' ' ' < "$out/theorem$tag.log" | sed -n "s/.*depends on axioms: \[\([^]]*\)\].*/\1/p" | tr -d ' ' | tr ',' '\n' | LC_ALL=C sort | paste -sd ' ')
}
# rests TAG THEOREM: the axioms in `said` are Lean's three and no other
rests() {
  local a
  for a in $said; do
    case "$a" in propext|Quot.sound|Classical.choice) ;; *) fail "3 statement: $2 rests on the axiom $a" ;; esac
  done
  [ -n "$said" ] || grep -q 'does not depend on any axioms' "$out/theorem$1.log" || broke "3 statement: Lean's answer was not understood"
}
in_words "" "$theorem" "$module" "$statement" "${imports[@]}"
echo "check: 3 statement: the files of this repository that it is read with, for you to read:"
printf '%s\n' "${reads[@]}" | paste -sd ' ' | fold -s -w 110 | sed 's/^/    /'
echo "check: 3 statement: beside them ${#data[@]} files of data, which hand on constants and nothing else, and files of con-leche${kr_where:+ and Kraken}"
rests "" "$theorem"
echo "check: 3 statement: axioms: ${said:-none}"
if [ -n "$also" ]; then
  main_said=$said
  in_words Also "$also" "$also_module" "$also_statement" "${also_imports[@]}"
  echo "check: 3 statement: the files that it is read with and the main statement is not, for you to read:"
  printf '%s\n' "${also_reads[@]}" | paste -sd ' ' | fold -s -w 110 | sed 's/^/    /'
  rests Also "$also"
  echo "check: 3 statement: axioms: ${said:-none}"
  said=$(printf '%s\n' $main_said $said | grep . | LC_ALL=C sort -u | paste -sd ' ')
fi

# 4. the export
x=$out/headline.ndjson
rest="it rests"; [ -z "$also" ] || rest="they rest"
t0=$(date +%s)
lean_path=$(lake env printenv LEAN_PATH) || broke "4 export: no LEAN_PATH"
tools=$(lake env lean --print-prefix)/bin
LEAN_PATH=$lean_path "$tools/leanexport" "$module" ${also:+"$also_module"} -- "$theorem" ${also:+"$also"} > "$x" 2> "$out/export.err" || { head -5 "$out/export.err"; broke "4 export: leanexport failed"; }
[ ! -s "$out/export.err" ] || { head -5 "$out/export.err"; broke "4 export: leanexport complained"; }
LC_ALL=C grep -E '^\{"(in"|axiom|thm|def|opaque|quot|inductive)' "$x" | "${py[@]}" -c '
import json, sys
names, axioms, n, want = {0: ""}, [], 0, set(sys.argv[1:])
for line in sys.stdin:
    r = json.loads(line)
    if "in" in r:
        pre, part = (r["str"]["pre"], r["str"]["str"]) if "str" in r else (r["num"]["pre"], str(r["num"]["i"]))
        if "." in part or " " in part:
            part = "\u00ab" + part.replace(" ", "_") + "\u00bb"
        names[r["in"]] = (names[pre] + "." if pre else "") + part
        continue
    n += 1
    if "axiom" in r:
        axioms.append(names[r["axiom"]["name"]])
    elif "thm" in r:
        want.discard(names[r["thm"]["name"]])
print(n, "no" if want else "yes", " ".join(sorted(axioms)))
' "$theorem" ${also:+"$also"} > "$out/export.count" || broke "4 export: the export could not be read"
read -r declared found axioms < "$out/export.count"
[ "$found" = "yes" ] || fail "4 export: the export does not hold the theorem $theorem${also:+, or not $also}"
for a in $axioms; do
  case "$a" in propext|Quot.sound|Classical.choice) ;; *) fail "4 export: the export holds the axiom $a" ;; esac
done
[ "$axioms" = "$said" ] || fail "4 export: the axioms of the export ($axioms) are not those Lean printed ($said)"
echo "check: 4 export: $theorem${also:+, $also} and everything $rest on: $declared declarations, $(wc -c < "$x") bytes, sha256 $(sha256sum < "$x" | cut -d' ' -f1), $(took "$t0"); axioms: ${axioms:-none}"
LEAN_PATH=$out:$lean_path "$tools/leanexport" DoppioStatement ${also:+DoppioStatementAlso} -- "$theorem" ${also:+"$also"} > "$out/statement.ndjson" 2> "$out/statement.err" \
  || { head -5 "$out/statement.err"; broke "4 export: leanexport failed on the statement"; }
[ ! -s "$out/statement.err" ] || { head -5 "$out/statement.err"; broke "4 export: leanexport complained of the statement"; }

# 5. con-leche and 6. the comparison; beside them 7. Doppio
lake build @con-leche/con-leche > "$out/con-leche-build.log" 2>&1 || broke "5 con-leche: lake build @con-leche/con-leche failed"
checker=$package/.lake/build/bin/con-leche
(
  t0=$(date +%s)
  "$doppio" "$x" "${doppio_args[@]}" > "$out/doppio.log" 2>&1 & p=$!
  echo "$p" > "$out/doppio.pid"; wait "$p"; rc=$?
  echo "$rc $(( $(date +%s) - t0 ))" > "$out/doppio.status"
) &
doppio_pid=$!
trap '[ -s "$out/doppio.status" ] || kill "$(cat "$out/doppio.pid")" 2> /dev/null; exit 130' INT TERM
t0=$(date +%s)
[ "${jobs[*]}" = "--jobs=1" ] || echo "check: 5 con-leche: started; this script sets it no time limit. No answer for very long, or an abort: run again with --incremental --jobs=1"
"$checker" --verified "${jobs[@]}" -- "$x" > "$out/con-leche.log" 2>&1; rc=$?
accepted=$(sed -n 's/^con-leche: accepted \([0-9]*\) declarations.*/\1/p' "$out/con-leche.log" | tail -1)
echo "check: 5 con-leche: '$(grep -v '^con-leche: stats' "$out/con-leche.log" | tail -1 | cut -c1-300)', exit $rc, $(took "$t0")"
refused=0; unsure=0
case "$rc" in
  0) [ "$accepted" = "$declared" ] && [ "$declared" -gt 0 ] || { echo "check: 5 con-leche: it accepted $accepted declarations, the export holds $declared"; refused=1; } ;;
  1) echo "check: 5 con-leche REJECTS the export"; refused=1 ;;
  *) echo "check: 5 con-leche did not accept (it declined, gave up or could not run): not a rejection"; unsure=1 ;;
esac
t0=$(date +%s)
"$checker" --verified "${jobs[@]}" --compare -- "$out/statement.ndjson" "$x" > "$out/comparison.log" 2>&1; rc=$?
justified() { grep -qxF "con-leche: theorem $1 justified by the solution" "$out/comparison.log"; }
if [ "$rc" = "0" ] && justified "$theorem" && { [ -z "$also" ] || justified "$also"; }; then
  echo "check: 6 comparison: the theorem of the export has the statement of step 3, over the same definitions${also:+ (both theorems)}, $(took "$t0")"
else
  grep -v '^con-leche: stats' "$out/comparison.log" | tail -2 | cut -c1-400
  echo "check: 6 comparison: con-leche does not find that the theorem of the export has the statement of step 3 (exit $rc)"
  case "$rc" in 0|1) refused=1 ;; *) unsure=1 ;; esac
fi
wait "$doppio_pid"
trap - INT TERM
rc=none; seconds=0
[ ! -s "$out/doppio.status" ] || read -r rc seconds < "$out/doppio.status"
[ "$(sha256sum < "$doppio" | cut -d' ' -f1)" = "$have" ] || fail "7 doppio: the copy of $binary is not the file of step 1 any more"
echo "check: 7 doppio: $binary <export> ${doppio_args[*]}: '$(tail -1 "$out/doppio.log" | cut -c1-300)', exit $rc, $seconds s, one thread"
case "$rc" in
  0) [ "$(tail -1 "$out/doppio.log")" = "verdict 0" ] || { echo "check: 7 doppio: exit 0 without the line 'verdict 0'"; unsure=1; } ;;
  1) echo "check: 7 doppio REJECTS the export"; refused=1 ;;
  *) echo "check: 7 doppio did not accept (2: it declines; 3: it makes no claim; anything else: it could not run): not a rejection"; unsure=1 ;;
esac

# 8. the Lean kernel on the export
if [ "$kernel" = "1" ]; then
  t0=$(date +%s)
  "$tools/leanchecker" --from-export "$x" > "$out/leanchecker.log" 2>&1; rc=$?
  echo "check: 8 Lean kernel on the export: exit $rc, $(took "$t0")"
  case "$rc" in
    0) ;;
    1) tail -3 "$out/leanchecker.log"; echo "check: 8 the Lean kernel REJECTS the export"; refused=1 ;;
    *) tail -3 "$out/leanchecker.log"; unsure=1 ;;
  esac
fi

# the file that a reader will run is still the file of step 1
[ -f "$binary" ] && [ "$(sha256sum < "$binary" | cut -d' ' -f1)" = "$have" ] \
  || { echo "check: 1 binary: $binary on the disk is not the file of step 1 any more"; refused=1; }
echo "check: $(took "$start") in all; the logs and the export are in $out"
[ "$refused" = "0" ] || { echo "FAILED"; exit 1; }
[ "$unsure" = "0" ] || { echo "NOT CONFIRMED: Lean accepts the theorem, and a second checker gave no verdict"; exit 3; }
echo "CHECKED: $theorem${also:+, and the additional theorem $also} (built $how; axioms ${axioms:-none}; its export accepted by con-leche and by Doppio)"
