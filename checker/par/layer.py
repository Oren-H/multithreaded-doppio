"""layer.py: checker/par/bin/doppio-par as Lean data, for the theorem about its bytes.

The release has programs that do this for its binary: checker/maker/bytes_layer.py (the bytes, the sections, the symbols, the
SHA-256) and checker/maker/bytes_parts.lean (one theorem for each part of the texts). This program uses them as they are, and changes
only what differs here: the names, the texts (the worker's routines stand behind the release's text), nine system-call routines for six,
and the form of the files (plain Lean files, because the texts of the worker and of the start code are read by such files).

Nothing it writes is trusted, as there: Lean's kernel computes the SHA-256 of the bytes and checks every theorem.

usage, from the top of the repository (checker/par/layer.sh does it):

    python3 -I -B checker/par/layer.py data BINARY OUT      the data and the statement, into the folder OUT
    python3 -I -B checker/par/layer.py parts OUT.lean       the program that writes the parts, for `lake env lean` in par/
    python3 -I -B checker/par/layer.py plain FOLDER         the files that it wrote, as plain Lean files
"""
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "maker"))
import bytes_layer  # noqa: E402

LIB = "DoppioParBinary"           # the folder par/DoppioParBinary, not tracked by git
SPACE = "Doppio.Par.Binary"       # the namespace of the release is Doppio.Bytes.Binary
CONF = {"sha256": None,
        "checker": {"program": "ConLecheX86.Text.Version37",
                    "modules": ["ConLecheX86Text.Version37", "ConLecheX86Text.PinData_7dff9c53", "DoppioParAsm.Text"]},
        "start": {"program": "Doppio.Par.Text.Start", "modules": ["DoppioParStart.Text"]}}


def plain(text):
    """A file of the release's programs as a plain Lean file with the names of this binary."""
    out, imports = [], []
    for line in text.split("\n"):
        m = re.fullmatch(r"(?:public import|import all) (\S+)", line)
        if m:
            name = re.sub(r"^Doppio\.Bytes\.Binary\b", LIB, m.group(1))
            if name not in imports:
                imports.append(name)
                out.append("import " + name)
            continue
        if line in ("module", "public section", "@[expose] public section"):
            continue
        line = line.replace("Doppio.Bytes.Binary", SPACE).replace("Bytes.Binary", "Binary")
        line = re.sub(r"^(namespace|end) Doppio$", r"\1 Doppio.Par", line)
        line = line.replace("`Doppio.binary", "`Doppio.Par.binary").replace("The checker's binary", "The binary `doppio-par`")
        out.append(line)
        known = any(i.startswith(("Doppio.Bytes", LIB)) for i in imports)      # else Lean does not know the namespace that is opened
        if known and line in ("namespace Doppio.Par", "namespace " + SPACE):
            out += ["", "open Doppio.Bytes"]
    return re.sub(r"\n{3,}", "\n\n", "\n".join(out)).lstrip("\n")


LAYER = """import DoppioParLink.File
import DoppioParBinary.Parts.All
import ConLecheX86Text.PinData_7dff9c53

/-!
# `doppio-par` holds the texts

`Doppio.Par.binaryLayer`: what the proof takes of the binary (`LayerPar`, par/DoppioParLink/File.lean). Lean's kernel checks every field
by evaluation on the bytes of `Doppio.Par.binary`.

Written by `checker/par/layer.py`; not to be edited.
-/

namespace Doppio.Par

open Doppio.Bytes Doppio.Par.Binary Doppio.Par.Link

/-- The nine routines of `checker/par/start/os.s` are in `.text` after the start code. -/
theorem binary_routines : Holds labels startText osStart Link.osPart startTextSegment.filesz :=
  (Laid.of_fast (tables := true) binary_wf (by decide +kernel)).holds

/-- **The binary holds the start code, the nine routines and the text of the checker with the worker's routines behind it.** -/
noncomputable def binaryLayer : LayerPar binary checkerCode checkerRodata where
  labels := labels
  start := startTextSegment
  startRo := startRodataSegment
  text := textSegment
  textRo := rodataSegment
  os := osStart
  loaded_eq := by decide +kernel
  code_eq := by decide +kernel
  entry_eq := by decide +kernel
  memsz_eq := by decide
  order := by decide
  start_holds := startCode_laid.holds
  startRo_holds := startTables_laid.holds
  os_holds := binary_routines
  os_at := by intro c; cases c <;> decide +kernel
  os_mov := by intro c; cases c <;> decide +kernel
  os_syscall := by intro c; cases c <;> decide +kernel
  os_ret := by intro c h; cases c <;> first | exact absurd rfl h | decide +kernel
  new_at := by intro c; cases c <;> decide +kernel
  new_mov := by intro c; cases c <;> decide +kernel
  new_syscall := by intro c; cases c <;> decide +kernel
  new_ret := by intro c; cases c <;> decide +kernel
  text_holds := checkerCode_laid.holds
  textRo_holds := checkerRodata_laid.holds
  code_dirs := List.all_eq_true.mpr checkerCode_laid.dirs
  ro_dirs := List.all_eq_true.mpr checkerRodata_laid.dirs

end Doppio.Par

#print axioms Doppio.Par.binaryLayer
"""


def data(binary, out):
    files = bytes_layer.make(dict(CONF, binary=binary))
    texts = files["Texts.lean"]
    old = "checkerCode : Program := ConLecheX86.Text.Version37.code"
    if texts.count(old) != 1:
        raise bytes_layer.Refusal("bytes_layer.py writes Texts.lean in another form")
    texts = texts.replace(old, old + " ++ Doppio.Par.Text.Range.code").replace(
        "public import ConLecheX86Text.Version37\n", "public import ConLecheX86Text.Version37\npublic import DoppioParAsm.Text\n")
    files["Texts.lean"] = texts.replace("/-- The checker's code. -/", "/-- The checker's code, the worker's routines behind it. -/")
    files["Routines.lean"] = files["Routines.lean"].replace("six", "nine").replace("checker/start/os.s", "checker/par/start/os.s")
    files = {n: plain(t) for n, t in files.items()}
    files["Layer.lean"] = LAYER
    return bytes_layer.write(files, out, False)


def parts(out):
    with open(os.path.join(os.path.dirname(bytes_layer.__file__), "bytes_parts.lean")) as f:
        t = f.read()
    t = re.sub(r"^import Doppio\.Bytes\.Binary\.", "import " + LIB + ".", t, flags=re.M)
    t = t.replace("open Lean Meta Kraken.X64 Doppio.Bytes\n", "open Lean Meta Kraken.X64 Doppio.Bytes Doppio.Par\n")
    # the checker's text is the release's `++` the worker's; the release's own texts are joined by List.append
    for v in ("e", "v"):
        old, new = f"if {v}.isAppOfArity ``List.append 3", f"if ({v}.isAppOfArity ``List.append 3 || {v}.isAppOfArity ``HAppend.hAppend 6)"
        if t.count(old) != 1:
            raise bytes_layer.Refusal("bytes_parts.lean has another form")
        t = t.replace(old, new)
    with open(out, "w") as f:
        f.write(t)


def main():
    how, args = sys.argv[1], sys.argv[2:]
    if how == "data":
        return data(*args)
    if how == "parts":
        return parts(*args)
    if how == "plain":
        for n in sorted(os.listdir(args[0])):
            p = os.path.join(args[0], n)
            with open(p) as f:
                t = f.read()
            with open(p, "w") as f:
                f.write(plain(t))
        return 0
    return 2


if __name__ == "__main__":
    sys.exit(main())
