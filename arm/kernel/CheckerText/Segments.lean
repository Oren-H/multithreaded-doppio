module

public import AsmRead
public meta import AsmRead

/-!
# The checker's text for a small machine

The release reads its big table (`checker/asm/pn_data.s`, 551646 directives) in one module
(`ConLecheX86Text/PinData_7dff9c53.lean`), which takes more than 10 GB of memory. The modules of this folder declare the
same constants under the same names, in eight parts, with the release's own functions (`AsmRead.krakenLine`,
`AsmRead.declare`, `AsmRead.joinBalanced`); `Version37.lean` is then the release's command, with other paths.
`check_text.sh` compares the result with the release's text.

A statement about the release's text has to be proved with the release's modules (`kernel.sh --release`): never import both.
-/

@[expose] public section

namespace ConLecheX86.Text

open Lean Elab Command Kraken.X64

/-- A part of the table has this many segments. -/
meta def pinSegments : Nat := 270

/-- The labels and the data lines of the file. The first line is its only alignment. -/
meta def pinItems : CommandElabM (System.FilePath × ByteArray × Array String) := do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "no folder for {← getFileName}"
  let path := dir / "../../../checker/asm/pn_data.s"
  let bytes ← AsmRead.readBytes path
  let some text := String.fromUTF8? bytes | throwError "{path}: not UTF-8"
  let mut items := #[]
  for l in text.splitOn "\n" do
    let l := l.trimAscii.toString
    if l.startsWith ".quad" || l.endsWith ":" then items := items.push l
    else unless l.isEmpty || l.startsWith "#" || [".text", ".section .rodata", ".p2align 3"].contains l ||
        l.startsWith ".type" || l.startsWith ".size" do throwError "{path}: {l}"
  return (path, bytes, items)

meta def pinName : Name := `ConLecheX86.Text.PinData_7dff9c53

/-- The segments of the part `k` of the table. -/
elab "pin_part " k:num : command => do
  let (_, _, items) ← pinItems
  liftTermElabM do
    for s in [pinSegments * k.getNat : pinSegments * (k.getNat + 1)] do
      if 256 * s < items.size then
        let ds ← (items.extract (256 * s) (256 * (s + 1))).mapM fun l => withCurrHeartbeats (AsmRead.krakenLine l)
        AsmRead.declare (pinName ++ `body ++ Name.mkSimple s!"seg{s}")
          (mkApp (mkConst ``List [Level.zero]) (mkConst ``Directive)) (← Meta.mkListLit (mkConst ``Directive) ds.toList)

/-- What the release's `asm_file` declares, from the segments. The lines, of which no proof speaks, are left out. -/
elab "pin_whole" : command => do
  let (_, bytes, items) ← pinItems
  liftTermElabM do
    let strNat := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``String) (mkConst ``Nat)
    let segs := (Array.range ((items.size + 255) / 256)).map fun s => mkConst (pinName ++ `body ++ Name.mkSimple s!"seg{s}")
    AsmRead.declare (pinName ++ `body) (mkApp (mkConst ``List [Level.zero]) (mkConst ``Directive))
      (AsmRead.joinBalanced (mkConst ``Directive) segs)
    let mut labels : Array (String × Nat) := #[]
    for h : k in [0:items.size] do
      if items[k].endsWith ":" then labels := labels.push ((items[k].dropEnd 1).toString, k)
    AsmRead.declareList (pinName ++ `labels) strNat (labels.map toExpr)
    AsmRead.declareList (pinName ++ `lines) strNat #[]
    for (n, v) in [(`align, 3), (`alignLine, 4), (`bytes, 8 * (items.size - labels.size)), (`count, items.size)] do
      AsmRead.declare (pinName ++ n) (mkConst ``Nat) (toExpr v)
    AsmRead.declare (pinName ++ `file) (mkConst ``String) (toExpr "pn_data.s")
    AsmRead.declare (pinName ++ `sha) (mkConst ``String) (toExpr (AsmRead.Sha256.hex bytes))

end ConLecheX86.Text
