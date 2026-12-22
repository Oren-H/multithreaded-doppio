import Lean

namespace ConLecheX86.Hand.PinTie

open Lean Elab Command

/-- Add `name : List UInt8` holding the bytes of the file at `path`, as appended chunk definitions of explicit
`List.cons` cells. -/
def mkPinBytes (name : Name) (path : System.FilePath) (chunk : Nat := 2048) : CommandElabM Unit := do
  let bs ← IO.FS.readBinFile path
  let m := bs.size
  let u8T := mkConst ``UInt8
  let lT := mkApp (mkConst ``List [Level.zero]) u8T
  let lits : Array Expr := (Array.range 256).map fun i => mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit i)
  let nch := (m + chunk - 1) / chunk
  let mut names : Array Name := #[]
  for c in [0:nch] do
    let lo := c * chunk
    let hi := min m (lo + chunk)
    let mut e := mkApp (mkConst ``List.nil [Level.zero]) u8T
    for j' in [0:hi-lo] do
      let j := hi - 1 - j'
      e := mkApp3 (mkConst ``List.cons [Level.zero]) u8T lits[(bs.get! (lo + (j - lo))).toNat]! e
    let cn := name ++ Name.mkSimple s!"c{c}"
    liftCoreM <| addDecl (.defnDecl { name := cn, levelParams := [], type := lT, value := e, hints := .regular 0, safety := .safe })
    names := names.push cn
  let mut tot := mkApp (mkConst ``List.nil [Level.zero]) u8T
  for c' in [0:nch] do
    let c := nch - 1 - c'
    tot := mkApp3 (mkConst ``List.append [Level.zero]) u8T (mkConst names[c]!) tot
  liftCoreM <| addDecl (.defnDecl { name := name, levelParams := [], type := lT, value := tot, hints := .regular 0, safety := .safe })

/-- `pin_bytes n "file"`: the byte list `n` of the file, the path relative to this Lean file's directory. -/
syntax (name := pinBytesCmd) "pin_bytes " ident str : command

@[command_elab pinBytesCmd] def elabPinBytes : CommandElab := fun stx => do
  match stx with
  | `(pin_bytes $n:ident $p:str) =>
    let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
    let ns ← getCurrNamespace
    mkPinBytes (ns ++ n.getId) (dir / p.getString)
  | _ => throwUnsupportedSyntax

/-- The bytes of a pin buffer of the files `paths`: each file's byte length as 8 little-endian bytes, then its bytes;
the whole padded with zero bytes to a multiple of 8. -/
def pinBufBytes (paths : List System.FilePath) : IO ByteArray := do
  let mut out : ByteArray := ByteArray.empty
  for p in paths do
    let bs ← IO.FS.readBinFile p
    for k in [0:8] do
      out := out.push (UInt8.ofNat (bs.size / 256 ^ k))
    out := out ++ bs
  while out.size % 8 != 0 do
    out := out.push 0
  return out

/-- Add `name.chunks : List (List α)`, the list of the chunk definitions `name.c<k>` (each a list of explicit
`List.cons` cells), and `name : List α := name.chunks.flatten`. -/
def mkChunked (name : Name) (ty : Expr) (lvl : Level) (elems : Array Expr) (chunk : Nat) : CommandElabM Unit := do
  let lT := mkApp (mkConst ``List [lvl]) ty
  let llT := mkApp (mkConst ``List [lvl]) lT
  let m := elems.size
  let nch := (m + chunk - 1) / chunk
  let mut names : Array Name := #[]
  for c in [0:nch] do
    let lo := c * chunk
    let hi := min m (lo + chunk)
    let mut e := mkApp (mkConst ``List.nil [lvl]) ty
    for j' in [0:hi-lo] do
      let j := hi - 1 - j'
      e := mkApp3 (mkConst ``List.cons [lvl]) ty elems[j]! e
    let cn := name ++ Name.mkSimple s!"c{c}"
    liftCoreM <| addDecl (.defnDecl { name := cn, levelParams := [], type := lT, value := e, hints := .regular 0, safety := .safe })
    names := names.push cn
  let mut tot := mkApp (mkConst ``List.nil [lvl]) lT
  for c' in [0:nch] do
    let c := nch - 1 - c'
    tot := mkApp3 (mkConst ``List.cons [lvl]) lT (mkConst names[c]!) tot
  let chn := name ++ `chunks
  liftCoreM <| addDecl (.defnDecl { name := chn, levelParams := [], type := llT, value := tot, hints := .regular 0, safety := .safe })
  let flat := mkApp2 (mkConst ``List.flatten [lvl]) ty (mkConst chn)
  liftCoreM <| addDecl (.defnDecl { name := name, levelParams := [], type := lT, value := flat, hints := .regular 0, safety := .safe })

/-- `pin_words W B ["f0", ...]`: the pin buffer of the files (each after its 8-byte length, zero-padded to a multiple
of 8) as the list `B : List UInt8` and as its 64-bit little-endian words
`W : List Int64` (chunks of 256 words; `B` in chunks of 2048 bytes: the `k`-th chunk of `W` holds the bytes of the `k`-th
chunk of `B`).
A word is written as the reader of the text writes the `.quad` of its unsigned value: `toExpr (Int64.ofInt v)`. -/
syntax (name := pinWordsCmd) "pin_words " ident ident "[" str,* "]" : command

@[command_elab pinWordsCmd] def elabPinWords : CommandElab := fun stx => do
  match stx with
  | `(pin_words $w:ident $b:ident [ $ps:str,* ]) =>
    let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
    let ns ← getCurrNamespace
    let buf ← (pinBufBytes (ps.getElems.toList.map fun p => dir / p.getString) : IO ByteArray)
    let lits : Array Expr := (Array.range 256).map fun i => mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit i)
    let bytes : Array Expr := buf.data.map fun x => lits[x.toNat]!
    let nw := buf.size / 8
    let mut words : Array Expr := #[]
    for i in [0:nw] do
      let mut v : Nat := 0
      for k' in [0:8] do
        let k := 7 - k'
        v := v * 256 + (buf.get! (8 * i + k)).toNat
      words := words.push (toExpr (Int64.ofInt (Int.ofNat v)))
    mkChunked (ns ++ w.getId) (mkConst ``Int64) Level.zero words 256
    mkChunked (ns ++ b.getId) (mkConst ``UInt8) Level.zero bytes 2048
    logInfo m!"pin_words: {buf.size} bytes, {nw} words"
  | _ => throwUnsupportedSyntax

end ConLecheX86.Hand.PinTie
