import Lean
import ConLecheX86.Hand.PinTie.ScanTwin
import ConLecheX86.Hand.PinTie.LitCmd
import ConLecheX86.Hand.PinTie.GridDefs

namespace ConLecheX86.Hand.PinTie

open Lean Elab Command Meta ConLecheX86.Model.Pins

namespace ScanToksCmd

/-- The longest piece, in bytes. -/
def maxPiece : Nat := 8192

/-- The fewest entry lines that make a run. -/
def minRun : Nat := 40

/-- The bytes of a chunk constant of a dump. -/
partial def bytesOfLit (e : Lean.Expr) (acc : ByteArray) : ByteArray :=
  if e.isAppOfArity ``List.cons 3 then
    match e.appFn!.appArg!.appArg! with
    | .lit (.natVal n) => bytesOfLit e.appArg! (acc.push (UInt8.ofNat n))
    | _ => acc
  else acc

def u8T : Lean.Expr := mkConst ``UInt8
def bytesT : Lean.Expr := mkApp (mkConst ``List [Level.zero]) u8T
def linesT : Lean.Expr := mkApp (mkConst ``List [Level.zero]) bytesT
def entsT : Lean.Expr := mkApp (mkConst ``List [Level.zero]) (mkConst ``PEnt)

def bytesX (bs : List UInt8) : Lean.Expr :=
  bs.foldr (fun b r => mkApp3 (mkConst ``List.cons [Level.zero]) u8T (mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit b.toNat)) r)
    (mkApp (mkConst ``List.nil [Level.zero]) u8T)

def listX (ty : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  xs.foldr (fun b r => mkApp3 (mkConst ``List.cons [Level.zero]) ty b r) (mkApp (mkConst ``List.nil [Level.zero]) ty)

/-- A piece: whether it is a run of entry lines, its first byte and the byte after its last. -/
structure Piece where
  run : Bool
  lo : Nat
  hi : Nat

/-- Cut the lines into pieces. -/
def cut (lines : Array (Nat × Nat × Bool)) : Array Piece := Id.run do
  let mut runs : Array (Bool × Nat × Nat) := #[]
  let mut i := 0
  while i < lines.size do
    let k := lines[i]!.2.2
    let mut j := i
    while j < lines.size && lines[j]!.2.2 == k do j := j + 1
    let k' := k && j - i ≥ minRun
    match runs.back? with
    | some (kb, a, _) =>
      if !kb && !k' then runs := runs.pop.push (false, a, j) else runs := runs.push (k', i, j)
    | none => runs := runs.push (k', i, j)
    i := j
  let mut ps : Array Piece := #[]
  for (k, a, b) in runs do
    let mut s := a
    for j in [a:b] do
      if lines[j]!.2.1 - lines[s]!.1 > maxPiece && j > s then
        ps := ps.push ⟨k, lines[s]!.1, lines[j - 1]!.2.1⟩
        s := j
    ps := ps.push ⟨k, lines[s]!.1, lines[b - 1]!.2.1⟩
  return ps

def tokName (d : Lean.Name) (j : Nat) : Lean.Name := d ++ Name.mkSimple s!"t{j}"

def addD (n : Lean.Name) (ty v : Lean.Expr) : CoreM Unit :=
  addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .regular 0, safety := .safe })

def addT (n : Lean.Name) (ty v : Lean.Expr) : CoreM Unit :=
  addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := v })

end ScanToksCmd

open ScanToksCmd

/-- `#scan_toks d`: the pieces of the dump `d`. -/
elab "#scan_toks " d:ident : command => do
  let dn ← liftCoreM <| realizeGlobalConstNoOverload d
  let env ← getEnv
  let some dv := (env.find? dn).bind (·.value?) | throwError "#scan_toks: no value of {dn}"
  let cs := chunkNames dv
  let mut bs : ByteArray := ByteArray.empty
  let mut starts : Array Nat := #[]
  for c in cs do
    let some v := (env.find? c).bind (·.value?) | throwError "#scan_toks: no value of {c}"
    starts := starts.push bs.size
    bs := bytesOfLit v bs
  starts := starts.push bs.size
  let mut lines : Array (Nat × Nat × Bool) := #[]
  let mut a := 0
  for i in [0:bs.size] do
    if bs.get! i == 10 then
      let l := (bs.extract a i).toList
      let k := match rdEntryLine l with | some (_, true) => true | _ => false
      lines := lines.push (a, i + 1, k)
      a := i + 1
  unless a == bs.size do throwError "#scan_toks: {dn} does not end with a line end"
  let ps := cut lines
  let mut ci := 0
  let mut rest : Lean.Expr := mkConst cs[0]!
  let mut pos := 0
  let mut toks : List Lean.Expr := []
  let mut j := 0
  for p in ps do
    let mut parts : Array Lean.Expr := #[]
    while pos < p.hi do
      let e := starts[ci + 1]!
      if e ≤ p.hi then
        parts := parts.push rest
        pos := e
        ci := ci + 1
        if h : ci < cs.size then rest := mkConst cs[ci]
      else
        let n := mkNatLit (p.hi - pos)
        parts := parts.push (mkApp3 (mkConst ``List.take [Level.zero]) u8T n rest)
        rest := mkApp3 (mkConst ``List.drop [Level.zero]) u8T n rest
        pos := p.hi
    let mut b := parts.back!
    for x in parts.pop.reverse do
      b := mkApp3 (mkConst ``List.append [Level.zero]) u8T x b
    let tn := tokName dn j
    let pb := (bs.extract p.lo p.hi).toList
    if p.run then
      let some es := chunkL pb | throwError "#scan_toks: piece {j} of {dn} does not scan"
      liftCoreM <| addD (tn ++ `r) entsT (listX (mkConst ``PEnt) (es.map LitCmd.entX))
      toks := mkApp2 (mkConst ``Tok.ents) b (mkConst (tn ++ `r)) :: toks
    else
      let some ls := splitLines pb | throwError "#scan_toks: piece {j} of {dn} has no lines"
      liftCoreM <| addD (tn ++ `r) linesT (listX bytesT (ls.map bytesX))
      toks := mkApp2 (mkConst ``Tok.lns) b (mkConst (tn ++ `r)) :: toks
    j := j + 1
  let tokT := mkConst ``Tok
  liftCoreM <| addD (dn ++ `toks) (mkApp (mkConst ``List [Level.zero]) tokT) (listX tokT toks.reverse)
  let nr : Nat := (ps.filter (·.run)).size
  logInfo m!"{dn}: {lines.size} lines, {ps.size} pieces, {nr} of them runs of entry lines"

/-- The pieces of the dump `d`: the piece, its bytes, its reading, whether it is a run. -/
def toksOf (env : Environment) (d : Lean.Name) : Array (Lean.Expr × Lean.Expr × Lean.Expr × Bool) := Id.run do
  let some v := (env.find? (d ++ `toks)).bind (·.value?) | return #[]
  let mut e := v
  let mut r := #[]
  while e.isAppOfArity ``List.cons 3 do
    let t := e.appFn!.appArg!
    r := r.push (t, t.appFn!.appArg!, t.appArg!, t.isAppOf ``Tok.ents)
    e := e.appArg!
  return r

/-- `#scan_ok d k n`: the kernel's check of the readings of the pieces `j` of `d` with `j % n = k`. -/
elab "#scan_ok " d:ident k:num n:num : command => do
  let dn ← liftCoreM <| realizeGlobalConstNoOverload d
  let ts := toksOf (← getEnv) dn
  let mut cnt := 0
  for j in [0:ts.size] do
    if j % n.getNat == k.getNat then
      let (_, b, r, run) := ts[j]!
      let (f, ty) := if run then (mkConst ``chunkK, entsT) else (mkConst ``splitLines, linesT)
      let o := mkApp (mkConst ``Option [Level.zero]) ty
      let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) ty r
      liftCoreM <| addT (tokName dn j ++ `ok) (mkApp3 (mkConst ``Eq [Level.one]) o (mkApp f b) rhs)
        (mkApp2 (mkConst ``Eq.refl [Level.one]) o rhs)
      cnt := cnt + 1
  logInfo m!"{dn}: {cnt} of {ts.size} pieces"

/-- `#scan_all d thm`: `thm : TokOK d.toks`, from the pieces' checks. -/
elab "#scan_all " d:ident thm:ident : command => do
  let dn ← liftCoreM <| realizeGlobalConstNoOverload d
  let ts := toksOf (← getEnv) dn
  let ns ← getCurrNamespace
  let tokT := mkConst ``Tok
  let mut l := mkApp (mkConst ``List.nil [Level.zero]) tokT
  let mut p := mkConst ``tok_nil
  for j' in [0:ts.size] do
    let j := ts.size - 1 - j'
    let (t, b, r, run) := ts[j]!
    p := mkAppN (mkConst (if run then ``tok_ents else ``tok_lns)) #[b, r, l, mkConst (tokName dn j ++ `ok), p]
    l := mkApp3 (mkConst ``List.cons [Level.zero]) tokT t l
  liftCoreM <| addT (ns ++ thm.getId) (mkApp (mkConst ``TokOK) (mkConst (dn ++ `toks))) p

end ConLecheX86.Hand.PinTie
