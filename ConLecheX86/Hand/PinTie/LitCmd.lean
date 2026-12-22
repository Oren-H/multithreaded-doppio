import Lean
import ConLecheX86.M6.PinsScan

namespace ConLecheX86.Hand.PinTie.LitCmd

open Lean Elab Command ConLecheX86.Model.Pins

def P (n : String) : Name := (`ConLecheX86.Model.Pins).append n.toName

def refE : PRef → Expr
  | .idx i => mkApp (mkConst (P "PRef.idx")) (mkRawNatLit i)
  | .anon => mkConst (P "PRef.anon")
  | .lzero => mkConst (P "PRef.lzero")

def listLit (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

partial def joinBalanced (ty : Expr) (xs : Array Expr) : Expr :=
  if xs.size == 0 then mkApp (mkConst ``List.nil [Level.zero]) ty
  else if xs.size == 1 then xs[0]!
  else
    let mid := xs.size / 2
    mkApp3 (mkConst ``List.append [Level.zero]) ty (joinBalanced ty (xs.extract 0 mid))
      (joinBalanced ty (xs.extract mid xs.size))

/-- A long list as a balanced `++` of segments of 256 elements. -/
def segList (ty : Expr) (xs : Array Expr) : Expr := Id.run do
  let mut segs : Array Expr := #[]
  let mut i := 0
  while i < xs.size do
    segs := segs.push (listLit ty (xs.extract i (i + 256)))
    i := i + 256
  return joinBalanced ty segs

def c (n : String) : Expr := mkConst (P s!"PEnt.{n}")

def entX : PEnt → Expr
  | .ns p s => mkApp2 (c "ns") (refE p) (mkStrLit s)
  | .nn p i => mkApp2 (c "nn") (refE p) (mkRawNatLit i)
  | .ls u => mkApp (c "ls") (refE u)
  | .lM u v => mkApp2 (c "lM") (refE u) (refE v)
  | .lI u v => mkApp2 (c "lI") (refE u) (refE v)
  | .lp n => mkApp (c "lp") (refE n)
  | .b i => mkApp (c "b") (mkRawNatLit i)
  | .f i ty => mkApp2 (c "f") (mkRawNatLit i) (refE ty)
  | .s u => mkApp (c "s") (refE u)
  | .c n us => mkApp2 (c "c") (refE n) (listLit (mkConst (P "PRef")) (us.toArray.map refE))
  | .a f x => mkApp2 (c "a") (refE f) (refE x)
  | .lam ty b => mkApp2 (c "lam") (refE ty) (refE b)
  | .fa ty b => mkApp2 (c "fa") (refE ty) (refE b)
  | .le ty v b => mkApp3 (c "le") (refE ty) (refE v) (refE b)
  | .ln v => mkApp (c "ln") (mkRawNatLit v)
  | .lstr s => mkApp (c "lstr") (mkStrLit s)
  | .p sn i e => mkApp3 (c "p") (refE sn) (mkRawNatLit i) (refE e)

def blobX (bl : PBlob) : Expr :=
  mkApp2 (mkConst (P "PBlob.mk")) (refE bl.root) (segList (mkConst (P "PEnt")) (bl.ents.toArray.map entX))

def opStem : String → Option String
  | "Nat.div" => some "natDiv" | "Nat.mod" => some "natMod" | "Nat.gcd" => some "natGcd"
  | "Nat.land" => some "natLand" | "Nat.lor" => some "natLor" | "Nat.xor" => some "natXor"
  | "Nat.shiftLeft" => some "natShiftLeft" | "Nat.shiftRight" => some "natShiftRight"
  | "String" => some "string" | "String.ofList" => some "ofList" | "Char.ofNat" => some "charOfNat"
  | _ => none

def ns : Name := `ConLecheX86.Hand.PinTie

/-- Add a closed definition. -/
def addDef (n : Name) (ty val : Expr) : CoreM Unit :=
  addDecl (Declaration.defnDecl
    { name := n, levelParams := [], type := ty, value := val, hints := ReducibilityHints.opaque,
      safety := DefinitionSafety.safe })

/-- The blob's constant name in variant `vi`: after the con-leche constant for the first operation object of
each name of `opOrder`; positional for any other. -/
def blobName (vi : String) (k : Nat) (first : Bool) (op : String) (role : String) (j : Option Nat) : Name :=
  match opStem op, first with
  | some stem, true =>
    let base := match role, j with
      | "pin", _ => s!"{stem}DeclPin_v{vi}"
      | "proof", some j => s!"{stem}CertProofs_v{vi}_{j}"
      | _, some j => s!"{stem}DeclPinType_v{vi}_{j}"
      | _, none => s!"{stem}_v{vi}"
    ns.str s!"blob_{base}"
  | _, _ =>
    let jj := match j with | some j => s!"_{j}" | none => ""
    ns.str s!"blob_v{vi}_op{k}_{role}{jj}"

/-- Add the literal constants of one scanned dump as variant `vi`. Returns (blobs, entries). -/
def addLit (vi : String) (d : PDump) : CoreM (Nat × Nat) := do
  let blobT := mkConst (P "PBlob")
  let strT := mkConst ``String
  let pairT := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) strT blobT
  let mut opsX : Array Expr := #[]
  let mut seen : List String := []
  let mut nb := 0
  let mut ne := 0
  let mut k := 0
  for o in d.ops do
    let first := !(seen.contains o.op)
    seen := o.op :: seen
    let pn := blobName vi k first o.op "pin" none
    addDef pn blobT (blobX o.pin)
    nb := nb + 1; ne := ne + o.pin.ents.length
    let mut prs : Array Expr := #[]
    let mut j := 0
    for b in o.proofs do
      let n := blobName vi k first o.op "proof" (some j)
      addDef n blobT (blobX b)
      prs := prs.push (mkConst n)
      nb := nb + 1; ne := ne + b.ents.length; j := j + 1
    let mut tps : Array Expr := #[]
    j := 0
    for (s, b) in o.typePins do
      let n := blobName vi k first o.op "type" (some j)
      addDef n blobT (blobX b)
      tps := tps.push (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) strT blobT (mkStrLit s) (mkConst n))
      nb := nb + 1; ne := ne + b.ents.length; j := j + 1
    opsX := opsX.push (mkApp4 (mkConst (P "POp.mk")) (mkStrLit o.op) (mkConst pn)
      (listLit blobT prs) (listLit pairT tps))
    k := k + 1
  let dX := mkApp2 (mkConst (P "PDump.mk")) (mkStrLit d.toolchain) (listLit (mkConst (P "POp")) opsX)
  addDef (ns.str s!"dLit{vi}") (mkConst (P "PDump")) dX
  return (nb, ne)

/-- `#pin_lit <string> <i>`: scan the string's UTF-8 bytes and add the literal of variant `i`. -/
elab "#pin_lit " t:term:max v:num : command => do
  let s ← liftTermElabM do
    let e ← Term.elabTerm t (some (mkConst ``String))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let e ← Meta.whnfR e
    match e with
    | Expr.lit (Literal.strVal s) => pure (s : String)
    | _ => throwError "#pin_lit: not a string literal"
  let bs := s.toUTF8
  let some d := scanDump bs 0 bs.size | throwError "#pin_lit: the dump does not scan"
  let (nb, ne) ← liftCoreM <| addLit (toString v.getNat) d
  logInfo m!"variant {v.getNat}: {d.ops.length} operation objects, {nb} blobs, {ne} entries"

end ConLecheX86.Hand.PinTie.LitCmd
