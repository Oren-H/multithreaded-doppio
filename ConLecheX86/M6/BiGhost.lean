module

public import ConLecheX86.M6.BiRun

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin

/-! ## Ghost values and the ghost step -/

/-- A slot's value on the ghost side. -/
inductive BV where
  | s (x : String)
  | n (x : Name)
  | l (x : Level)
  | ls (x : List Level)
  | e (x : Expr)
  | r (x : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The ghost run state: the slots and the FLAG list (newest first). -/
structure BG where
  H : Nat → Option BV
  flags : List (Name × Nat)

/-- The empty ghost slots. -/
def emptyG : Nat → Option BV := fun _ => none

/-- Slot reads by sort. -/
def gS (H : Nat → Option BV) (i : Nat) : Option String :=
  match rdS H i with | some (.s x) => some x | _ => none
def gN (H : Nat → Option BV) (i : Nat) : Option Name :=
  match rdS H i with | some (.n x) => some x | _ => none
def gL (H : Nat → Option BV) (i : Nat) : Option Level :=
  match rdS H i with | some (.l x) => some x | _ => none
def gLs (H : Nat → Option BV) (i : Nat) : Option (List Level) :=
  match rdS H i with | some (.ls x) => some x | _ => none
def gE (H : Nat → Option BV) (i : Nat) : Option Expr :=
  match rdS H i with | some (.e x) => some x | _ => none
def gR (H : Nat → Option BV) (i : Nat) : Option Nat :=
  match rdS H i with | some (.r x) => some x | _ => none

/-- **One ghost step** (`stepH` on values). -/
def stepG (strs : List UInt8) (g : BG) (s : BiStep) : Option BG :=
  if cBIH ≤ s.dst then none else
  let put : BV → Option BG := fun v => some { g with H := upd g.H s.dst v }
  match s.op with
  | 1 => do let x ← strOf strs s.a s.b; put (.s x)
  | 2 => put (.n .anonymous)
  | 3 => do let p ← gN g.H s.a; let x ← gS g.H s.b; put (.n (.str p x))
  | 4 => put (.l .zero)
  | 5 => do let u ← gL g.H s.a; put (.l (.succ u))
  | 6 => do let u ← gL g.H s.a; let v ← gL g.H s.b; put (.l (.max u v))
  | 7 => do let n ← gN g.H s.a; put (.l (.param n))
  | 8 => do
    let us ← if s.a + s.b ≤ cBIH then (List.range s.b).mapM (fun j => gL g.H (s.a + j)) else none
    put (.ls us)
  | 9 => do let u ← gL g.H s.a; put (.e (.sort u))
  | 10 => do let n ← gN g.H s.a; let us ← gLs g.H s.b; put (.e (.const n us))
  | 11 => put (.e (.bvar s.a))
  | 12 => do let t ← gE g.H s.b; put (.e (.fvar s.a t))
  | 13 => do let f ← gE g.H s.a; let x ← gE g.H s.b; put (.e (.app f x))
  | 14 => do let t ← gE g.H s.a; let x ← gE g.H s.b; put (.e (.lam t x))
  | 15 => do let t ← gE g.H s.a; let x ← gE g.H s.b; put (.e (.forallE t x))
  | 16 => do let v ← rdS g.H s.a; put v
  | 17 => put (.r s.a)
  | 18 => do
    let n ← gN g.H s.a
    if s.b ≤ 255 then some { g with flags := (n, s.b) :: g.flags } else none
  | 19 => do let n ← gN g.H s.a; let e ← gE g.H s.b; put (.e (.proj n 0 e))
  | 20 => put (.e (.lit (.natVal (s.a + s.b))))
  | _ => none

/-- **The ghost run of a word list.** -/
def runG (strs : List UInt8) : List Nat → BG → Option BG
  | [], g => some g
  | w :: ws, g => do runG strs ws (← stepG strs g (decStep w))

/-! ## The ghost view (`wkOfH` on values) -/

/-- A recursor rule's slots, on values. -/
def ruleG (H : Nat → Option BV) (q : Nat) : Option RecRule := do
  let c ← gN H q
  let nf ← gR H (q + 1)
  let fc ← gR H (q + 2)
  let nl ← gR H (q + 3)
  let lv ← if nl ≤ 1 then (List.range nl).mapM (fun j => gL H (q + 4 + j)) else none
  let rhs ← gE H (q + 5)
  let fire ← if fc = 0 then some RecRuleFire.plain else if fc = 2 then some (.levels lv) else none
  pure ⟨c, nf, fire, rhs⟩

def recG (H : Nat → Option BV) (b : Nat) : Option ConstantInfo := do
  let kind ← gR H b
  let nm ← gN H (b + 1)
  let ty ← gE H (b + 2)
  let p ← gR H (b + 3)
  let lps ← if p ≤ 2 then (List.range p).mapM (fun j => gN H (b + 4 + j)) else none
  let cv : ConstantVal := ⟨nm, lps, ty⟩
  if kind = 1 then do
    let np ← gR H (b + 6)
    let ni ← gR H (b + 7)
    let eta ← gR H (b + 8)
    let nz ← gR H (b + 9)
    let fl ← gR H (b + 10)
    let na ← gR H (b + 11)
    let all ← if na ≤ 1 then (List.range na).mapM (fun j => gN H (b + 12 + j)) else none
    let nc ← gR H (b + 13)
    let ctors ← if nc ≤ 1 then (List.range nc).mapM (fun j => gN H (b + 14 + j)) else none
    if eta ≤ 1 ∧ nz ≤ 1 ∧ fl = 0 then
      some (.indInfo cv ⟨eta == 1, all, np, ni, ctors, nz == 1, none⟩)
    else none
  else if kind = 2 then do
    let np ← gR H (b + 6)
    let nf ← gR H (b + 7)
    let ind ← gN H (b + 8)
    some (.ctorInfo cv np nf ind)
  else if kind = 3 then do
    let mi ← gR H (b + 6)
    let rp ← gR H (b + 7)
    let k ← gR H (b + 8)
    let nr ← gR H (b + 9)
    let rules ← if nr ≤ 2 then (List.range nr).mapM (fun j => ruleG H (b + 10 + 8 * j)) else none
    if k ≤ 1 then some (.recInfo cv mi rp (k == 1) rules) else none
  else if kind = 4 then some (.axiomInfo cv)
  else none

/-- A certificate's slots, on values (`certH`). -/
def certG (H : Nat → Option BV) (b : Nat) : Option (List (List Expr × Expr)) := do
  let n ← gR H b
  if n ≤ 3 then
    (List.range n).mapM fun s => do
      let q := b + 1 + 5 * s
      let nh ← gR H q
      let h1 ← gE H (q + 1)
      let hs ← if nh = 1 then some [h1] else if nh = 2 then do pure [h1, ← gE H (q + 2)] else none
      let e ← gE H (q + 3)
      pure (hs, e)
  else none

/-- The records `[r, r + n)`, on values. -/
def recsG (H : Nat → Option BV) (r n : Nat) : Option (List ConstantInfo) :=
  (List.range n).mapM fun j => recG H (recBase (r + j))

/-- The basis blocks, on values. -/
def blocksG (H : Nat → Option BV) : Nat → List Nat → Option (List (List ConstantInfo))
  | _, [] => some []
  | r, n :: ns => do
    let b ← recsG H r n
    let bs ← blocksG H (r + n) ns
    pure (b :: bs)

/-- The `WK` view on values. -/
structure WKV where
  names : List Name
  anon : Name
  lzero : Level
  basis : List (List ConstantInfo)
  quotLifted : List ConstantInfo
  certs : List (List (List Expr × Expr))
  deriving DecidableEq

/-- **The ghost view** (`wkOfH` on values). -/
def wkG (H : Nat → Option BV) : Option WKV := do
  let names ← WkN.all.mapM fun k => gN H k.idx
  let nA ← gN H 65
  let lZ ← gL H 66
  let bs ← blocksG H 0 basisSizes
  let ql ← recsG H 16 2
  let cs ← (List.range 8).mapM fun c => certG H (certBase c)
  pure ⟨names, nA, lZ, bs, ql, cs⟩

/-- **What bi_init must build**: con-leche's own constants. -/
def wkExpected : WKV :=
  ⟨WkN.all.map (·.name), .anonymous, .zero, basisKinds.map BasisKind.decls, quotLiftedPins,
    natDivModNames.map divModCertStmts⟩

/-- The ghost FLAG list's answer for a name: the newest entry's byte; 0 if none. -/
def flagG (flags : List (Name × Nat)) (n : Name) : Nat :=
  match flags.find? (·.1 == n) with
  | some (_, b) => b
  | none => 0

/-- The flag of a con-leche name (M6's `wkFlag` of the first well-known name that is it; 0 if none). -/
def flagOfW (n : Name) : Nat :=
  match WkN.all.find? (fun k => k.name == n) with
  | some k => (wkFlag k).toNat
  | none => 0

/-- **The ghost FLAG list is con-leche's name flags** (a finite check): every name in the list answers its
flag, and every well-known name with a nonzero flag is in the list. -/
def flagFacts (flags : List (Name × Nat)) : Bool :=
  flags.all (fun p => flagG flags p.1 == flagOfW p.1) &&
    WkN.all.all (fun k => wkFlag k == 0 || flags.any (·.1 == k.name))

/-- **THE PINNED TABLE'S FACT** (kernel `decide`, no other axiom): the ghost run of `biSteps` succeeds, its
view is con-leche's constants, and its FLAG list is con-leche's name flags. -/
theorem biTable_ok :
    ((runG biStrs biSteps ⟨emptyG, []⟩).bind fun g => (wkG g.H).map fun v => (v, flagFacts g.flags)) =
      some (wkExpected, true) := by
  decide +kernel

end ConLecheX86.Link
