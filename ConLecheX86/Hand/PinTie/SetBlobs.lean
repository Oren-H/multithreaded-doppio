import Lean
import ConLecheX86.Hand.PinTie.SetW
import ConLecheX86.Hand.PinTie.Lit
import ConLecheX86.Hand.PinTie.KRfl
import ConLeche.Kernel.NatOpPins

namespace ConLecheX86.Hand.PinTie

open ConLeche ConLecheX86.Model ConLecheX86.Model.Pins

/-- One operation object with its blobs' terms. -/
structure VOp where
  op : String
  pin : Expr
  proofs : List Expr
  typePins : List (String × Expr)

/-- A dump with its blobs' terms. -/
structure VDump where
  toolchain : String
  ops : List VOp

/-- con-leche's variant from a dump with terms. -/
def setV (d : VDump) : Option NatOpPinSet := do
  let ops ← opOrder.mapM fun n => d.ops.find? (·.op == n)
  let tps ← ops.mapM fun o => o.typePins.mapM fun p => (nameG p.1).map fun n => (n, p.2)
  mkSet d.toolchain (ops.map (·.pin)) (ops.map (·.proofs)) tps

/-- Two lists related element by element. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a : α} {b : β} {l : List α} {m : List β} : R a b → All2 R l m → All2 R (a :: l) (b :: m)

/-- The operation object's blobs decode to the terms. -/
structure ORel (o : POp) (v : VOp) : Prop where
  op : o.op = v.op
  pin : blobE o.pin = some v.pin
  proofs : All2 (fun b e => blobE b = some e) o.proofs v.proofs
  typePins : All2 (fun (p : String × PBlob) (q : String × Expr) => p.1 = q.1 ∧ blobE p.2 = some q.2)
    o.typePins v.typePins

/-- The dump's blobs decode to the terms. -/
structure DRel (d : PDump) (v : VDump) : Prop where
  toolchain : d.toolchain = v.toolchain
  ops : All2 ORel d.ops v.ops

theorem All2.mapM {α β : Type} {f : α → Option β} {l : List α} {m : List β}
    (h : All2 (fun a b => f a = some b) l m) : l.mapM f = some m := by
  induction h with
  | nil => rfl
  | cons ha _ ih => simp only [List.mapM_cons, ha, ih, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem find_rel {l : List POp} {m : List VOp} (h : All2 ORel l m) (n : String) :
    (l.find? (·.op == n) = none ∧ m.find? (·.op == n) = none) ∨
      ∃ o v, l.find? (·.op == n) = some o ∧ m.find? (·.op == n) = some v ∧ ORel o v := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b l m hab _ ih =>
    simp only [List.find?_cons, hab.op]
    cases b.op == n with
    | true => exact .inr ⟨a, b, rfl, rfl, hab⟩
    | false => exact ih

theorem mapM_find_rel {l : List POp} {m : List VOp} (h : All2 ORel l m) : ∀ (ns : List String) {vs : List VOp},
    (ns.mapM fun n => m.find? (·.op == n)) = some vs →
      ∃ os, (ns.mapM fun n => l.find? (·.op == n)) = some os ∧ All2 ORel os vs
  | [], vs, hv => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hv
    subst hv; exact ⟨[], rfl, .nil⟩
  | n :: ns, vs, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hv
    obtain ⟨v, h1, vs', h2, rfl⟩ := hv
    obtain ⟨os, h3, h4⟩ := mapM_find_rel h ns h2
    rcases find_rel h n with ⟨-, h5⟩ | ⟨o, v', h5, h6, h7⟩
    · rw [h1] at h5; exact nomatch h5
    · rw [h1, Option.some.injEq] at h6
      subst h6
      exact ⟨o :: os, by simp only [List.mapM_cons, h5, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def],
        .cons h7 h4⟩

theorem pins_rel {os : List POp} {vs : List VOp} (h : All2 ORel os vs) :
    os.mapM (fun o => blobE o.pin) = some (vs.map (·.pin)) := by
  induction h with
  | nil => rfl
  | cons ho _ ih =>
    simp only [List.mapM_cons, ho.pin, ih, List.map_cons, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem proofs_rel {os : List POp} {vs : List VOp} (h : All2 ORel os vs) :
    os.mapM (fun o => o.proofs.mapM blobE) = some (vs.map (·.proofs)) := by
  induction h with
  | nil => rfl
  | cons ho _ ih =>
    simp only [List.mapM_cons, ho.proofs.mapM, ih, List.map_cons, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]

theorem typePins_rel1 {l : List (String × PBlob)} {m : List (String × Expr)}
    (h : All2 (fun (p : String × PBlob) (q : String × Expr) => p.1 = q.1 ∧ blobE p.2 = some q.2) l m) :
    (l.mapM fun (s, bl) => opt2 Prod.mk (nameOfStr s) (blobE bl)) =
      m.mapM fun p => (nameG p.1).map fun n => (n, p.2) := by
  induction h with
  | nil => rfl
  | @cons a b l m hab _ ih =>
    have h1 : opt2 Prod.mk (nameOfStr a.1) (blobE a.2) = (nameG b.1).map fun n => (n, b.2) := by
      rw [hab.1, hab.2, nameG_eq]
      cases nameOfStr b.1 <;> rfl
    simp only [List.mapM_cons, h1, ih]

theorem typePins_rel {os : List POp} {vs : List VOp} (h : All2 ORel os vs) :
    (os.mapM fun o => o.typePins.mapM fun (s, bl) => opt2 Prod.mk (nameOfStr s) (blobE bl)) =
      vs.mapM fun o => o.typePins.mapM fun p => (nameG p.1).map fun n => (n, p.2) := by
  induction h with
  | nil => rfl
  | cons ho _ ih => simp only [List.mapM_cons, typePins_rel1 ho.typePins, ih]

/-- **A variant's value, from the values of its blobs.** -/
theorem setE_of_rel {d : PDump} {v : VDump} (h : DRel d v) {ps : NatOpPinSet} (hv : setV v = some ps) :
    setE d = some ps := by
  simp only [setV, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨vs, h1, tps, h2, h3⟩ := hv
  obtain ⟨os, h4, h5⟩ := mapM_find_rel h.ops opOrder h1
  have h4' : opOrder.mapM (findOp d) = some os := h4
  simp only [setE, h4', pins_rel h5, proofs_rel h5, typePins_rel h5, h2, h.toolchain, Option.bind_eq_bind,
    Option.bind_some, h3]

/-- A read of the trie by its recursor. -/
noncomputable def getR (t : T) : Nat → Option PVal :=
  T.rec (fun v i => cond (Nat.beq i 0) v none)
    (fun _ _ gl gr i => cond (Nat.beq (Nat.mod i 2) 0) (gl (Nat.div i 2)) (gr (Nat.div i 2))) t

/-- A write into the trie by its recursor. -/
noncomputable def setR (t : T) (v : PVal) : Nat → T :=
  T.rec (fun w i => cond (Nat.beq i 0) (.leaf (some v)) (.leaf w))
    (fun l r sl sr i => cond (Nat.beq (Nat.mod i 2) 0) (.node (sl (Nat.div i 2)) r) (.node l (sr (Nat.div i 2)))) t

theorem getR_eq : ∀ (t : T) (i : Nat), getR t i = t.get i
  | .leaf v, i => by
    show cond (Nat.beq i 0) v none = if i == 0 then v else none
    show cond (i == 0) v none = _
    cases i == 0 <;> rfl
  | .node l r, i => by
    show cond (Nat.beq (i % 2) 0) (getR l (i / 2)) (getR r (i / 2)) = if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)
    rw [getR_eq l, getR_eq r]
    show cond (i % 2 == 0) _ _ = _
    cases i % 2 == 0 <;> rfl

theorem setR_eq : ∀ (t : T) (v : PVal) (i : Nat), setR t v i = t.set i v
  | .leaf w, v, i => by
    show cond (i == 0) (T.leaf (some v)) (.leaf w) = if i == 0 then .leaf (some v) else .leaf w
    cases i == 0 <;> rfl
  | .node l r, v, i => by
    show cond (i % 2 == 0) (T.node (setR l v (i / 2)) r) (.node l (setR r v (i / 2))) =
      if i % 2 == 0 then .node (l.set (i / 2) v) r else .node l (r.set (i / 2) v)
    rw [setR_eq l, setR_eq r]
    cases i % 2 == 0 <;> rfl

/-- The table's run by the recursor. -/
noncomputable def tabR (es : List PEnt) : Nat → T → Option T :=
  List.rec (fun _ t => some t)
    (fun en _ ih j t => Option.rec none (fun v => ih (Nat.succ j) (setR t v j)) (entF (getR t) en)) es

theorem tabR_eq : ∀ (es : List PEnt) (j : Nat) (t : T), tabR es j t = tabT j t es
  | [], _, _ => rfl
  | en :: es, j, t => by
    have hg : getR t = t.get := funext (getR_eq t)
    show (Option.rec none (fun v => tabR es (j + 1) (setR t v j)) (entF (getR t) en) : Option T) = _
    rw [hg, tabT]
    cases entF t.get en with
    | none => rfl
    | some v => show tabR es (j + 1) (setR t v j) = _; rw [tabR_eq es, setR_eq]

/-- `blobT` by the recursors. -/
noncomputable def blobR (D : Nat) (bl : PBlob) : Option Expr :=
  Option.rec none (fun t => getEF (getR t) bl.root) (tabR bl.ents 0 (T.empty D))

/-- **The value by the recursors is the trie twin's value.** -/
theorem blobR_eq (D : Nat) (bl : PBlob) : blobR D bl = blobT D bl := by
  unfold blobR blobT
  rw [tabR_eq]
  cases tabT 0 (T.empty D) bl.ents with
  | none => rfl
  | some t => show getEF (getR t) bl.root = _; rw [funext (getR_eq t)]; rfl

/-- A blob's value by the trie twin of depth `D`. -/
theorem blob_ok (D : Nat) {bl : PBlob} {e : Expr} (hs : bl.ents.length ≤ 2 ^ D) (h : blobR D bl = some e) :
    blobE bl = some e := by rw [← blobT_eq D bl hs, ← blobR_eq]; exact h

/-- The term of a blob that decodes: for the pin of `Char.ofNat`, which con-leche's variant does not keep and has no
constant for. -/
noncomputable def pinOf (D : Nat) (bl : PBlob) : Expr := (blobR D bl).getD (.bvar 0)

theorem pinOf_ok (D : Nat) {bl : PBlob} (hs : bl.ents.length ≤ 2 ^ D) (h : (blobR D bl).isSome = true) :
    blobE bl = some (pinOf D bl) := by
  rw [← blobT_eq D bl hs, ← blobR_eq]
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  rw [pinOf, he]; rfl

/-! ## The commands -/

namespace SetCmd

open Lean Elab Command

def V (n : String) : Lean.Name := (`ConLecheX86.Hand.PinTie).str n

/-- con-leche's constant for a blob constant. -/
def clName (n : Lean.Name) : Lean.Name :=
  match n with
  | .str _ s => (`ConLeche).str ((s.drop 5).toString)
  | _ => n

partial def elems (e : Lean.Expr) : List Lean.Expr :=
  if e.isAppOfArity ``List.cons 3 then e.appFn!.appArg! :: elems e.appArg! else []

/-- The blobs of a dump literal in order. -/
def blobsOf (env : Environment) (d : Lean.Name) : List Lean.Name :=
  match (env.find? d).bind (·.value?) with
  | none => []
  | some v => (elems v.appArg!).flatMap fun o =>
    let a := o.getAppArgs
    a[1]!.constName! :: (elems a[2]!).map (·.constName!) ++ (elems a[3]!).map fun p => p.appArg!.constName!

/-- The number of entries of a blob constant. -/
partial def nEnts (e : Lean.Expr) : Nat :=
  if e.isAppOfArity ``List.cons 3 then nEnts e.appArg! + 1
  else if e.isAppOfArity ``List.append 3 then nEnts e.appFn!.appArg! + nEnts e.appArg! else 0

partial def depthFor (n : Nat) (d : Nat := 0) : Nat := if n ≤ 2 ^ d then d else depthFor n (d + 1)

def exT : Lean.Expr := mkConst ``ConLeche.Expr
def strT : Lean.Expr := mkConst ``String
def z : Lean.Level := Level.zero

def listX (ty : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  xs.foldr (fun b r => mkApp3 (mkConst ``List.cons [z]) ty b r) (mkApp (mkConst ``List.nil [z]) ty)

/-- The term in the place of a blob: con-leche's constant, or the blob's own value where con-leche has none. -/
def termOf (env : Environment) (b : Lean.Name) : Lean.Expr :=
  if env.contains (clName b) then mkConst (clName b)
  else mkApp2 (mkConst ``pinOf)
    (mkNatLit (depthFor (nEnts (((env.find? b).bind (·.value?)).getD exT).appArg!))) (mkConst b)

/-- `#set_blobs i`: the dump `dLit<i>` with con-leche's constants in the places of its blobs. -/
elab "#set_blobs " i:num : command => do
  let env ← getEnv
  let some dv := (env.find? (V s!"dLit{i.getNat}")).bind (·.value?) | throwError "#set_blobs: no dump"
  let cl (b : Lean.Expr) : Lean.Expr := termOf env b.constName!
  let pairT := mkApp2 (mkConst ``Prod [z, z]) strT exT
  let ops := (elems dv.appArg!).map fun o =>
    let a := o.getAppArgs
    let prs := (elems a[2]!).map cl
    let tps := (elems a[3]!).map fun p =>
      mkApp4 (mkConst ``Prod.mk [z, z]) strT exT p.appFn!.appArg! (cl p.appArg!)
    mkApp4 (mkConst ``VOp.mk) a[0]! (cl a[1]!) (listX exT prs) (listX pairT tps)
  let v := mkApp2 (mkConst ``VDump.mk) dv.appFn!.appArg! (listX (mkConst ``VOp) ops)
  liftCoreM <| addDecl (.defnDecl { name := V s!"vLit{i.getNat}", levelParams := [], type := mkConst ``VDump, value := v,
                                    hints := .regular 0, safety := .safe })

def addT (n : Lean.Name) (ty v : Lean.Expr) : CoreM Unit :=
  addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := v })

def okTy (b t : Lean.Expr) : Lean.Expr :=
  let o := mkApp (mkConst ``Option [z]) exT
  mkApp3 (mkConst ``Eq [Level.one]) o (mkApp (mkConst ``blobE) b) (mkApp2 (mkConst ``Option.some [z]) exT t)

/-- `#set_ok i k n`: the kernel's check of the blobs `j` of `dLit<i>` with `j % n = k`, largest first. -/
elab "#set_ok " i:num k:num n:num : command => do
  let env ← getEnv
  let bs := (blobsOf env (V s!"dLit{i.getNat}")).toArray.map fun b =>
    (b, nEnts (((env.find? b).bind (·.value?)).getD exT).appArg!)
  let bs := bs.qsort fun a b => a.2 > b.2
  let o := mkApp (mkConst ``Option [z]) exT
  let mut cnt := 0
  for j in [0:bs.size] do
    if j % n.getNat == k.getNat then
      let (b, m) := bs[j]!
      let D := mkNatLit (depthFor m)
      let t := termOf env b
      let hasC := env.contains (clName b)
      let len := mkApp2 (mkConst ``List.length [z]) (mkConst ``PEnt) (mkApp (mkConst ``PBlob.ents) (mkConst b))
      let pw := mkApp2 (mkConst ``Nat.pow) (mkNatLit 2) D
      let run := b.appendAfter "_run"
      let lenN := b.appendAfter "_len"
      let dec := mkApp2 (mkConst ``blobR) D (mkConst b)
      let boolT := mkConst ``Bool
      let tt := mkConst ``Bool.true
      let isTrue (x : Lean.Expr) := mkApp3 (mkConst ``Eq [Level.one]) boolT x tt
      let rflT := mkApp2 (mkConst ``Eq.refl [Level.one]) boolT tt
      if hasC then
        let rhs := mkApp2 (mkConst ``Option.some [z]) exT t
        liftCoreM <| addT run (mkApp3 (mkConst ``Eq [Level.one]) o dec rhs) (mkApp2 (mkConst ``Eq.refl [Level.one]) o rhs)
      else
        liftCoreM <| addT run (isTrue (mkApp2 (mkConst ``Option.isSome [z]) exT dec)) rflT
      liftCoreM <| addT lenN (isTrue (mkApp2 (mkConst ``Nat.ble) len pw)) rflT
      let hs := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) len pw (mkConst lenN)
      let pf := if hasC then mkAppN (mkConst ``blob_ok) #[D, mkConst b, t, hs, mkConst run]
        else mkAppN (mkConst ``pinOf_ok) #[D, mkConst b, hs, mkConst run]
      liftCoreM <| addT (b.appendAfter "_ok") (okTy (mkConst b) t) pf
      cnt := cnt + 1
  logInfo m!"dump {i.getNat}: {cnt} of {bs.size} blobs"

theorem pair_ok {s : String} {bl : PBlob} {e : ConLeche.Expr} (h : blobE bl = some e) :
    (s, bl).1 = (s, e).1 ∧ blobE (s, bl).2 = some (s, e).2 := ⟨rfl, h⟩

/-- `#set_all i thm`: `thm : DRel dLit<i> vLit<i>`, from the blobs' checks. -/
elab "#set_all " i:num t:ident : command => do
  let ns ← getCurrNamespace
  let d := mkConst (V s!"dLit{i.getNat}")
  let v := mkConst (V s!"vLit{i.getNat}")
  let some dv := ((← getEnv).find? d.constName!).bind (·.value?) | throwError "#set_all: no dump"
  let ok (b : Lean.Expr) := Lean.mkIdent (b.constName!.appendAfter "_ok")
  let ops ← (elems dv.appArg!).mapM fun o => do
    let a := o.getAppArgs
    let mut prs ← `(All2.nil)
    for b in (elems a[2]!).reverse do prs ← `(All2.cons $(ok b) $prs)
    let mut tps ← `(All2.nil)
    for p in (elems a[3]!).reverse do tps ← `(All2.cons (pair_ok $(ok p.appArg!)) $tps)
    `(ORel.mk rfl $(ok a[1]!) $prs $tps)
  let mut all ← `(All2.nil)
  for o in ops.reverse do all ← `(All2.cons $o $all)
  let ty := mkApp2 (mkConst ``DRel) d v
  let pf ← liftTermElabM do
    let e ← Term.elabTermEnsuringType (← `(DRel.mk rfl $all)) (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  liftCoreM <| addT (ns ++ t.getId) ty pf

end SetCmd

end ConLecheX86.Hand.PinTie
