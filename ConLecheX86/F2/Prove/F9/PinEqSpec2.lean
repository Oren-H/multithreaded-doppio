import ConLecheX86.F2.Prove.F9.PinEqCode2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F10.B3Words
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.Prove.F1.DeclView
import X86WP.Heap.Store
import ConLecheX86.M4a.PinnedLink
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link X86WP.Heap X86WP.Mech X86WP.Loop ConLeche
open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 tagOf pack fld)
open ConLecheX86.Prove.F10.B3 (tagL tagL_of_view tagE tagE_of_view decodeL_succ_view decodeL_two_view
  decodeL_param_view decodeLList_getElem decodeE_fvar_view decodeE_sort_view decodeE_const_view decodeE_two_view
  exitS_tail)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.PinEq
open_if_ns ConLecheX86.Prove.F9.PinEq ConLecheX86.Prove.F9 ConLecheX86.Prove

/-! ## The map block's lists -/

structure MapOK (st : Store) (hs : List (BitVec 32)) (lw : List (BitVec 64)) (aP oR : Nat)
    (lp lr : List Handle) (np nr : List Name) : Prop where
  lpv : ∀ j (hj : j < lp.length), (hs.getD (aP + j) 0#32).toNat = lp[j]
  lp_in : aP + lp.length ≤ hs.length
  hs_lt : hs.length < 2 ^ 60
  len : lr.length = lp.length
  lrv : ∀ j (hj : j < lr.length), ConLecheX86.Prove.F1.Decl.u32At lw oR (j + 1) = lr[j]
  lr_in : 2 * oR + lr.length + 1 ≤ 2 * lw.length
  lw_lt : lw.length < 2 ^ 60
  npv : lp.mapM st.decodeN = some np
  nrv : lr.mapM st.decodeN = some nr

/-! ## The contract -/

structure PArgs (α : Type) where
  S : BitVec 64
  B : BitVec 64
  st : Store
  us : List (BitVec 32)
  hs : List (BitVec 32)
  lb : BitVec 64
  lw : List (BitVec 64)
  M : BitVec 64
  aP : Nat
  oR : Nat
  lp : List Handle
  lr : List Handle
  np : List Name
  nr : List Name
  lo : BitVec 64
  lim : BitVec 64
  r : Handle
  p : Handle
  er : α
  ep : α

/-- The ghost of a call on two other nodes (of another decode type `β`): the same state block, arena, store, lists
and stack area. -/
def PArgs.re {α β : Type} (x : PArgs α) (r p : Handle) (er ep : β) : PArgs β :=
  { S := x.S, B := x.B, st := x.st, us := x.us, hs := x.hs, lb := x.lb, lw := x.lw, M := x.M, aP := x.aP,
    oR := x.oR, lp := x.lp, lr := x.lr, np := x.np, nr := x.nr, lo := x.lo, lim := x.lim, r := r, p := p,
    er := er, ep := ep }

def PCells {α : Type} (x : PArgs α) (rsp : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 x.B x.us ∗ ((x.S + 8192#64) ↦₃₂* x.hs) ∗ (x.lb ↦₆₄* x.lw) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
    (x.M ↦₆₄ BitVec.ofNat 64 x.lp.length) ∗
    ((x.M + 8#64) ↦₆₄ (x.S + 8192#64 + BitVec.ofNat 64 (4 * x.aP))) ∗
    ((x.M + 16#64) ↦₆₄ (x.lb + BitVec.ofNat 64 (8 * x.oR + 4))) ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- The caller-saved registers the three functions never write. -/
def Untouched (t s : MachineData) : Prop := s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

variable [XHost]

/-- **The contract of a lockstep compare** at a decode `dec`, a model compare `f` and the map's substitution `sub`
(`pin_eql`: `decodeL`, `pinEqL`, `Level.subst`; `pin_eqll`: `decodeLs`, `pinEqLs`, `List.map ∘ Level.subst`;
`pin_eqe`: `decodeE`, `pinEqE`, `instantiateLevelParams`), System V, reservation 0 (the frames are in the stack
area of `pre`). -/
def pinC {α : Type} (dec : Store → Handle → Option α) (f : Store → Handle → α → Bool)
    (sub : List Name → List Name → α → α) : Contract (PArgs α) where
  pre x t := PCells x t.regs.rsp.toBitVec
  args x t :=
    t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdx.toBitVec = x.M ∧
    t.regs.rdi.toBitVec.toNat = x.r ∧ t.regs.rsi.toBitVec.toNat = x.p ∧
    x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ MapOK x.st x.hs x.lw x.aP x.oR x.lp x.lr x.np x.nr ∧
    dec x.st x.r = some x.er ∧ dec x.st x.p = some x.ep ∧ x.lo.toNat + 48 ≤ x.lim.toNat
  post x t _ := PCells x t.regs.rsp.toBitVec
  res x t s := s.regs.rax.toBitVec = (if f x.st x.r (sub x.np x.nr x.ep) then 1#64 else 0#64) ∧ Untouched t s
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := X86WP.RdOK x.B (4 * x.us.length) ∧ X86WP.RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
    X86WP.RdOK x.lb (8 * x.lw.length) ∧ X86WP.RdOK (x.S + 56#64) 8 ∧ X86WP.RdOK x.M 24 ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-- The contract for pin handles below `n` (the induction on the pin term). -/
def pinBelow {α : Type} (dec : Store → Handle → Option α) (f : Store → Handle → α → Bool)
    (sub : List Name → List Name → α → α) (n : Nat) : Contract (PArgs α) :=
  { pinC dec f sub with args := fun x t => (pinC dec f sub).args x t ∧ x.p < n }

/-- The map's substitution on a level (`Level.subst np (nr.map .param)`). -/
abbrev subL (np nr : List Name) (u : Level) : Level := Level.subst np (nr.map .param) u
/-- On a level list. -/
abbrev subLs (np nr : List Name) (us : List Level) : List Level := us.map (Level.subst np (nr.map .param))
/-- On a term (`Expr.instantiateLevelParams np (nr.map .param)`). -/
abbrev subE (np nr : List Name) (e : Expr) : Expr := e.instantiateLevelParams np (nr.map .param)

/-- **`pin_eql`'s contract**: `rax = 1` iff `st.pinEqL r (Level.subst np (nr.map .param) (decodeL p))`. -/
abbrev eqlC : Contract (PArgs Level) := pinC Store.decodeL Store.pinEqL subL
/-- **`pin_eqll`'s contract**: `rax = 1` iff `st.pinEqLs r ((decodeLs p).map (Level.subst np (nr.map .param)))`. -/
abbrev eqllC : Contract (PArgs (List Level)) := pinC Store.decodeLs Store.pinEqLs subLs
/-- **`pin_eqe`'s contract**: `rax = 1` iff `st.pinEqE r ((decodeE p).instantiateLevelParams np (nr.map .param))`. -/
abbrev eqeC : Contract (PArgs Expr) := pinC Store.decodeE Store.pinEqE subE

omit [XHost] in
theorem pcells_def {α : Type} (x : PArgs α) (rsp : BitVec 64) : PCells x rsp =
    (X86WP.Heap.pointsToWords32 x.B x.us ∗ ((x.S + 8192#64) ↦₃₂* x.hs) ∗ (x.lb ↦₆₄* x.lw) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
      (x.M ↦₆₄ BitVec.ofNat 64 x.lp.length) ∗
      ((x.M + 8#64) ↦₆₄ (x.S + 8192#64 + BitVec.ofNat 64 (4 * x.aP))) ∗
      ((x.M + 16#64) ↦₆₄ (x.lb + BitVec.ofNat 64 (8 * x.oR + 4))) ∗
      memRegion x.lo (rsp.toNat - x.lo.toNat)) := rfl

theorem pinC_pre {α : Type} (dec : Store → Handle → Option α) (f : Store → Handle → α → Bool)
    (sub : List Name → List Name → α → α) (x : PArgs α) (t : MachineData) :
    (pinC dec f sub).pre x t = PCells x t.regs.rsp.toBitVec := rfl

omit [XHost] in
theorem pcells_re {α β : Type} (x : PArgs α) (r p : Handle) (er ep : β) :
    PCells (x.re r p er ep) = PCells x := rfl

omit [XHost] in
theorem subL_def (np nr : List Name) (u : Level) : subL np nr u = Level.subst np (nr.map .param) u := rfl
omit [XHost] in
theorem subLs_def (np nr : List Name) (us : List Level) :
    subLs np nr us = us.map (Level.subst np (nr.map .param)) := rfl
omit [XHost] in
theorem subE_def (np nr : List Name) (e : Expr) : subE np nr e = e.instantiateLevelParams np (nr.map .param) := rfl

/-! ## The model's compare is the decode's equality -/

omit [XHost] in
theorem ite_pinEqL {st : Store} {r : Handle} {er : Level} (hr : st.decodeL r = some er) (u : Level) :
    (if st.pinEqL r u then 1#64 else 0#64) = (if er = u then 1#64 else 0#64) := by
  have e : (st.pinEqL r u = true) = (er = u) := propext (pinEqL_iff u hr)
  simp only [e]

omit [XHost] in
theorem ite_pinEqLs {st : Store} {r : Handle} {er : List Level} (hr : st.decodeLs r = some er)
    (us : List Level) :
    (if st.pinEqLs r us then 1#64 else 0#64) = (if er = us then 1#64 else 0#64) := by
  have e : (st.pinEqLs r us = true) = (er = us) := propext (pinEqLs_iff us hr)
  simp only [e]

omit [XHost] in
theorem ite_pinEqE {st : Store} {r : Handle} {er : Expr} (hr : st.decodeE r = some er) (e : Expr) :
    (if st.pinEqE r e then 1#64 else 0#64) = (if er = e then 1#64 else 0#64) := by
  have e' : (st.pinEqE r e = true) = (er = e) := propext (pinEqE_iff e hr)
  simp only [e']

/-! ## Lean-level branches of the compare: levels -/

section model
variable {st : Store}

omit [XHost] in
theorem subst_succ (ks : List Name) (vs : List Level) (l : Level) :
    Level.subst ks vs (.succ l) = .succ (Level.subst ks vs l) := rfl
omit [XHost] in
theorem subst_max (ks : List Name) (vs : List Level) (l r : Level) :
    Level.subst ks vs (.max l r) = .max (Level.subst ks vs l) (Level.subst ks vs r) := rfl
omit [XHost] in
theorem subst_imax (ks : List Name) (vs : List Level) (l r : Level) :
    Level.subst ks vs (.imax l r) = .imax (Level.subst ks vs l) (Level.subst ks vs r) := rfl
omit [XHost] in
theorem subst_param (ks : List Name) (vs : List Level) (n : Name) :
    Level.subst ks vs (.param n) = Level.subst.go ks vs n := rfl
omit [XHost] in
theorem go_cons (k : Name) (ks : List Name) (v : Level) (vs : List Level) (n : Name) :
    Level.subst.go (k :: ks) (v :: vs) n = if k = n then v else Level.subst.go ks vs n := rfl
omit [XHost] in
theorem inst_fvar (ks : List Name) (us : List Level) (i : Nat) (ty : Expr) :
    (Expr.fvar i ty).instantiateLevelParams ks us = .fvar i (ty.instantiateLevelParams ks us) := rfl
omit [XHost] in
theorem inst_sort (ks : List Name) (us : List Level) (u : Level) :
    (Expr.sort u).instantiateLevelParams ks us = .sort (Level.subst ks us u) := rfl
omit [XHost] in
theorem inst_const (ks : List Name) (us : List Level) (n : Name) (vs : List Level) :
    (Expr.const n vs).instantiateLevelParams ks us = .const n (vs.map (Level.subst ks us)) := rfl
omit [XHost] in
theorem inst_app (ks : List Name) (us : List Level) (f a : Expr) :
    (Expr.app f a).instantiateLevelParams ks us =
      .app (f.instantiateLevelParams ks us) (a.instantiateLevelParams ks us) := rfl
omit [XHost] in
theorem inst_lam (ks : List Name) (us : List Level) (ty b : Expr) :
    (Expr.lam ty b).instantiateLevelParams ks us =
      .lam (ty.instantiateLevelParams ks us) (b.instantiateLevelParams ks us) := rfl
omit [XHost] in
theorem inst_forallE (ks : List Name) (us : List Level) (ty b : Expr) :
    (Expr.forallE ty b).instantiateLevelParams ks us =
      .forallE (ty.instantiateLevelParams ks us) (b.instantiateLevelParams ks us) := rfl

omit [XHost] in
/-- The map's `go` sends a parameter to a parameter. -/
theorem go_param : ∀ (ks ns : List Name) (n : Name), ∃ m, Level.subst.go ks (ns.map Level.param) n = .param m
  | [], ns, n => ⟨n, by cases ns <;> rfl⟩
  | _ :: _, [], n => ⟨n, rfl⟩
  | k :: ks, m :: ns, n => by
    rw [List.map_cons, go_cons]
    split
    · exact ⟨m, rfl⟩
    · exact go_param ks ns n

omit [XHost] in
/-- The first `j` with `ks[j] = n`: `go` gives `param ns[j]`. -/
theorem go_first : ∀ (ks ns : List Name) (n : Name) (j : Nat) (hj : j < ks.length) (hjn : j < ns.length),
    ks[j] = n → (∀ i (hi : i < ks.length), i < j → ks[i] ≠ n) →
    Level.subst.go ks (ns.map Level.param) n = .param ns[j]
  | [], _, _, _, hj, _, _, _ => absurd hj (by simp)
  | _ :: _, [], _, _, _, hjn, _, _ => absurd hjn (by simp)
  | k :: ks, m :: ns, n, j, hj, hjn, hkj, hlt => by
    rw [List.map_cons, go_cons]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hkj ⊢
      simp only [hkj, ite_true]
    | succ j =>
      have hk : k ≠ n := by
        have := hlt 0 (by simp) (by omega)
        simpa only [List.getElem_cons_zero] using this
      simp only [hk, ite_false]
      simp only [List.getElem_cons_succ] at hkj ⊢
      exact go_first ks ns n j (by simpa using hj) (by simpa using hjn) hkj
        (fun i hi hij => by
          have := hlt (i + 1) (by simpa using hi) (by omega)
          simpa only [List.getElem_cons_succ] using this)

omit [XHost] in
/-- No `ks[j] = n` among the first `|ns|`: `go` leaves the parameter. -/
theorem go_none : ∀ (ks ns : List Name) (n : Name), (∀ i (hi : i < ks.length), ks[i] ≠ n) →
    Level.subst.go ks (ns.map Level.param) n = .param n
  | [], ns, n, _ => by cases ns <;> rfl
  | _ :: _, [], _, _ => rfl
  | k :: ks, m :: ns, n, h => by
    rw [List.map_cons, go_cons]
    have hk : k ≠ n := by
      have := h 0 (by simp)
      simpa only [List.getElem_cons_zero] using this
    simp only [hk, ite_false]
    exact go_none ks ns n (fun i hi => by
      have := h (i + 1) (by simpa using hi)
      simpa only [List.getElem_cons_succ] using this)

omit [XHost] in
theorem tagL_subst (ks ns : List Name) (u : Level) : tagL (Level.subst ks (ns.map .param) u) = tagL u := by
  cases u with
  | param n =>
    obtain ⟨m, hm⟩ := go_param ks ns n
    rw [subst_param, hm]; rfl
  | _ => rfl

omit [XHost] in
/-- The elements of a `mapM`. -/
theorem mapM_get {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {M : List β}, l.mapM f = some M →
      M.length = l.length ∧ ∀ i (hi : i < l.length) (hi' : i < M.length), f l[i] = some M[i]
  | [], M, h => by
    rw [mapM_nil_some] at h; subst h; exact ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | a :: l, M, h => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some.1 h
    obtain ⟨hl, hg⟩ := mapM_get hbs
    refine ⟨by simp [hl], fun i hi hi' => ?_⟩
    cases i with
    | zero => simpa using hb
    | succ i => simpa using hg i (by simpa using hi) (by simpa using hi')

omit [XHost] in
theorem sl_cut (hwf : st.WF) (ks : List Name) (vs : List Level) {r p : Handle} {ur up : Level}
    (hr : st.decodeL r = some ur) (hp : st.decodeL p = some up) (hlp : st.hasLP p = false) :
    ur = Level.subst ks vs up ↔ r = p := by
  have hup : up.hasParam = false := by rw [← hasLP_specL hwf hp]; exact hlp
  rw [Level.subst_eq_self hup]
  constructor
  · rintro rfl; exact decodeL_inj hwf hr hp
  · rintro rfl; rw [hr] at hp; exact Option.some.inj hp

omit [XHost] in
theorem sl_ne_of_tag (ks ns : List Name) {r p : Handle} {ur up : Level}
    (hr : st.decodeL r = some ur) (hp : st.decodeL p = some up) {vr vp : NodeL}
    (hvr : st.viewL? r = some vr) (hvp : st.viewL? p = some vp) (ht : tagOf (.l vr) ≠ tagOf (.l vp)) :
    ur ≠ Level.subst ks (ns.map .param) up := by
  intro h
  apply ht
  rw [← tagL_of_view hr hvr, ← tagL_of_view hp hvp, h, tagL_subst]

omit [XHost] in
theorem sl_succ (ks : List Name) (vs : List Level) {r p : Handle} {ur up : Level}
    (hr : st.decodeL r = some ur) (hp : st.decodeL p = some up) {a b : Handle}
    (hvr : st.viewL? r = some (.succ a)) (hvp : st.viewL? p = some (.succ b)) :
    ∃ ua ub, st.decodeL a = some ua ∧ st.decodeL b = some ub ∧ b < p ∧
      (ur = Level.subst ks vs up ↔ ua = Level.subst ks vs ub) := by
  obtain ⟨ua, rfl, -, hua⟩ := decodeL_succ_view hvr hr
  obtain ⟨ub, rfl, hb, hub⟩ := decodeL_succ_view hvp hp
  exact ⟨ua, ub, hua, hub, hb, by simp only [subst_succ, Level.succ.injEq]⟩

omit [XHost] in
theorem sl_two (ks : List Name) (vs : List Level) {r p : Handle} {ur up : Level}
    (hr : st.decodeL r = some ur) (hp : st.decodeL p = some up) {vr vp : NodeL} {a1 a2 b1 b2 : Handle}
    (hvr : st.viewL? r = some vr) (hvp : st.viewL? p = some vp)
    (hk : (vr = .max a1 a2 ∧ vp = .max b1 b2) ∨ (vr = .imax a1 a2 ∧ vp = .imax b1 b2)) :
    ∃ u1 u2 w1 w2, st.decodeL a1 = some u1 ∧ st.decodeL a2 = some u2 ∧ st.decodeL b1 = some w1 ∧
      st.decodeL b2 = some w2 ∧ b1 < p ∧ b2 < p ∧
      (ur = Level.subst ks vs up ↔ u1 = Level.subst ks vs w1 ∧ u2 = Level.subst ks vs w2) := by
  have hkr : vr = .max a1 a2 ∨ vr = .imax a1 a2 := by
    rcases hk with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hkp : vp = .max b1 b2 ∨ vp = .imax b1 b2 := by
    rcases hk with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inl h1
    · exact Or.inr h1
  obtain ⟨u1, u2, -, -, hu1, hu2, hur⟩ := decodeL_two_view hkr hvr hr
  obtain ⟨w1, w2, hb1, hb2, hw1, hw2, hup⟩ := decodeL_two_view hkp hvp hp
  refine ⟨u1, u2, w1, w2, hu1, hu2, hw1, hw2, hb1, hb2, ?_⟩
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hur with ⟨-, rfl⟩ | ⟨h1, -⟩
    · rcases hup with ⟨-, rfl⟩ | ⟨h1, -⟩
      · simp only [subst_max, Level.max.injEq]
      · cases h1
    · cases h1
  · rcases hur with ⟨h1, -⟩ | ⟨-, rfl⟩
    · cases h1
    · rcases hup with ⟨h1, -⟩ | ⟨-, rfl⟩
      · cases h1
      · simp only [subst_imax, Level.imax.injEq]

omit [XHost] in
/-- A name list and its handles: equal names iff equal handles. -/
theorem names_eq_iff (hwf : st.WF) {lp : List Handle} {np : List Name} (hnp : lp.mapM st.decodeN = some np)
    {b : Handle} {nb : Name} (hb : st.decodeN b = some nb) (i : Nat) (hi : i < lp.length) (hi' : i < np.length) :
    np[i] = nb ↔ lp[i] = b := by
  have h1 := (mapM_get hnp).2 i hi hi'
  constructor
  · intro h; rw [h] at h1; exact decodeN_inj hwf h1 hb
  · intro h; rw [h, hb] at h1; exact (Option.some.inj h1).symm

omit [XHost] in
/-- **`pin_eql__param`, found**: the pin's name `b` is `lp[j]`, first: the answer is `a = lr[j]`. -/
theorem sl_param_found (hwf : st.WF) {r p : Handle} {ur up : Level}
    (hr : st.decodeL r = some ur) (hp : st.decodeL p = some up) {a b : Handle}
    (hvr : st.viewL? r = some (.param a)) (hvp : st.viewL? p = some (.param b))
    {lp lr : List Handle} {np nr : List Name} (hnp : lp.mapM st.decodeN = some np)
    (hnr : lr.mapM st.decodeN = some nr) (hlen : lr.length = lp.length) {j : Nat} (hj : j < lp.length)
    (hjb : lp[j] = b) (hlt : ∀ i (hi : i < lp.length), i < j → lp[i] ≠ b) :
    ur = Level.subst np (nr.map .param) up ↔ a = lr[j]'(hlen ▸ hj) := by
  obtain ⟨nA, rfl, -, hnA⟩ := decodeL_param_view hvr hr
  obtain ⟨nB, rfl, -, hnB⟩ := decodeL_param_view hvp hp
  obtain ⟨hl1, hg1⟩ := mapM_get hnp
  obtain ⟨hl2, hg2⟩ := mapM_get hnr
  have hjn : j < np.length := by omega
  have hjr : j < nr.length := by omega
  have hgo := go_first np nr nB j hjn hjr ((names_eq_iff hwf hnp hnB j hj hjn).2 hjb)
    (fun i hi hij h => hlt i (by omega) hij ((names_eq_iff hwf hnp hnB i (by omega) hi).1 h))
  simp only [subst_param, hgo, Level.param.injEq]
  have h2 := hg2 j (by omega) hjr
  constructor
  · intro h; rw [← h] at h2; exact decodeN_inj hwf hnA h2
  · intro h; rw [← h, hnA] at h2; exact Option.some.inj h2

omit [XHost] in
/-- **`pin_eql__param`, none**: the pin's name `b` is not in `lp`: the answer is `a = b`. -/
theorem sl_param_none (hwf : st.WF) {r p : Handle} {ur up : Level}
    (hr : st.decodeL r = some ur) (hp : st.decodeL p = some up) {a b : Handle}
    (hvr : st.viewL? r = some (.param a)) (hvp : st.viewL? p = some (.param b))
    {lp : List Handle} {np : List Name} (nr : List Name) (hnp : lp.mapM st.decodeN = some np)
    (hnone : ∀ i (hi : i < lp.length), lp[i] ≠ b) :
    ur = Level.subst np (nr.map .param) up ↔ a = b := by
  obtain ⟨nA, rfl, -, hnA⟩ := decodeL_param_view hvr hr
  obtain ⟨nB, rfl, -, hnB⟩ := decodeL_param_view hvp hp
  obtain ⟨hl1, -⟩ := mapM_get hnp
  have hgo := go_none np nr nB
    (fun i hi h => hnone i (by omega) ((names_eq_iff hwf hnp hnB i (by omega) hi).1 h))
  simp only [subst_param, hgo, Level.param.injEq]
  constructor
  · intro h; rw [h] at hnA; exact decodeN_inj hwf hnA hnB
  · rintro rfl; rw [hnA] at hnB; exact Option.some.inj hnB

/-! ## Level lists -/

omit [XHost] in
theorem sls_cut (hwf : st.WF) (ks : List Name) (vs : List Level) {r p : Handle} {ur up : List Level}
    (hr : st.decodeLs r = some ur) (hp : st.decodeLs p = some up) (hlp : st.hasLP p = false) :
    ur = up.map (Level.subst ks vs) ↔ r = p := by
  have hup : up.any Level.hasParam = false := by rw [← hasLP_specLs hwf hp]; exact hlp
  have hmap : up.map (Level.subst ks vs) = up := by
    rw [List.map_congr_left (g := id) (fun u hu => by
      apply Level.subst_eq_self
      have := List.any_eq_false.1 hup u hu
      simpa using this), List.map_id]
  rw [hmap]
  constructor
  · rintro rfl; exact decodeLs_inj hwf hr hp
  · rintro rfl; rw [hr] at hp; exact Option.some.inj hp

omit [XHost] in
/-- The elements of two level-list nodes: each decodes to its place in the list's decode, each element of the
pin's list is a smaller handle; `ur = up.map sub` iff of one length and equal element by element. -/
theorem sls_elems (ks : List Name) (vs : List Level) {r p : Handle} {ur up : List Level}
    (hr : st.decodeLs r = some ur) (hp : st.decodeLs p = some up) {rs ps : List Handle}
    (hvr : st.viewLs? r = some rs) (hvp : st.viewLs? p = some ps) :
    rs.length = ur.length ∧ ps.length = up.length ∧
      (∀ i (hi : i < rs.length) (hi' : i < ur.length), st.decodeL rs[i] = some ur[i]) ∧
      (∀ i (hi : i < ps.length) (hi' : i < up.length), st.decodeL ps[i] = some up[i] ∧ ps[i] < p) ∧
      (ur = up.map (Level.subst ks vs) ↔
        ur.length = up.length ∧
          ∀ i (hi : i < ur.length) (hi' : i < up.length), ur[i] = Level.subst ks vs up[i]) := by
  obtain ⟨rs', hvr', -, hlr⟩ := decodeLs_inv hr
  rw [hvr] at hvr'
  obtain rfl := Option.some.inj hvr'
  obtain ⟨ps', hvp', hltp, hlp⟩ := decodeLs_inv hp
  rw [hvp] at hvp'
  obtain rfl := Option.some.inj hvp'
  refine ⟨decodeLList_length hlr, decodeLList_length hlp, fun i hi hi' => decodeLList_getElem hlr i hi hi',
    fun i hi hi' => ⟨decodeLList_getElem hlp i hi hi', hltp _ (List.getElem_mem hi)⟩, ?_⟩
  rw [List.ext_getElem_iff]
  simp only [List.length_map, List.getElem_map]

/-! ## Expressions -/

omit [XHost] in
theorem tagE_inst (ks : List Name) (us : List Level) (e : Expr) :
    tagE (e.instantiateLevelParams ks us) = tagE e := by
  cases e with
  | lit l => cases l <;> rfl
  | _ => rfl

omit [XHost] in
theorem se_cut (hwf : st.WF) (ks : List Name) (us : List Level) {r p : Handle} {er ep : Expr}
    (hr : st.decodeE r = some er) (hp : st.decodeE p = some ep) (hlp : st.hasLP p = false) :
    er = ep.instantiateLevelParams ks us ↔ r = p := by
  have hep : ep.hasLevelParam = false := by rw [← hasLP_spec hwf hp]; exact hlp
  rw [Expr.instantiateLevelParams_eq_self hep]
  constructor
  · rintro rfl; exact decodeE_inj hwf hr hp
  · rintro rfl; rw [hr] at hp; exact Option.some.inj hp

omit [XHost] in
theorem se_ne_of_tag (ks : List Name) (us : List Level) {r p : Handle} {er ep : Expr}
    (hr : st.decodeE r = some er) (hp : st.decodeE p = some ep) {vr vp : NodeE}
    (hvr : st.viewE? r = some vr) (hvp : st.viewE? p = some vp) (ht : tagOf (.e vr) ≠ tagOf (.e vp)) :
    er ≠ ep.instantiateLevelParams ks us := by
  intro h
  apply ht
  rw [← tagE_of_view hr hvr, ← tagE_of_view hp hvp, h, tagE_inst]

omit [XHost] in
theorem se_two (ks : List Name) (us : List Level) {r p : Handle} {er ep : Expr}
    (hr : st.decodeE r = some er) (hp : st.decodeE p = some ep) {vr vp : NodeE} {a1 a2 b1 b2 : Handle}
    (hvr : st.viewE? r = some vr) (hvp : st.viewE? p = some vp)
    (hk : (vr = .app a1 a2 ∧ vp = .app b1 b2) ∨ (vr = .lam a1 a2 ∧ vp = .lam b1 b2) ∨
      (vr = .forallE a1 a2 ∧ vp = .forallE b1 b2)) :
    ∃ e1 e2 f1 f2, st.decodeE a1 = some e1 ∧ st.decodeE a2 = some e2 ∧ st.decodeE b1 = some f1 ∧
      st.decodeE b2 = some f2 ∧ b1 < p ∧ b2 < p ∧
      (er = ep.instantiateLevelParams ks us ↔
        e1 = f1.instantiateLevelParams ks us ∧ e2 = f2.instantiateLevelParams ks us) := by
  have hkr : vr = .app a1 a2 ∨ vr = .lam a1 a2 ∨ vr = .forallE a1 a2 := by
    rcases hk with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  have hkp : vp = .app b1 b2 ∨ vp = .lam b1 b2 ∨ vp = .forallE b1 b2 := by
    rcases hk with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  obtain ⟨e1, e2, -, -, he1, he2, her⟩ := decodeE_two_view hkr hvr hr
  obtain ⟨f1, f2, hb1, hb2, hf1, hf2, hep⟩ := decodeE_two_view hkp hvp hp
  refine ⟨e1, e2, f1, f2, he1, he2, hf1, hf2, hb1, hb2, ?_⟩
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rcases her with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (try cases h1) <;>
    rcases hep with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> (try cases h3) <;>
    (subst h2 h4; simp only [inst_app, inst_lam, inst_forallE, Expr.app.injEq, Expr.lam.injEq,
      Expr.forallE.injEq])

omit [XHost] in
theorem se_const (hwf : st.WF) (ks : List Name) (us : List Level) {r p : Handle} {er ep : Expr}
    (hr : st.decodeE r = some er) (hp : st.decodeE p = some ep) {n ls n' ls' : Handle}
    (hvr : st.viewE? r = some (.const n ls)) (hvp : st.viewE? p = some (.const n' ls')) :
    ∃ vs vs', st.decodeLs ls = some vs ∧ st.decodeLs ls' = some vs' ∧ ls' < p ∧
      (er = ep.instantiateLevelParams ks us ↔ n = n' ∧ vs = vs'.map (Level.subst ks us)) := by
  obtain ⟨nA, vs, rfl, -, -, hnA, hls⟩ := decodeE_const_view hvr hr
  obtain ⟨nB, vs', rfl, -, hls', hnB, hvs'⟩ := decodeE_const_view hvp hp
  refine ⟨vs, vs', hls, hvs', hls', ?_⟩
  have hnn : nA = nB ↔ n = n' := by
    constructor
    · intro h
      exact decodeN_inj hwf hnA (by rw [h]; exact hnB)
    · rintro rfl
      rw [hnA] at hnB
      exact Option.some.inj hnB
  simp only [inst_const, Expr.const.injEq, hnn]

omit [XHost] in
theorem se_sort (ks : List Name) (us : List Level) {r p : Handle} {er ep : Expr}
    (hr : st.decodeE r = some er) (hp : st.decodeE p = some ep) {u u' : Handle}
    (hvr : st.viewE? r = some (.sort u)) (hvp : st.viewE? p = some (.sort u')) :
    ∃ l l', st.decodeL u = some l ∧ st.decodeL u' = some l' ∧ u' < p ∧
      (er = ep.instantiateLevelParams ks us ↔ l = Level.subst ks us l') := by
  obtain ⟨l, rfl, -, hl⟩ := decodeE_sort_view hvr hr
  obtain ⟨l', rfl, hu', hl'⟩ := decodeE_sort_view hvp hp
  exact ⟨l, l', hl, hl', hu', by simp only [inst_sort, Expr.sort.injEq]⟩

omit [XHost] in
/-- Two variables: the terms equal give one stored number (a number of the open context belongs to one node); with one number below `2 ^ 29` the terms are
equal exactly when the types are. -/
theorem se_fvar (hwf : st.WF) (ks : List Name) (us : List Level) {r p : Handle} {er ep : Expr}
    (hr : st.decodeE r = some er) (hp : st.decodeE p = some ep) {i ty i' ty' : Nat}
    (hvr : st.viewE? r = some (.fvar i ty)) (hvp : st.viewE? p = some (.fvar i' ty')) :
    ∃ e e', st.decodeE ty = some e ∧ st.decodeE ty' = some e' ∧ ty' < p ∧
      (er = ep.instantiateLevelParams ks us → i = i' ∧ e = e'.instantiateLevelParams ks us) ∧
      (i < 2 ^ 29 → i = i' → e = e'.instantiateLevelParams ks us → er = ep.instantiateLevelParams ks us) := by
  obtain ⟨e, rfl, -, he⟩ := decodeE_fvar_view hvr hr
  obtain ⟨e', rfl, hty', he'⟩ := decodeE_fvar_view hvp hp
  refine ⟨e, e', he, he', hty', fun h => ?_, fun hi h1 h2 => ?_⟩
  · simp only [inst_fvar, Expr.fvar.injEq] at h
    refine ⟨?_, h.2⟩
    rcases ConLecheX86.Model.Store.numIn_inj (ConLecheX86.Link.viewE_pos hwf hvr) (ConLecheX86.Link.viewE_pos hwf hvp) h.1 with ⟨-, e1⟩ | ⟨-, -, e1⟩
    · exact e1
    · rw [e1, hvp] at hvr
      injection hvr with hvr
      injection hvr with h3 h4
      exact h3.symm
  · subst h1
    simp only [inst_fvar, Expr.fvar.injEq]
    exact ⟨ConLecheX86.Model.Store.numIn_plain hi, h2⟩

end model

/-! ## The ends of the regions: a return, a give-up, a tail jump over a contract -/

section helper
variable {α : Type} {dec : Store → Handle → Option α} {f : Store → Handle → α → Bool}
  {sub : List Name → List Name → α → α}

end helper

end ConLecheX86.F2.Prove.F9.PinEq
