import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aText
import ConLecheX86.F2.Prove.F5.Spine2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5.Spine (app_kids appFnS_app appFnS_other tag_app_iff live_facts idx0 idx1 tag_byte)

namespace ConLecheX86.F2.Prove.F7.StructUnitCert
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StructUnitCert

/-- The model's fuel of the unit-like loop is `fuelTop` (2^62). -/
theorem unitLikeFuel_eq : ConLeche.unitLikeFuel = fuelTop := by
  unfold ConLeche.unitLikeFuel; rfl

/-! ## The model's runs -/

section Model

/-- `E_PI`: a ∀ node. -/
def isPi : NodeE → Bool
  | .forallE .. => true
  | _ => false

/-- `Expr.ioNeutral` at the spine head's node. -/
def neutral : NodeE → Bool
  | .lam .. | .letE .. | .bvar _ => false
  | _ => true

theorem viewE_run {σ : RState} {w : Handle} {v : NodeE} (hv : σ.store.viewE? w = some v) :
    viewE w σ = .ok (v, σ) := by
  unfold viewE
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind, hv,
    StateT.pure]

theorem isForallE_run {σ : RState} {w : Handle} {v : NodeE} (hv : σ.store.viewE? w = some v) :
    M3c.isForallEH w σ = .ok (isPi v, σ) := by
  unfold M3c.isForallEH
  rw [RM.bind_ok (viewE_run hv)]
  cases v <;> rfl

theorem appFn_run {σ : RState} {a f : Handle} (hf : Red.appFnS σ.store a = some f) :
    Red.appFn a σ = .ok (f, σ) := by
  unfold Red.appFn Red.readS
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind, hf,
    StateT.pure]

theorem ioNeutral_run {σ : RState} {a f : Handle} {v : NodeE} (hf : Red.appFnS σ.store a = some f)
    (hv : σ.store.viewE? f = some v) : M3c.ioNeutralH a σ = .ok (neutral v, σ) := by
  unfold M3c.ioNeutralH M3c.headViewH
  rw [RM.bind_ok (show (do viewE (← Red.appFn a) : RM NodeE) σ = .ok (v, σ) from by
    rw [RM.bind_ok (appFn_run hf)]; exact viewE_run hv)]
  cases v <;> rfl

/-- A live handle's spine head is a live node (`Store.WF`: an app node's function child is below it). -/
theorem appFnS_live {st : Store} (hwf : st.WF) :
    ∀ h, LiveE st h → ∃ f v, Red.appFnS st h = some f ∧ st.viewE? f = some v := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
    cases v with
    | app f a =>
      obtain ⟨hf, -, hlf, -⟩ := app_kids hwf hv
      obtain ⟨g, w, hg, hw⟩ := ih f hf hlf
      exact ⟨g, w, by rw [appFnS_app hv hf]; exact hg, hw⟩
    | _ => exact ⟨h, _, appFnS_other hv (by intro f a h; cases h), hv⟩

theorem ioNeutral_live {σ : RState} (hwf : σ.store.WF) {a : Handle} (hl : LiveE σ.store a) :
    ∃ na, M3c.ioNeutralH a σ = .ok (na, σ) := by
  obtain ⟨f, v, hf, hv⟩ := appFnS_live hwf a hl
  exact ⟨_, ioNeutral_run hf hv⟩

variable (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle)

/-- The model after `wtb`: the `b` test, then `defeq`. -/
def tlB (wta wtb : Handle) : RM Bool := do
  if (← M3c.isForallEH wtb) && !(← M3c.ioNeutralH b) then pure false else
  k.defeq d wta wtb

/-- The model after the `a` test: the unit-like loop, then the `b` side. -/
noncomputable def tlU (wta : Handle) : RM Bool := do
  if ← unitLikeLoopHF2 fe e k ConLeche.unitLikeFuel d wta then do
    let tb ← k.inferIO d b
    let wtb ← k.whnf d tb
    tlB k d b wta wtb
  else pure false

/-- The model after `wta`: the `a` test, then the rest. -/
noncomputable def tlA (wta : Handle) : RM Bool := do
  if (← M3c.isForallEH wta) && !(← M3c.ioNeutralH a) then pure false else
  tlU e k fe d b wta

theorem suc_eq : M3c.structUnitCertHF2 e k fe d a b =
    (do let ta ← k.inferIO d a; let wta ← k.whnf d ta; tlA e k fe d a b wta) := rfl

variable {e k fe d a b}

theorem tl_test_false {p : RM Bool} {q : RM Bool} {r : RM Bool} {σ : RState} {pa na : Bool}
    (hp : p σ = .ok (pa, σ)) (hq : q σ = .ok (na, σ)) (hc : (pa && !na) = true) :
    (do if (← p) && !(← q) then pure false else r : RM Bool) σ = .ok (false, σ) := by
  rw [RM.bind_ok hp, RM.bind_ok hq, ite_eq_left hc]; rfl

theorem tl_test_skip {p : RM Bool} {q : RM Bool} {r : RM Bool} {σ : RState} {pa na : Bool}
    (hp : p σ = .ok (pa, σ)) (hq : q σ = .ok (na, σ)) (hc : (pa && !na) = false) :
    (do if (← p) && !(← q) then pure false else r : RM Bool) σ = r σ := by
  rw [RM.bind_ok hp, RM.bind_ok hq, ite_eq_right (by rw [hc]; decide)]

theorem tlU_false {wta : Handle} {σ σ' : RState}
    (h : unitLikeLoopHF2 fe e k ConLeche.unitLikeFuel d wta σ = .ok (false, σ')) :
    tlU e k fe d b wta σ = .ok (false, σ') := by
  unfold tlU; rw [RM.bind_ok h]; rfl

theorem tlU_true {wta tb wtb : Handle} {σ σ1 σ2 σ3 : RState}
    (h : unitLikeLoopHF2 fe e k ConLeche.unitLikeFuel d wta σ = .ok (true, σ1))
    (h4 : k.inferIO d b σ1 = .ok (tb, σ2)) (h5 : k.whnf d tb σ2 = .ok (wtb, σ3)) :
    tlU e k fe d b wta σ = tlB k d b wta wtb σ3 := by
  unfold tlU; rw [RM.bind_ok h]
  show (do let tb ← k.inferIO d b; let wtb ← k.whnf d tb; tlB k d b wta wtb) σ1 = _
  rw [RM.bind_ok h4, RM.bind_ok h5]

theorem suc_run {σ σ1 σ2 : RState} {ta wta : Handle} (h1 : k.inferIO d a σ = .ok (ta, σ1))
    (h2 : k.whnf d ta σ1 = .ok (wta, σ2)) : M3c.structUnitCertHF2 e k fe d a b σ = tlA e k fe d a b wta σ2 := by
  rw [suc_eq, RM.bind_ok h1, RM.bind_ok h2]

/-- The ∀ test with the spine head's node `v` not neutral: `false`. -/
theorem head_false {σ : RState} {w x cur : Handle} {v : NodeE} {r : RM Bool}
    (hfa : M3c.isForallEH w σ = .ok (true, σ)) (hfn : Red.appFnS σ.store x = Red.appFnS σ.store cur)
    (hv : σ.store.viewE? cur = some v) (hna : ∀ f a, v ≠ .app f a) (hn : neutral v = false) :
    (do if (← M3c.isForallEH w) && !(← M3c.ioNeutralH x) then pure false else r : RM Bool) σ = .ok (false, σ) :=
  tl_test_false hfa (ioNeutral_run (by rw [hfn]; exact appFnS_other hv hna) hv) (by rw [hn]; rfl)

/-- The ∀ test with the spine head's node `v` neutral: the rest. -/
theorem head_skip {σ : RState} {w x cur : Handle} {v : NodeE} {r : RM Bool}
    (hfa : M3c.isForallEH w σ = .ok (true, σ)) (hfn : Red.appFnS σ.store x = Red.appFnS σ.store cur)
    (hv : σ.store.viewE? cur = some v) (hna : ∀ f a, v ≠ .app f a) (hn : neutral v = true) :
    (do if (← M3c.isForallEH w) && !(← M3c.ioNeutralH x) then pure false else r : RM Bool) σ = r σ :=
  tl_test_skip hfa (ioNeutral_run (by rw [hfn]; exact appFnS_other hv hna) hv) (by rw [hn]; rfl)

/-- The ∀ test when `w` is not a ∀: the rest (the model's `ioNeutralH x` is a read that returns). -/
theorem notpi_skip {σ : RState} (hwf : σ.store.WF) {w x : Handle} {v : NodeE} {r : RM Bool}
    (hv : σ.store.viewE? w = some v) (hnp : isPi v = false) (hlx : LiveE σ.store x) :
    (do if (← M3c.isForallEH w) && !(← M3c.ioNeutralH x) then pure false else r : RM Bool) σ = r σ := by
  obtain ⟨na, hna⟩ := ioNeutral_live hwf hlx
  exact tl_test_skip (isForallE_run hv) hna (by rw [hnp]; rfl)

theorem neutral_of_tag {v : NodeE} (h6 : tagOf (.e v) ≠ 6) (h8 : tagOf (.e v) ≠ 8) (h1 : tagOf (.e v) ≠ 1) :
    neutral v = true := by
  cases v <;> simp [tagOf, neutral] at h6 h8 h1 ⊢

theorem nonneutral_of_tag {v : NodeE} (h : tagOf (.e v) = 6 ∨ tagOf (.e v) = 8 ∨ tagOf (.e v) = 1) :
    neutral v = false ∧ ∀ f a, v ≠ .app f a := by
  cases v <;> simp [tagOf, neutral] at h ⊢

theorem notapp_of_tag {v : NodeE} (h : tagOf (.e v) ≠ 5) : ∀ f a, v ≠ .app f a := by
  rintro f a rfl; exact h rfl

end Model

/-! ## Tag bytes and word reads in the stepper's forms -/

theorem tag32_val (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32))).toNat = fld (hdrAt us j) 0 8 := by
  rw [BitVec.toNat_setWidth, tag_byte]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

theorem tag32_eq {us : List (BitVec 32)} {j c : Nat}
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = BitVec.ofNat 32 c) :
    fld (hdrAt us j) 0 8 = c % 2 ^ 32 := by
  have := congrArg BitVec.toNat h
  rw [tag32_val, BitVec.toNat_ofNat] at this
  exact this

theorem tag32_ne {us : List (BitVec 32)} {j c : Nat}
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) == BitVec.ofNat 32 c) = false)
    (hc : c < 2 ^ 32) : fld (hdrAt us j) 0 8 ≠ c := by
  intro he
  have e : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq
    rw [tag32_val, he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  rw [e] at h
  simp at h

/-- A node of tag 7 is a ∀ node. -/
theorem pi_of_tag {v : NodeE} (h : tagOf (.e v) = 7) : isPi v = true := by
  cases v <;> simp [tagOf, isPi] at h ⊢

theorem notpi_of_tag {v : NodeE} (h : tagOf (.e v) ≠ 7) : isPi v = false := by
  cases v <;> simp [tagOf, isPi] at h ⊢

/-! ## The cut table -/

section Machine

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- `unit_like_loop` at model fuel `unitLikeFuel` over any view (at `KView.withEnv W` it is
`unitLikeLoopC W K n unitLikeFuel`). -/
abbrev ulC (n : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := HD.regs, res := resB }
    (fun x fe e => unitLikeLoopHF2 fe e (K fe n e) ConLeche.unitLikeFuel x.d x.i) (min n ConLeche.unitLikeFuel)

/-- The contract, over any view. -/
abbrev sucC (n : Nat) : Contract (KArgs V HHD) := armC V K M3c.structUnitCertHF2 n

/-- The model's run at the ghost `y`. -/
noncomputable abbrev sucM (n : Nat) (y : KArgs V HHD) : Except Stop (Bool × RState) :=
  M3c.structUnitCertHF2 y.e (K y.fe n y.e) y.fe y.a.d y.a.a y.a.b y.σ

inductive Cut (V : KView) where
  | entry
  /-- the `a` loop head: the state, the image, `S_FUEL`, `wta`, the current node -/
  | hda (σc : RState) (xc : KImg V) (φc wta cur : Nat)
  | ul (σc : RState) (xc : KImg V) (φc wta : Nat)
  /-- the `b` loop head -/
  | hdb (σc : RState) (xc : KImg V) (φc wta wtb cur : Nat)
  | eq (σc : RState) (xc : KImg V) (φc wta wtb : Nat)

/-- What holds at every cut but the entry besides the memory: the frame of three pushed words below the entry's
`rsp`, `rbp` = `b`, `r12` = `d`, the image `xc` standing for the state `σc`. -/
def Base (n : Nat) (y : KArgs V HHD) (t : MachineData) (σc : RState) (xc : KImg V) (φc : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧
  s.regs.rbp.toBitVec.toNat = y.a.b ∧ s.regs.r12.toBitVec.toNat = y.a.d ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ y.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧
  StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧
  KAcc V y.S y.B y.x ∧
  KRep V y.fe xc σc ∧ KGeom V y.x xc ∧ y.σ.store.Ext σc.store ∧ φc ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img ∧
  LiveE σc.store y.a.a ∧ LiveE σc.store y.a.b

/-- The memory at every cut but the entry (`s.rsp` = the entry's `rsp` - 24). -/
def CutMem (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (xc : KImg V) (φc : Nat)
    (s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
    ((KCells V y.S y.B xc ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 φc) ∗
      ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)

def cuts (n : Nat) (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "struct_unit_cert"
    | .hda .. => "struct_unit_cert__hda"
    | .ul .. => "struct_unit_cert__ul"
    | .hdb .. => "struct_unit_cert__hdb"
    | .eq .. => "struct_unit_cert__eq"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (sucC V K n).args y s ∧ (sucC V K n).acc y s
    | .hda σc xc φc wta cur => fun s => Base V n y t σc xc φc s ∧ s.regs.rbx.toBitVec.toNat = y.a.a ∧
        s.regs.rax.toBitVec.toNat = wta ∧ s.regs.rdx.toBitVec.toNat = cur ∧
        sucM V K n y = tlA y.e (K y.fe n y.e) y.fe y.a.d y.a.a y.a.b wta σc ∧
        M3c.isForallEH wta σc = .ok (true, σc) ∧ LiveE σc.store wta ∧
        Red.appFnS σc.store y.a.a = Red.appFnS σc.store cur ∧ LiveE σc.store cur
    | .ul σc xc φc wta => fun s => Base V n y t σc xc φc s ∧ s.regs.rax.toBitVec.toNat = wta ∧
        sucM V K n y = tlU y.e (K y.fe n y.e) y.fe y.a.d y.a.b wta σc ∧ LiveE σc.store wta
    | .hdb σc xc φc wta wtb cur => fun s => Base V n y t σc xc φc s ∧ s.regs.rbx.toBitVec.toNat = wta ∧
        s.regs.rax.toBitVec.toNat = wtb ∧ s.regs.rdx.toBitVec.toNat = cur ∧
        sucM V K n y = tlB (K y.fe n y.e) y.a.d y.a.b wta wtb σc ∧
        M3c.isForallEH wtb σc = .ok (true, σc) ∧ LiveE σc.store wta ∧ LiveE σc.store wtb ∧
        Red.appFnS σc.store y.a.b = Red.appFnS σc.store cur ∧ LiveE σc.store cur
    | .eq σc xc φc wta wtb => fun s => Base V n y t σc xc φc s ∧ s.regs.rbx.toBitVec.toNat = wta ∧
        s.regs.rax.toBitVec.toNat = wtb ∧ sucM V K n y = (K y.fe n y.e).defeq y.a.d wta wtb σc ∧
        LiveE σc.store wta ∧ LiveE σc.store wtb
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V y.S y.B y.x ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
          ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
          R))
    | .hda _ xc φc _ _ => fun s => SepProp.Satisfies (CutMem V y R ra t xc φc s)
    | .ul _ xc φc _ => fun s => SepProp.Satisfies (CutMem V y R ra t xc φc s)
    | .hdb _ xc φc _ _ _ => fun s => SepProp.Satisfies (CutMem V y R ra t xc φc s)
    | .eq _ xc φc _ _ => fun s => SepProp.Satisfies (CutMem V y R ra t xc φc s)
  meas
    | .entry => fun _ => 2 ^ 40
    | .hda _ _ _ _ cur => fun _ => 3 * 2 ^ 32 + cur
    | .ul .. => fun _ => 2 * 2 ^ 32 + 1
    | .hdb _ _ _ _ _ cur => fun _ => 2 ^ 32 + cur
    | .eq .. => fun _ => 0

/-- `Base` at the first cut after the entry (`s` the entry state, `st` the state at the cut). -/
theorem base_entry {n : Nat} {y : KArgs V HHD} {t s st : MachineData} {σc : RState} {xc : KImg V} {φc : Nat}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hge : y.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea y.lo s.regs.rsp.toBitVec)
    (hlim : y.lo.toNat + cStackSlack ≤ y.lim.toNat) (hφn : y.φ ≤ n) (hφt : y.φ ≤ fuelTop)
    (hacc : KAcc V y.S y.B y.x)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64) (hdf : st.df = false) (hk : Kept s st)
    (h13 : st.regs.r13 = s.regs.r13) (h14' : st.regs.r14 = s.regs.r14) (h15' : st.regs.r15 = s.regs.r15)
    (hbp : st.regs.rbp.toBitVec.toNat = y.a.b) (h12 : st.regs.r12.toBitVec.toNat = y.a.d)
    (hrep : KRep V y.fe xc σc) (hgeo : KGeom V y.x xc) (hext : y.σ.store.Ext σc.store) (hφ : φc ≤ y.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img)
    (hla : LiveE σc.store y.a.a) (hlb : LiveE σc.store y.a.b) : Base V n y t σc xc φc st := by
  obtain ⟨-, -, -, hs13, hs14, hs15⟩ := hsaved
  refine ⟨by rw [hrsp, hsp], hdf, ⟨hk.1.trans hkept.1, hk.2.1.trans hkept.2.1, hk.2.2.1.trans hkept.2.2.1,
    hk.2.2.2.trans hkept.2.2.2⟩, h13.trans hs13, h14'.trans hs14, h15'.trans hs15, by rw [← hs14]; exact h14,
    by rw [← hs15]; exact h15, hbp, h12, by rw [← hsp]; exact hal, by rw [← hsp]; exact hge, by rw [← hsp]; exact harea,
    hlim, hφn, hφt, hacc, hrep, hgeo, hext, hφ, hext_pk, hla, hlb⟩

theorem Base.step {n : Nat} {y : KArgs V HHD} {t s st : MachineData} {σc σ' : RState} {xc x' : KImg V}
    {φc φ' : Nat} (hB : Base V n y t σc xc φc s)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec) (hdf : st.df = false) (hk : Kept s st)
    (h13 : st.regs.r13 = s.regs.r13) (h14 : st.regs.r14 = s.regs.r14) (h15 : st.regs.r15 = s.regs.r15)
    (hbp : st.regs.rbp = s.regs.rbp) (h12 : st.regs.r12 = s.regs.r12)
    (hrep : KRep V y.fe x' σ') (hgeo : KGeom V xc x') (hext : σc.store.Ext σ'.store) (hφ : φ' ≤ φc) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept σc.store σ'.store xc.img x'.img) :
    Base V n y t σ' x' φ' st := by
  obtain ⟨b1, -, bk, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, -, bg, bx, bφ, bx_pk,
    bla, blb⟩ := hB
  refine ⟨by rw [hrsp, b1], hdf, ⟨hk.1.trans bk.1, hk.2.1.trans bk.2.1, hk.2.2.1.trans bk.2.2.1,
    hk.2.2.2.trans bk.2.2.2⟩, h13.trans b13, h14.trans b14, h15.trans b15, b16, b17, by rw [hbp]; exact b18,
    by rw [h12]; exact b19, b20, b21, b22, b23, b24, b25, b26, hrep, bg.trans hgeo, bx.trans hext,
    Nat.le_trans hφ bφ, ConLecheX86.F2.Prove.F7.KPadsKept.trans bx hext bx_pk hext_pk, bla.ext hext, blb.ext hext⟩

omit [XHost] in
/-- The memory at the first cut after the entry: the three pushed words as the frame. -/
theorem mem_entry {y : KArgs V HHD} {R : SepProp} {ra : Int64} {t s st : MachineData} {xc : KImg V} {φc : Nat}
    {m : DataMem} (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64)
    (hm : m ⊨ KCells V y.S y.B xc ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 φc) ∗
        ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗
      memRegion y.lo ((s.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat) ∗
      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    m ⊨ CutMem V y R ra t xc φc st := by
  unfold CutMem
  have e24 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by bv_omega
  have e16 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
  have e8 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
  rw [hrsp, e24, e16, e8, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1]
  xsep hm

/-- **The return** of `struct_unit_cert` (the three pushed words given back to the stack area). -/
theorem suc_ret {n : Nat} {y : KArgs V HHD} {R : SepProp} {ra : Int64} {t st : MachineData} {b : BitVec 64}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hb : b = t.regs.rsp.toBitVec - 24#64) (h24 : y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : sucM V K n y = .ok (v, σ')) (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V y.fe x' σ') (hgeo : KGeom V y.x x') (hext : y.σ.store.Ext σ'.store) (hφ : φ' ≤ y.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img)
    (hm : st.dmem ⊨ ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (b ↦₆₄ t.regs.r12.toBitVec) ∗
      ((KCells V y.S y.B x' ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ') ∗
        ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗ memRegion y.lo (b.toNat - y.lo.toNat)) ∗ R)) :
    (sucC V K n).Outcome 0 y R ra t ⟨st, ra⟩ := by
  have ht : t.regs.rsp.toBitVec = b + 24#64 := by rw [hb]; bv_omega
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, ht]; bv_omega) hdf hsaved hkept
    ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [frame3 h24, ← hb]
  have e16 : t.regs.rsp.toBitVec - 16#64 = b + 8#64 := by rw [ht]; bv_omega
  have e8 : t.regs.rsp.toBitVec - 8#64 = b + 16#64 := by rw [ht]; bv_omega
  rw [e16, e8, ht]
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm'

/-! ## The entry -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt StructUnitCert.code k) (n : Nat) (hK : KnotMeets V K n)
    (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K n y R ra t).Region ((sucC V K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have ha32 : y.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : y.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  rw [← h14]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h24 : y.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    have h32 : y.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    rw [memRegion_split_below (n := 24) h24]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by omega)
    have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hneed' : y.lo.toNat + sigHHDB.need + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by
      show y.lo.toNat + 0 + 8 ≤ _; omega
    have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
      have := harea.below (n := 32) h32
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by bv_omega] at this
    have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by omega
    xrun hk
    xcallK hK.infer with (ConLecheX86.F2.Prove.F7.KArgs.next V y y.x y.σ y.φ (⟨y.a.a, true, y.a.d⟩ : HFD)) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14, hr24]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨zx32 hdi ha32, rfl, hdx, hla⟩
    case hrep => exact hrep
    case hn => exact hφn
    case htop => exact hφt
    case hlo => exact hlim
    case hneed => exact hneed'
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
    intro s1 ta σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hG1 : KGeom V y.x x1 := hgeo1
    have hX1 : y.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hΦ1 : φ1 ≤ y.φ := hφ1
    have hta32 : ta < 2 ^ 32 := hres1.2.lt32 hrep1.1.wf
    xrun hk
    xcallK hK.whnf with (ConLecheX86.F2.Prove.F7.KArgs.next V y x1 σ1 φ1 (⟨ta, y.a.d⟩ : HD)) (frame := F2)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨zx32 hres1.1 hta32, hdx, hres1.2⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 hφn
    case htop => exact Nat.le_trans hΦ1 hφt
    case hlo => exact hlim
    case hneed => exact hneed'
    case hacc => exact hacc.of_geom hG1
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
    intro s2 wta σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
    have hG2 : KGeom V y.x x2 := hG1.trans hgeo2
    have hX2 : y.σ.store.Ext σ2.store := hX1.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
    have hΦ2 : φ2 ≤ y.φ := Nat.le_trans hφ2 hΦ1
    obtain ⟨nv, hnv⟩ := Option.isSome_iff_exists.mp hres2.2
    have hw3 := viewE_span hrep2.1 hnv
    have hB : WrOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [h15]; exact (hacc.of_geom hG2).1.2.1
    have hrax2 : s2.regs.rax.toBitVec.toNat = wta := hres2.1
    have hw32 : wta < 2 ^ 32 := hres2.2.lt32 hrep2.1.wf
    rw [← h15]
    have hix : s2.regs.rax.toBitVec.toNat = wta := hrax2
    simp only [Handle] at hw3 hw32 hrax2
    have hM2 : sucM V K n y = tlA y.e (K y.fe n y.e) y.fe y.a.d y.a.a y.a.b wta σ2 := suc_run hm1 hm2
    obtain ⟨htag, -, -, -, -⟩ := live_facts hrep2.1 hnv
    xrun hk
    ·
      rename_i hne
      rw [hix] at hne
      have hnp : isPi nv = false := notpi_of_tag (by rw [← htag]; exact tag32_ne hne (by decide))
      obtain ⟨na, hna⟩ := ioNeutral_live hrep2.1.wf (hla.ext hX2)
      have hMu : sucM V K n y = tlU y.e (K y.fe n y.e) y.fe y.a.d y.a.b wta σ2 := by
        rw [hM2]; unfold tlA
        exact tl_test_skip (isForallE_run hnv) hna (by rw [hnp]; rfl)
      xcut (.ul σ2 x2 φ2 wta)
      case pre =>
        exact ⟨base_entry V hsp hsaved hkept hal h14 h15 (by omega) harea hlim hφn hφt hacc rfl
          (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl (zx32 hsi hb32) hdx hrep2 hG2 hX2 hΦ2 hX2_pk
          (hla.ext hX2) (hlb.ext hX2), hrax2, hMu, hres2.2⟩
      case mem =>
        rw [h15] at hm
        exact mem_entry V hsaved rfl hm
    ·
      rename_i heq
      rw [hix] at heq
      have hp : isPi nv = true := pi_of_tag (by rw [← htag]; have := tag32_eq heq; omega)
      have hfa : M3c.isForallEH wta σ2 = .ok (true, σ2) := by have := isForallE_run hnv; rwa [hp] at this
      xcut (.hda σ2 x2 φ2 wta y.a.a)
      case pre =>
        exact ⟨base_entry V hsp hsaved hkept hal h14 h15 (by omega) harea hlim hφn hφt hacc rfl
          (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl (zx32 hsi hb32) hdx hrep2 hG2 hX2 hΦ2 hX2_pk
          (hla.ext hX2) (hlb.ext hX2), zx32 hdi ha32, hrax2, zx32 hdi ha32, hM2, hfa, hres2.2, rfl, hla.ext hX2⟩
      case mem =>
        rw [h15] at hm
        exact mem_entry V hsaved rfl hm
      case meas => simp only [Handle] at ha32 ⊢; omega

/-! ## The `a` loop head -/

set_option maxHeartbeats 4000000 in
theorem r_hda {k : Nat} (hk : XInfixAt StructUnitCert.code k) (n : Nat)
    (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σc : RState) (xc : KImg V)
    (φc wta cur : Nat) :
    (cuts V K n y R ra t).Region ((sucC V K n).Outcome 0 y R ra t) (.hda σc xc φc wta cur) := by
  xenter hk
  obtain ⟨hB, hbx, hax, hdx, hM, hfa, hlw, hfn, hlc⟩ := hpre
  have hs15 : s.regs.r15.toBitVec = y.B := by rw [hB.2.2.2.2.2.1]; exact hB.2.2.2.2.2.2.2.1
  have hrep := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgeo := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hacc := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlc
  obtain ⟨htag, hfl, -, -, h32⟩ := live_facts hrep.1 hv
  have hB8 : WrOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [hs15]; exact (hacc.of_geom hgeo).1.2.1
  have hw3 := viewE_span hrep.1 hv
  simp only [Handle] at hw3
  have hix : s.regs.rdx.toBitVec.toNat = cur := hdx
  have hbt : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 := hB.1
  have hlot := hB.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hsr, hsw⟩ := hB.2.2.2.2.2.2.2.2.2.2.2.2.1.guard (slack := 24) (by unfold cStackSlack at hlot; omega)
  rw [← hbt] at hsr hsw
  have hB' := hB
  obtain ⟨-, hdfs, hks, h13, h14, h15, -, -, -, -, -, -, -, -, -, -, -, -, -, hext, hφc, hext_pk, -, -⟩ := hB'
  have hl24 : y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlot; omega
  simp only [CutMem, KCells, StoreCells2]
  rw [← hs15]
  xrun hk
  ·
    rename_i h5
    simp only [hix] at h5
    have ht5 : tagOf (.e v) = 5 := by rw [← htag]; have := tag32_eq h5; omega
    obtain ⟨f, a', rfl⟩ := (tag_app_iff v).mp ht5
    have hw1 : xc.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hfl.1
    obtain ⟨hf, ha', hlf, -⟩ := app_kids hrep.1.wf hv
    xcut (.hda σc xc φc wta f)
    case pre =>
      refine ⟨Base.step V hB rfl hdfs ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _)
        (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl), hbx, hax, ?_, hM, hfa, hlw, by rw [hfn, appFnS_app hv hf], hlf⟩
      show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f
      rw [hdx, hw1]
      exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
    case mem =>
      rw [hs15] at hm
      exact hm
    case meas => omega
  ·
    rename_i h5 h6 h8 h1
    simp only [hix] at h5 h6 h8 h1
    have hna := notapp_of_tag (v := v) (by rw [← htag]; exact tag32_ne h5 (by decide))
    have hn := neutral_of_tag (v := v) (by rw [← htag]; exact tag32_ne h6 (by decide))
      (by rw [← htag]; exact tag32_ne h8 (by decide)) (by rw [← htag]; exact tag32_ne h1 (by decide))
    xcut (.ul σc xc φc wta)
    case pre =>
      refine ⟨Base.step V hB rfl hdfs ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _)
        (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl), hax, ?_, hlw⟩
      rw [hM]; unfold tlA
      exact head_skip hfa hfn hv hna hn
    case mem =>
      rw [hs15] at hm
      exact hm
    case meas => omega
  all_goals
    have hnn : neutral v = false ∧ ∀ f a, v ≠ .app f a := by
      first
      | (rename_i h5 h6 _
         simp only [hix] at h6
         exact nonneutral_of_tag (Or.inl (by rw [← htag]; have := tag32_eq h6; omega)))
      | (rename_i h5 h6 h8 _
         simp only [hix] at h8
         exact nonneutral_of_tag (Or.inr (Or.inl (by rw [← htag]; have := tag32_eq h8; omega))))
      | (rename_i h5 h6 h8 h1 _
         simp only [hix] at h1
         exact nonneutral_of_tag (Or.inr (Or.inr (by rw [← htag]; have := tag32_eq h1; omega))))
    have hMf : sucM V K n y = .ok (false, σc) := by
      rw [hM]; unfold tlA
      exact head_false hfa hfn hv hnn.2 hnn.1
    xend
    rw [hs15] at hm
    refine suc_ret V K false σc xc φc hbt hl24 rfl (by first | rfl | exact hdfs) ⟨rfl, rfl, rfl, h13, h14, h15⟩
      ⟨hks.1, hks.2.1, hks.2.2.1, hks.2.2.2⟩ hMf rfl hrep hgeo hext hφc hext_pk hm

set_option maxHeartbeats 4000000 in
theorem r_hdb {k : Nat} (hk : XInfixAt StructUnitCert.code k) (n : Nat)
    (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σc : RState) (xc : KImg V)
    (φc wta wtb cur : Nat) :
    (cuts V K n y R ra t).Region ((sucC V K n).Outcome 0 y R ra t) (.hdb σc xc φc wta wtb cur) := by
  xenter hk
  obtain ⟨hB, hbx, hax, hdx, hM, hfa, hlw, hlwb, hfn, hlc⟩ := hpre
  have hs15 : s.regs.r15.toBitVec = y.B := by rw [hB.2.2.2.2.2.1]; exact hB.2.2.2.2.2.2.2.1
  have hrep := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgeo := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hacc := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlc
  obtain ⟨htag, hfl, -, -, h32⟩ := live_facts hrep.1 hv
  have hB8 : WrOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [hs15]; exact (hacc.of_geom hgeo).1.2.1
  have hw3 := viewE_span hrep.1 hv
  simp only [Handle] at hw3
  have hix : s.regs.rdx.toBitVec.toNat = cur := hdx
  have hbt : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 := hB.1
  have hlot := hB.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hsr, hsw⟩ := hB.2.2.2.2.2.2.2.2.2.2.2.2.1.guard (slack := 24) (by unfold cStackSlack at hlot; omega)
  rw [← hbt] at hsr hsw
  have hB' := hB
  obtain ⟨-, hdfs, hks, h13, h14, h15, -, -, -, -, -, -, -, -, -, -, -, -, -, hext, hφc, hext_pk, -, -⟩ := hB'
  have hl24 : y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlot; omega
  simp only [CutMem, KCells, StoreCells2]
  rw [← hs15]
  xrun hk
  ·
    rename_i h5
    simp only [hix] at h5
    have ht5 : tagOf (.e v) = 5 := by rw [← htag]; have := tag32_eq h5; omega
    obtain ⟨f, a', rfl⟩ := (tag_app_iff v).mp ht5
    have hw1 : xc.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hfl.1
    obtain ⟨hf, ha', hlf, -⟩ := app_kids hrep.1.wf hv
    xcut (.hdb σc xc φc wta wtb f)
    case pre =>
      refine ⟨Base.step V hB rfl hdfs ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _)
        (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl), hbx, hax, ?_, hM, hfa, hlw, hlwb, by rw [hfn, appFnS_app hv hf], hlf⟩
      show (BitVec.setWidth 64 (xc.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f
      rw [hdx, hw1]
      exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
    case mem =>
      rw [hs15] at hm
      exact hm
    case meas => omega
  ·
    rename_i h5 h6 h8 h1
    simp only [hix] at h5 h6 h8 h1
    have hna := notapp_of_tag (v := v) (by rw [← htag]; exact tag32_ne h5 (by decide))
    have hn := neutral_of_tag (v := v) (by rw [← htag]; exact tag32_ne h6 (by decide))
      (by rw [← htag]; exact tag32_ne h8 (by decide)) (by rw [← htag]; exact tag32_ne h1 (by decide))
    xcut (.eq σc xc φc wta wtb)
    case pre =>
      refine ⟨Base.step V hB rfl hdfs ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _)
        (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl), hbx, hax, ?_, hlw, hlwb⟩
      rw [hM]; unfold tlB
      exact head_skip hfa hfn hv hna hn
    case mem =>
      rw [hs15] at hm
      exact hm
    all_goals omega
  all_goals
    have hnn : neutral v = false ∧ ∀ f a, v ≠ .app f a := by
      first
      | (rename_i h5 h6 _
         simp only [hix] at h6
         exact nonneutral_of_tag (Or.inl (by rw [← htag]; have := tag32_eq h6; omega)))
      | (rename_i h5 h6 h8 _
         simp only [hix] at h8
         exact nonneutral_of_tag (Or.inr (Or.inl (by rw [← htag]; have := tag32_eq h8; omega))))
      | (rename_i h5 h6 h8 h1 _
         simp only [hix] at h1
         exact nonneutral_of_tag (Or.inr (Or.inr (by rw [← htag]; have := tag32_eq h1; omega))))
    have hMf : sucM V K n y = .ok (false, σc) := by
      rw [hM]; unfold tlB
      exact head_false hfa hfn hv hnn.2 hnn.1
    xend
    rw [hs15] at hm
    refine suc_ret V K false σc xc φc hbt hl24 rfl (by first | rfl | exact hdfs) ⟨rfl, rfl, rfl, h13, h14, h15⟩
      ⟨hks.1, hks.2.1, hks.2.2.1, hks.2.2.2⟩ hMf rfl hrep hgeo hext hφc hext_pk hm

set_option maxHeartbeats 4000000 in
theorem r_ul {k : Nat} (hk : XInfixAt StructUnitCert.code k) (n : Nat) (hK : KnotMeets V K n)
    (hul : (ulC V K n).Meets 0 (Kraken.Labels.label! "unit_like_loop"))
    (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σc : RState) (xc : KImg V) (φc wta : Nat) :
    (cuts V K n y R ra t).Region ((sucC V K n).Outcome 0 y R ra t) (.ul σc xc φc wta) := by
  xenter hk
  obtain ⟨hB, hax, hM, hlw⟩ := hpre
  have hB' := hB
  obtain ⟨hbt, hdfs, hks, h13, h14, h15, ht14, ht15, hbp, h12, htal, hlot, hareat, hlim, hφn, hφt, hacc, hrep,
    hgeo, hext, hφc, hext_pk, hla, hlb⟩ := hB'
  have hs14 : s.regs.r14.toBitVec = y.S := by rw [h14]; exact ht14
  have hs15 : s.regs.r15.toBitVec = y.B := by rw [h15]; exact ht15
  have hl24 : y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlot; omega
  have hl32 : y.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlot; omega
  obtain ⟨hsr, hsw⟩ := hareat.guard (slack := 24) (by omega)
  rw [← hbt] at hsr hsw
  have htn := t.regs.rsp.toBitVec.isLt
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hbt]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hareat.below (n := 32) hl32
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hbt]; bv_omega] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hneed' : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hw32 : wta < 2 ^ 32 := hlw.lt32 hrep.1.wf
  have hb32 : y.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  simp only [CutMem]
  rw [← hs14]
  xrun hk
  xcallK hul with (ConLecheX86.F2.Prove.F7.KArgs.next V y xc σc φc (⟨wta, y.a.d⟩ : HD)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [← hs14]
    xent
  case h14 => exact hs14
  case h15 => exact hs15
  case hregs => exact ⟨zx32 hax hw32, h12, hlw⟩
  case hrep => exact hrep
  case hn =>
    show φc ≤ min n ConLeche.unitLikeFuel
    rw [unitLikeFuel_eq]; exact Nat.le_min.mpr ⟨by omega, by omega⟩
  case htop => show φc ≤ fuelTop; omega
  case hlo => exact hlim
  case hneed => exact hneed'
  case hacc => exact hacc.of_geom hgeo
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdfs
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hks
      (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hret =>
  intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG1 : KGeom V y.x x1 := hgeo.trans hgeo1
  have hX1 : y.σ.store.Ext σ1.store := hext.trans hext1
  have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
  have hΦ1 : φ1 ≤ y.φ := Nat.le_trans hφ1 hφc
  xrun hk
  rotate_left
  ·
    rename_i _ hz _
    have hv := resB_false hres1 hz
    subst hv
    xend
    refine suc_ret V K false σ1 x1 φ1 hbt hl24 rfl rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩
      ⟨hks.1, hks.2.1, hks.2.2.1, hks.2.2.2⟩ (by rw [hM]; exact tlU_false hm1) rfl hrep1 hG1 hX1 hΦ1 hX1_pk ?_
    xsep hm
  rename_i _ hz
  have hv := resB_true hres1 hz
  subst hv
  xcallK hK.infer with (ConLecheX86.F2.Prove.F7.KArgs.next V y x1 σ1 φ1 (⟨y.a.b, true, y.a.d⟩ : HFD)) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact hs14
  case h15 => exact hs15
  case hregs => exact ⟨zx32 hbp hb32, rfl, h12, hlb.ext hext1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hΦ1 hφn
  case htop => exact Nat.le_trans hΦ1 hφt
  case hlo => exact hlim
  case hneed => exact hneed'
  case hacc => exact hacc.of_geom hG1
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdfs
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hks
      (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hret =>
  intro s2 tb σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  have hG2 : KGeom V y.x x2 := hG1.trans hgeo2
  have hX2 : y.σ.store.Ext σ2.store := hX1.trans hext2
  have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
  have hΦ2 : φ2 ≤ y.φ := Nat.le_trans hφ2 hΦ1
  have htb32 : tb < 2 ^ 32 := hres2.2.lt32 hrep2.1.wf
  xrun hk
  xcallK hK.whnf with (ConLecheX86.F2.Prove.F7.KArgs.next V y x2 σ2 φ2 (⟨tb, y.a.d⟩ : HD)) (frame := F3)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact hs14
  case h15 => exact hs15
  case hregs => exact ⟨zx32 hres2.1 htb32, h12, hres2.2⟩
  case hrep => exact hrep2
  case hn => exact Nat.le_trans hΦ2 hφn
  case htop => exact Nat.le_trans hΦ2 hφt
  case hlo => exact hlim
  case hneed => exact hneed'
  case hacc => exact hacc.of_geom hG2
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdfs
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hks
      (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hret =>
  intro s3 wtb σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
  have hG3 : KGeom V y.x x3 := hG2.trans hgeo3
  have hX3 : y.σ.store.Ext σ3.store := hX2.trans hext3
  have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
  have hΦ3 : φ3 ≤ y.φ := Nat.le_trans hφ3 hΦ2
  have hgc3 : KGeom V xc x3 := hgeo1.trans (hgeo2.trans hgeo3)
  have hxc3 : σc.store.Ext σ3.store := hext1.trans (hext2.trans hext3)
  have hxc3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (hext2.trans hext3) hext1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk))
  have hφc3 : φ3 ≤ φc := Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)
  obtain ⟨nv, hnv⟩ := Option.isSome_iff_exists.mp hres3.2
  have hw3 := viewE_span hrep3.1 hnv
  have hB8 : WrOK s.regs.r15.toBitVec (4 * x3.img.us.length) := by rw [hs15]; exact (hacc.of_geom hG3).1.2.1
  have hrax3 : s3.regs.rax.toBitVec.toNat = wtb := hres3.1
  have hwb32 : wtb < 2 ^ 32 := hres3.2.lt32 hrep3.1.wf
  rw [← hs15]
  have hix : s3.regs.rax.toBitVec.toNat = wtb := hrax3
  simp only [Handle] at hw3 hwb32 hrax3
  have hMb : sucM V K n y = tlB (K y.fe n y.e) y.a.d y.a.b wta wtb σ3 := by
    rw [hM]; exact tlU_true hm1 hm2 hm3
  obtain ⟨htag, -, -, -, -⟩ := live_facts hrep3.1 hnv
  xrun hk
  ·
    rename_i hne
    rw [hix] at hne
    have hnp : isPi nv = false := notpi_of_tag (by rw [← htag]; exact tag32_ne hne (by decide))
    xcut (.eq σ3 x3 φ3 wta wtb)
    case pre =>
      refine ⟨Base.step V hB rfl (by first | rfl | exact hdfs) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl hrep3 hgc3
        hxc3 hφc3 hxc3_pk, zx32 hax hw32, hrax3, ?_, hlw.ext hxc3, hres3.2⟩
      rw [hMb]; unfold tlB
      exact notpi_skip hrep3.1.wf hnv hnp (hlb.ext hxc3)
    case mem =>
      rw [hs15] at hm
      simp only [CutMem, KCells, StoreCells2]
      xsep hm
  ·
    rename_i heq
    rw [hix] at heq
    have hp : isPi nv = true := pi_of_tag (by rw [← htag]; have := tag32_eq heq; omega)
    have hfb : M3c.isForallEH wtb σ3 = .ok (true, σ3) := by have := isForallE_run hnv; rwa [hp] at this
    xcut (.hdb σ3 x3 φ3 wta wtb y.a.b)
    case pre =>
      exact ⟨Base.step V hB rfl (by first | rfl | exact hdfs) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl hrep3 hgc3
        hxc3 hφc3 hxc3_pk, zx32 hax hw32, hrax3, zx32 hbp hb32, hMb, hfb, hlw.ext hxc3, hres3.2, rfl, hlb.ext hxc3⟩
    case mem =>
      rw [hs15] at hm
      simp only [CutMem, KCells, StoreCells2]
      xsep hm
    case meas => simp only [Handle] at hb32 ⊢; omega

set_option maxHeartbeats 4000000 in
theorem r_eq {k : Nat} (hk : XInfixAt StructUnitCert.code k) (n : Nat) (hK : KnotMeets V K n)
    (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (σc : RState) (xc : KImg V) (φc wta wtb : Nat) :
    (cuts V K n y R ra t).Region ((sucC V K n).Outcome 0 y R ra t) (.eq σc xc φc wta wtb) := by
  xenter hk
  obtain ⟨hB, hbx, hax, hM, hlw, hlwb⟩ := hpre
  have hB' := hB
  obtain ⟨hbt, hdfs, hks, h13, h14, h15, ht14, ht15, hbp, h12, htal, hlot, hareat, hlim, hφn, hφt, hacc, hrep,
    hgeo, hext, hφc, hext_pk, hla, hlb⟩ := hB'
  have hs14 : s.regs.r14.toBitVec = y.S := by rw [h14]; exact ht14
  have hs15 : s.regs.r15.toBitVec = y.B := by rw [h15]; exact ht15
  have hl24 : y.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlot; omega
  have hl32 : y.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlot; omega
  obtain ⟨hsr, hsw⟩ := hareat.guard (slack := 24) (by omega)
  rw [← hbt] at hsr hsw
  have htn := t.regs.rsp.toBitVec.isLt
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hbt]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hareat.below (n := 32) hl32
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hbt]; bv_omega] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hneed' : y.lo.toNat + sigHHDB.need + 8 ≤ s.regs.rsp.toBitVec.toNat := by show y.lo.toNat + 0 + 8 ≤ _; omega
  have hwa32 : wta < 2 ^ 32 := hlw.lt32 hrep.1.wf
  have hwb32 : wtb < 2 ^ 32 := hlwb.lt32 hrep.1.wf
  simp only [CutMem]
  rw [← hs14]
  xrun hk
  xcallK hK.defeq with (ConLecheX86.F2.Prove.F7.KArgs.next V y xc σc φc (⟨wta, wtb, y.a.d⟩ : HHD)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [← hs14]
    xent
  case h14 => exact hs14
  case h15 => exact hs15
  case hregs => exact ⟨zx32 hbx hwa32, zx32 hax hwb32, h12, hlw, hlwb⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφc hφn
  case htop => exact Nat.le_trans hφc hφt
  case hlo => exact hlim
  case hneed => exact hneed'
  case hacc => exact hacc.of_geom hgeo
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdfs
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hks
      (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hret =>
  intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
  xrun hk
  xend
  refine suc_ret V K v1 σ1 x1 φ1 hbt hl24 rfl rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩
    ⟨hks.1, hks.2.1, hks.2.2.1, hks.2.2.2⟩ (by rw [hM]; exact hm1) hres1 hrep1 (hgeo.trans hgeo1) (hext.trans hext1)
    (Nat.le_trans hφ1 hφc) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) ?_
  xsep hm

/-! ## The function -/

/-- **`struct_unit_cert` meets its contract** over any view `V`, from the knot's entries at rank `n` and
`unit_like_loop`'s contract at model fuel `unitLikeFuel`. -/
theorem struct_unit_cert_meets_any {k : Nat} (hk : XInfixAt StructUnitCert.code k) (n : Nat)
    (hK : KnotMeets V K n) (hul : (ulC V K n).Meets 0 (Kraken.Labels.label! "unit_like_loop")) :
    (sucC V K n).Meets 0 (Kraken.Labels.label! "struct_unit_cert") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [sucC, armC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K n x R ra t).runs_label
    (fun
      | .entry => r_entry V K hk n hK x R ra t
      | .hda σc xc φc wta cur => r_hda V K hk n x R ra t σc xc φc wta cur
      | .ul σc xc φc wta => r_ul V K hk n hK hul x R ra t σc xc φc wta
      | .hdb σc xc φc wta wtb cur => r_hdb V K hk n x R ra t σc xc φc wta wtb cur
      | .eq σc xc φc wta wtb => r_eq V K hk n hK x R ra t σc xc φc wta wtb)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Machine

/-- **`struct_unit_cert` meets its contract** on
every host that holds its code, at every placement `k`, when the knot's entries meet theirs at rank `n` and
`unit_like_loop` meets `unitLikeLoopC W K n unitLikeFuel` (the bound `min n unitLikeFuel`). -/
theorem struct_unit_cert_meets_code [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) {k : Nat}
    (hk : XInfixAt StructUnitCert.code k) (n : Nat) (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hul : (unitLikeLoopC W K n ConLeche.unitLikeFuel).Meets 0 (Kraken.Labels.label! "unit_like_loop")) :
    (structUnitCertC W K n).Meets 0 (Kraken.Labels.label! "struct_unit_cert") :=
  struct_unit_cert_meets_any (ConLecheX86.F2.Prove.F7.KView.withEnv W) K hk n hK hul

/-- **`struct_unit_cert` meets its contract.** The code the reader reads from the pinned text of
`struct_unit_cert`, placed anywhere in any host program, meets `structUnitCertC W K n` whenever the
knot's entries meet theirs at rank `n` and `unit_like_loop` meets its contract at model fuel `unitLikeFuel`: for
every model state the bytes stand for (`KRep`), live expression handles `a`, `b` in `rdi`, `rsi` and depth `d`
in `rdx`, the call returns `rax` = the value of `structUnitCertH eager (K fe n eager) fe d a b` with the new
state's image in memory, or ends at a give-up. -/
theorem struct_unit_cert_meets [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.struct_unit_cert k) (n : Nat) (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hul : (unitLikeLoopC W K n ConLeche.unitLikeFuel).Meets 0 (Kraken.Labels.label! "unit_like_loop")) :
    (structUnitCertC W K n).Meets 0 (Kraken.Labels.label! "struct_unit_cert") :=
  struct_unit_cert_meets_code W K (StructUnitCert.code_eq_text ▸ hk) n hK hul

end ConLecheX86.F2.Prove.F7.StructUnitCert

/-! ## Axiom guards -/
