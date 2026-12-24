import ConLecheX86.Prove.F7.FormerSortLoop
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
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
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.FormerSortLoop
import ConLecheX86.F2.Prove.F7.RecEtaTeleM
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.CtxU

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.UnitLikeLoop

open ConLecheX86.Prove.F7.FormerSortLoop (zext32 sub24_toNat wpS_ent end_any forall_kids2 t_of_s)

/-! ## The model's run equations -/

section Model

variable {fe : EnvV} {e : Bool} {k : KnotH}

/-- One binder's work behind its opening. -/
noncomputable def step (fe : EnvV) (e : Bool) (k : KnotH) (f d b fv : Nat) : RM Bool := do
  let body' ← Red.inst1F2 b fv
  unitLikeGoHF2 fe e k f (d + 1) body'

theorem m_succ_open {f d T w dom b : Nat} {σ σ1 : RState} (h1 : k.whnf d T σ = .ok (w, σ1))
    (hv : σ1.store.viewE? w = some (.forallE dom b)) :
    unitLikeGoHF2 fe e k (f + 1) d T σ = withOpenG opF2 d dom (step fe e k f d b) true σ1 := by
  rw [unitLikeGoHF2]
  rm_simp [h1, Red.view, Red.readS, hv]
  rfl

theorem m_step {f d b fv b' : Nat} {σ2 σ3 : RState} (h3 : Red.inst1F2 b fv 0 σ2 = .ok (b', σ3)) :
    step fe e k f d b fv σ2 = unitLikeGoHF2 fe e k f (d + 1) b' σ3 := by
  show (Red.inst1F2 b fv 0 >>= _) σ2 = _
  rw [ConLecheX86.Prove.F11.OpenRun.bind_run h3]

theorem m_succ_other {f d T w : Nat} {v : NodeE} {σ σ1 : RState} (h1 : k.whnf d T σ = .ok (w, σ1))
    (hv : σ1.store.viewE? w = some v) (hne : ∀ a b, v ≠ .forallE a b) :
    unitLikeGoHF2 fe e k (f + 1) d T σ = unitLikeStructHF2 fe e k (unitLikeLoopHF2 fe e k f) d w σ1 := by
  rw [unitLikeGoHF2]
  cases v with
  | forallE a b => exact absurd rfl (hne a b)
  | _ => rm_simp [h1, Red.view, Red.readS, hv]; rfl

/-- Asked before: the kept answer. -/
theorem m_kept {f d T : Nat} {σ : RState} {r : Bool} (h : DefeqC.last σ e T T = some r) : unitLikeLoopHF2 fe e k f d T σ = .ok (r, σ) := by
  unfold unitLikeLoopHF2 unitKeptH
  show (match DefeqC.last σ e T T with
      | some r => (pure r : RM Bool)
      | none => (do let r ← unitLikeGoHF2 fe e k f d T; putBM fe e T T r; pure r)) σ = _
  rw [h]; rfl

/-- Not asked before: the test's answer, and it is kept. -/
theorem m_asked {f d T : Nat} {σ σ1 σ2 : RState} {r : Bool} (h : DefeqC.last σ e T T = none) (hg : unitLikeGoHF2 fe e k f d T σ = .ok (r, σ1))
    (hp : putBM fe e T T r σ1 = .ok ((), σ2)) : unitLikeLoopHF2 fe e k f d T σ = .ok (r, σ2) := by
  unfold unitLikeLoopHF2 unitKeptH
  show (match DefeqC.last σ e T T with
      | some r => (pure r : RM Bool)
      | none => (do let r ← unitLikeGoHF2 fe e k f d T; putBM fe e T T r; pure r)) σ = _
  rw [h]
  rm_simp [hg, hp]

end Model

theorem fuel_sub1 {φ : Nat} (h1 : 1 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 1#64 = BitVec.ofNat 64 (φ - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem fuel_pos {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 1#64 = false) (h2 : φ < 2 ^ 64) : 1 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  lia

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The cut table -/

inductive Cut (V : KView) where
  | entry
  /-- the loop head: the model fuel `fc` of the pass, the depth `dc`, the model state, the image, `S_FUEL`, the
  current type -/
  | loop (fc dc : Nat) (σc : RState) (xc : KImg V) (φc : Nat) (cur : Handle)

/-- The return cell, the two pushed words and the type asked, `v`, below them (`t` the entry). -/
def FrameCells (ra : Int64) (v : BitVec 64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ v)

/-- The same frame relative to the loop's stack pointer `b` (`b = t.rsp - 24`). -/
def FrameS (ra : Int64) (v : BitVec 64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (b ↦₆₄ v)

omit [XHost] in
theorem frame_rel {ra : Int64} {v : BitVec 64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 24#64) :
    FrameCells ra v t = FrameS ra v t b := by
  have e1 : b + 24#64 - 8#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 24#64 - 16#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 24#64 - 24#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameCells, FrameS, hb, e1, e2, e3]

/-- What holds at the loop head besides the memory. -/
def LoopPre (n f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (t : MachineData) (fc dc : Nat) (σc : RState)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (cur : Handle) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rbp.toBitVec.toNat = dc ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ min n f ∧ x.φ ≤ fuelTop ∧
  DefeqC.last x.σ x.e x.a.i x.a.i = none ∧ LiveE x.σ.store x.a.i ∧
  RunsTo x.σ.store.ctx (unitLikeGoHF2 x.fe x.e (K x.fe n x.e) f x.a.d x.a.i x.σ) (unitLikeGoHF2 x.fe x.e (K x.fe n x.e) fc dc cur) σc ∧
  fc ≤ f ∧ KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe xc σc ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x xc ∧ ExtC x.σ.store σc.store ∧
  φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧ φc ≤ fc ∧ LiveE σc.store cur ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc

def cuts (n f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab | .entry => "unit_like_loop" | .loop .. => "unit_like_loop__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (unitLikeLoopC W K n f).args x s ∧
        (unitLikeLoopC W K n f).acc x s
    | .loop fc dc σc xc φc cur => LoopPre W K n f x t fc dc σc xc φc cur
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .loop _ _ _ xc φc _ => fun _ => SepProp.Satisfies (FrameCells ra (BitVec.ofNat 64 x.a.i) t ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ _ _ φc _ => fun _ => φc

omit [XHost] in
/-- A 64-bit cell as its two halves. -/
theorem cell_halves (a v : BitVec 64) :
    (a ↦₆₄ v) = ((a ↦₃₂ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ v.extractLsb' 32 32)) := by
  rw [pointsTo64_eq, pointsTo32_eq, pointsTo32_eq]
  have e := pointsToBytes_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    lia

omit [XHost] in
/-- The cell of the steps left as its two halves: the text reads the upper one alone. -/
theorem fuel_halves (S v : BitVec 64) :
    ((S + 64#64) ↦₆₄ v) = (((S + 64#64) ↦₃₂ v.extractLsb' 0 32) ∗ ((S + 68#64) ↦₃₂ v.extractLsb' 32 32)) := by
  rw [cell_halves, show S + 64#64 + 4#64 = S + 68#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
/-- **The memory at the return**: the return cell, the two saved words and the pad given back to the stack area,
the post's parts `A B C`, the caller's frame. -/
theorem ret_mem {m : DataMem} {b lo ra v1 v2 v3 : BitVec 64} {A B C R : SepProp}
    (h24 : lo.toNat + 24 ≤ (b + 24#64).toNat)
    (hm : m ⊨ ((b + 24#64) ↦₆₄ ra) ∗ ((b + 16#64) ↦₆₄ v1) ∗ ((b + 8#64) ↦₆₄ v2) ∗ (b ↦₆₄ v3) ∗
      memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 24#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 24#64).toNat - lo.toNat)) ∗ R) := by
  rw [frame3 h24]
  have e1 : b + 24#64 - 24#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 24#64 - 16#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 24#64 - 8#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) ?_
  xent

/-- **A return of the loop** (after `unit_like_struct`): the two saved words, the pad and the return cell given back
to the stack area (`b` the loop's stack pointer). -/
theorem ret_out {n f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD} {R : SepProp} {ra : Int64} {t st : MachineData}
    {b v3 : BitVec 64} (v : Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 24#64) (hlo1 : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : unitLikeLoopHF2 x.fe x.e (K x.fe n x.e) f x.a.d x.a.i x.σ = .ok (v, σ') ∧ resB v σ' st.noMem ∧
      KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ' ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (b ↦₆₄ v3) ∗ memRegion x.lo (b.toNat - x.lo.toNat) ∗
      KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ R) :
    (unitLikeLoopC W K n f).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) v σ' x' φ' (by rw [hrsp, hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept hres ?_
  rw [hb]
  exact ret_mem (by rw [← hb]; unfold cStackSlack at hlo1; lia) (SepProp.Satisfies.mono hP hm)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnitLikeLoop.code k) (n f ng : Nat) (hng : ng + 512 ≤ cStackSlack)
    (hpg : (DefeqC.pmGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ng).Meets 0 (Kraken.Labels.label! "pm_get"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n f x R ra t).Region ((unitLikeLoopC W K n f).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hle⟩, hrep, hφn, hφt, hlo, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hi32 : x.a.i < 2 ^ 32 := hle.lt32 hrep.1.wf
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14, ← hsp]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  case h.hf =>
    rename_i hguard
    have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
    rw [memRegion_split_below (n := 24) h24]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
    rw [fuel_halves s.regs.r14.toBitVec]
    have hb : t.regs.rsp.toBitVec = (s.regs.rsp.toBitVec - 24#64) + 24#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hal0 : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by rw [sub24_toNat (by lia)]; lia
    have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
      have := harea.below (n := 32) (by unfold cStackSlack at hlo; lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hneedM : x.lo.toNat + ng + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by
      rw [sub24_toNat (by lia)]; unfold cStackSlack at hlo hng; lia
    have hv0 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 x.a.i := by
      apply BitVec.eq_of_toNat_eq
      rw [zext32 hdi hi32, BitVec.toNat_ofNat]; lia
    have hv0n : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.i := zext32 hdi hi32
    xrun hk
    ·
      xend
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
        (end_any hm (by xent))
    xcallK hpg with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x.x x.σ x.φ (⟨x.a.i, x.a.i⟩ : HH)) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14, fuel_halves s.regs.r14.toBitVec, sub24_toNat (by lia)]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨hv0n, hv0n, hle, hle⟩
    case hrep => exact hrep
    case hn => exact hφt
    case htop => exact hφt
    case hlo => exact hlo
    case hneed => exact hneedM
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' (by exact hsaved.2.2.2.2.1) (by exact hsaved.2.2.2.2.2) hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
      have hφ1 : φ1 ≤ x.φ := hφ1'
      obtain ⟨hv, rfl⟩ : DefeqC.last x.σ x.e x.a.i x.a.i = v ∧ σ1 = x.σ := by
        have h0 : (Except.ok (DefeqC.last x.σ x.e x.a.i x.a.i, x.σ) : Except Stop (Option Bool × RState)) = .ok (v, σ1) := hm1
        have h1 := Prod.mk.inj (Except.ok.inj h0)
        exact ⟨h1.1, h1.2.symm⟩
      have hax : s1.regs.rax.toBitVec.toNat = DefeqC.pgCode v := hres1
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14]
      xrun hk
      ·
        rename_i hz
        obtain rfl : v = none := by
          cases v with
          | none => rfl
          | some r =>
            exfalso
            simp only [DefeqC.pgCode] at hax
            have h1 := congrArg BitVec.toNat hz
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hax] at h1
            cases r <;> simp at h1
        xcut (.loop f x.a.d x.σ x1 φ1 x.a.i)
        · exact ⟨by rw [← hsp], rfl, hkept, hsaved.2.2.1, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
            hv0n, hsi, by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15,
            by rw [← hsp]; exact hal, by rw [← hsp]; lia, by rw [← hsp]; exact harea, hlo, hφn, hφt, hv, hle, .here _ _,
            Nat.le_refl _, hrep1, hgeo1, ExtC.refl _, hφ1, hext1_pk, by lia, hle, hacc.of_geom hgeo1⟩
        · simp only [FrameCells, KnotWords, LimitCell, FuelCell, TowerCell]
          rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← h14, ← hv0]
          xsep hm
        · unfold fuelTop at hφt
          lia
      ·
        rename_i hz
        obtain ⟨r, rfl⟩ : ∃ r, v = some r := by
          cases v with
          | some r => exact ⟨r, rfl⟩
          | none =>
            exfalso
            simp only [DefeqC.pgCode] at hax
            refine absurd hz ?_
            have h1 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hax]
            simp [h1]
        xrun hk
        xend
        refine ret_out W K (v3 := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) r x.σ x1 φ1 hb (by rw [← hsp]; lia) ?_ rfl
          ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2⟩ hkept
          ⟨m_kept hv, ?_, hrep1, hgeo1, Store.Ext.refl _, hφ1, hext1_pk⟩ hm ?_
        · show s.regs.rsp.toBitVec + 8#64 = _
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec - 1#32)).toNat = r.toNat
          simp only [DefeqC.pgCode] at hax
          simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, hax]
          cases r <;> rfl
        · simp only [KnotWords, LimitCell, FuelCell, TowerCell]
          rw [← hsaved.1, ← hsaved.2.1, ← h14, show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
            show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
            show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          xent
set_option maxHeartbeats 8000000 in
theorem r_loop {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnitLikeLoop.code k) (n f nd : Nat) (hnd : nd ≤ 65536)
    {np : Nat} (hnp : np + 512 ≤ cStackSlack) (hpp : (DefeqC.pmPutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) np).Meets 0 (Kraken.Labels.label! "pm_put"))
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hV : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hfv : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hin : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hus : ∀ f', f' < f → (unitLikeStructC W K n f').Meets 0 (Kraken.Labels.label! "unit_like_struct"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (fc dc : Nat) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (cur : Handle) :
    (cuts W K n f x R ra t).Region ((unitLikeLoopC W K n f).Outcome 0 x R ra t) (.loop fc dc σc xc φc cur) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h12, h13, h14, h15, hbx, hbp, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, hask, hT, hmod, hfc,
    hrep, hgeo, hext, hφc, hext_pk, hφfc, hcur, hacc⟩ := hpre
  have hb := t_of_s hsp
  have ht24 : 24 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hsp]; exact sub24_toNat ht24
  have hc32 : cur < 2 ^ 32 := hcur.lt32 hrep.1.wf
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have htop' : φc < 2 ^ 64 := by unfold fuelTop at hφt; lia
  have hmin := Nat.min_le_left n f
  have hminf := Nat.min_le_right n f
  refine wpS_ent (P' := FrameS ra (BitVec.ofNat 64 x.a.i) t s.regs.rsp.toBitVec ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc ∗
      KnotWords x.S x.lim φc x.e ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame_rel hb, ← hsp]
    exact fun _ h => h
  simp only [FrameS, KnotWords, LimitCell, FuelCell, TowerCell]
  simp only [hS, hB]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by unfold cStackSlack at hlo1; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hneed0 : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hneedM : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  obtain ⟨hsr, hsw⟩ : StackAt 24 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo1; lia)
  rw [hb] at hsr hsw
  xrun hk
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent))
  rename_i hf
  have hφ1 := fuel_pos hf htop'
  obtain ⟨fc', rfl⟩ : ∃ fc', fc = fc' + 1 := ⟨fc - 1, by lia⟩
  xcallK hK.whnf with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x xc σc (φc - 1) (⟨cur, dc⟩ : HD)) (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    simp only [hS, hB]
    rw [← fuel_sub1 hφ1 htop']
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨zext32 hbx hc32, hbp, hcur⟩
  case hrep => exact hrep
  case hn => show φc - 1 ≤ n; lia
  case htop => show φc - 1 ≤ fuelTop; lia
  case hlo => exact hlo
  case hneed => exact hneed0
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 w σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
    have hφ1'' : φ1 ≤ φc - 1 := hφ1'
    have hax1 : s1.regs.rax.toBitVec.toNat = w := hres1.1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hres1.2
    have hlw : LiveE σ1.store w := hres1.2
    obtain ⟨htag1, hfl1, hw1, hw2, hw32⟩ := live_facts2 hrep1.1 hv
    have hup := Node.units_pos (Node.e v)
    have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x1 := hgeo.trans hgeo1
    have hX1 : ExtC x.σ.store σ1.store := hext.snoc hext1
    have hX1_pk := KPadsKept.transC hext (.of_ext hext1) hext_pk hext1_pk
    have hΦ1 : φ1 ≤ x.φ := by lia
    have hacc1 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 := hacc.of_geom hgeo1
    have hB1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
      rw [← hB]; exact hacc1.1.2.1
    have hax1' : s1.regs.rax.toBitVec.toNat < x1.img.us.length := by lia
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB]
    xrun hk
    ·
      rename_i h7
      rw [hax1] at h7
      have hte := ConLecheX86.F2.Prove.F7.FormerSortLoop.tag_of hrep1.1.arena hv (by decide) h7
      obtain ⟨dom, body, rfl⟩ : ∃ a b, v = .forallE a b := by
        cases v <;> simp [tagOf] at hte <;> exact ⟨_, _, rfl⟩
      have hfd : x1.img.us.getD (w + 1) 0 = BitVec.ofNat 32 dom := hfl1.1
      have hfb : x1.img.us.getD (w + 2) 0 = BitVec.ofNat 32 body := hfl1.2
      have hu3 : (Node.e (NodeE.forallE dom body)).units = 3 := rfl
      have hw2u : s1.regs.rax.toBitVec.toNat + 2 < x1.img.us.length := by lia
      obtain ⟨hdw, hbw, hld, hlb⟩ := forall_kids2 hrep1.1.wf hv
      have hd32 : dom < 2 ^ 32 := Nat.lt_trans hdw hw32
      have hb32 : body < 2 ^ 32 := Nat.lt_trans hbw hw32
      have hdom : (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = dom := by
        rw [hax1]; exact unit_val hfd hd32
      have hbody : (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = body := by
        rw [hax1]; exact unit_val hfb hb32
      xrun hk
      xcallKF2 (show (ctxOpenK (ConLecheX86.F2.Prove.F7.KView.withEnv W) opF2 nd).Meets 0 (Kraken.Labels.label! "ctx_open") from hfv) with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x1 σ1 φ1 (⟨dc, dom, true⟩ : OA)) (frame := F2)
      case hmem =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        simp only [hS, hB]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs => exact ⟨hbp, hdom, ⟨fun _ => rfl, fun _ => rfl⟩, hld⟩
      case hxi => trivial
      case hxf => exact AfterOne.first _ _
      case hrep => exact hrep1
      case hn => show φ1 ≤ fuelTop; lia
      case htop => show φ1 ≤ fuelTop; lia
      case hlo => exact hlo
      case hneed => exact hneedM
      case hacc => exact hacc1
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
      case hret =>
        intro s2 fv σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        have hφ2' : φ2 ≤ φ1 := hφ2
        have hfv2 : s2.regs.rax.toBitVec.toNat = fv := hres2.1
        have hlfv : LiveE σ2.store fv := hres2.2
        have hdc32 : dc < 2 ^ 32 := Nat.lt_trans (openOK_opF2.openC hrep1.1.wf2 hld hm2).1 (by decide)
        have hrun := RunsTo.opened openOK_opF2 (hmod.go (m_succ_open hm1 hv) hext1) (hV.strict hrep1) hrep1.1.wf2 hld hm2
        have hrepo := hV.rep (ctxAt dc fv σ1.store.ctx) hrep2
        have hc2 : ExtC σ1.store (putCtx σ2 (ctxAt dc fv σ1.store.ctx)).store := (ExtC.of_ext hext2).withCtx _
        have hlfo : LiveE (putCtx σ2 (ctxAt dc fv σ1.store.ctx)).store fv := hlfv
        have hfv32 : fv < 2 ^ 32 := hlfv.lt32 hrep2.1.wf
        have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x2 := hG1.trans hgeo2
        have hX2 : ExtC x.σ.store (putCtx σ2 (ctxAt dc fv σ1.store.ctx)).store := (hX1.snoc hext2).withCtx _
        have hX2_pk : KPadsKept x.σ.store (putCtx σ2 (ctxAt dc fv σ1.store.ctx)).store x.x.img x2.img := by
          have h0 := KPadsKept.transC hX1 (.of_ext hext2) hX1_pk hext2_pk
          exact h0
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        simp only [hS, hB]
        xrun hk
        xcallK hin with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x2 (putCtx σ2 (ctxAt dc fv σ1.store.ctx)) φ2 (⟨body, fv, 0⟩ : HHN)) (frame := F3)
        case hmem =>
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          simp only [hS, hB]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs => exact ⟨hbody, zext32 hfv2 hfv32, rfl, LiveE.extC hlb hc2, hlfo⟩
        case hrep => exact hrepo
        case hn => show φ2 ≤ fuelTop; lia
        case htop => show φ2 ≤ fuelTop; lia
        case hlo => exact hlo
        case hneed => exact hneedM
        case hacc => exact hacc.of_geom (hgeo1.trans hgeo2)
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
        case hret =>
          intro s3 b' σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          have hφ3' : φ3 ≤ φ2 := hφ3
          have hb3 : s3.regs.rax.toBitVec.toNat = b' := hres3.1
          have hlb3 : LiveE σ3.store b' := hres3.2
          have hb'32 : b' < 2 ^ 32 := hlb3.lt32 hrep3.1.wf
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          simp only [hS, hB]
          xrun hk
          xcut (.loop fc' (dc + 1) σ3 x3 φ3 b')
          · refine ⟨hsp, rfl, hkept, h12, h13, h14, h15, zext32 hb3 hb'32, ?_, hS14, hB15, hal, hlo1, harea, hlo,
              hφn, hφt, hask, hT, hrun.go (m_step hm3) hext3, by lia, hrep3, hG2.trans hgeo3,
              hX2.snoc hext3, by lia, KPadsKept.transC hX2 (.of_ext hext3) hX2_pk hext3_pk, by lia, hlb3, hacc.of_geom ((hgeo1.trans hgeo2).trans hgeo3)⟩
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · rw [frame_rel hb, ← hsp]
            simp only [FrameS, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
            simp only [hS, hB]
            xsep hm
          · show φ3 < φc
            lia
    ·
      rename_i h7
      rw [hax1] at h7
      have hne := ConLecheX86.F2.Prove.F7.FormerSortLoop.tag_ne hrep1.1.arena hv h7
      have hne' : ∀ a b, v ≠ .forallE a b := fun a b he => hne (by rw [he]; rfl)
      xcallK (hus fc' (by lia)) with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x1 σ1 φ1 (⟨w, dc⟩ : HD)) (frame := G2)
      case hmem =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        simp only [hS, hB]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs => exact ⟨zext32 hax1 hw32, hbp, hlw⟩
      case hrep => exact hrep1
      case hn => show φ1 ≤ min n fc'; lia
      case htop => show φ1 ≤ fuelTop; lia
      case hlo => exact hlo
      case hneed => exact hneed0
      case hacc => exact hacc1
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
      case hret =>
        intro s2 bb σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        have hφ2' : φ2 ≤ φ1 := hφ2
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        simp only [hS, hB]
        have hbb : s2.regs.rax.toBitVec.toNat = bb.toNat := hres2
        have hT2 : LiveE (putCtx σ2 x.σ.store.ctx).store x.a.i := by
          have h0 := LiveE.extC (LiveE.extC hT hX1) (.of_ext hext2)
          exact h0
        have hT32 : x.a.i < 2 ^ 32 := (show LiveE σ2.store x.a.i from hT2).lt32 hrep2.1.wf
        have hTn : (BitVec.ofNat 64 x.a.i).toNat = x.a.i := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hT32 (by decide))
        have hb32 : bb.toNat < 2 ^ 32 := by cases bb <;> decide
        have hG2 := hG1.trans hgeo2
        have hans := hmod.done ((m_succ_other hm1 hv hne').trans hm2) (hext1.trans hext2)
        have hrepb := hV.rep x.σ.store.ctx hrep2
        have hX2 : x.σ.store.Ext (putCtx σ2 x.σ.store.ctx).store := (hX1.snoc hext2).back
        have hX2_pk : KPadsKept x.σ.store (putCtx σ2 x.σ.store.ctx).store x.x.img x2.img := by
          have h0 := KPadsKept.transC hX1 (.of_ext hext2) hX1_pk hext2_pk
          exact h0
        xrun hk
        xcallK hpp with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x2 (putCtx σ2 x.σ.store.ctx) φ2 (⟨x.a.i, x.a.i, bb⟩ : DefeqC.HHB)) (frame := F4)
        case hmem =>
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          simp only [hS, hB]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs =>
          exact ⟨hTn, hTn, by show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = _; exact zext32 hbb hb32, hT2, hT2⟩
        case hrep => exact hrepb
        case hn => show φ2 ≤ fuelTop; lia
        case htop => show φ2 ≤ fuelTop; lia
        case hlo => exact hlo
        case hneed => show x.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnp; lia
        case hacc => exact hacc.of_geom (hgeo1.trans hgeo2)
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
        case hret =>
          intro s3 u σ3 x3 φ3 hm3 _ hrep3 hgeo3 hext3 hφ3 hext3_pk
          have hφ3' : φ3 ≤ φ2 := hφ3
          have hput : putBM x.fe x.e x.a.i x.a.i bb (putCtx σ2 x.σ.store.ctx) = .ok ((), σ3) := by cases u; exact hm3
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          simp only [hS, hB]
          xrun hk
          xend
          refine ret_out W K (v3 := BitVec.ofNat 64 x.a.i) bb σ3 x3 φ3 hb hlo1 ?_ rfl ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept
            ⟨m_asked hask hans hput, ?_, hrep3, hG2.trans hgeo3, hX2.trans hext3,
              by lia, ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk⟩ hm ?_
          · first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = bb.toNat
            exact zext32 hbb hb32
          · simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
            simp only [hS, hB]
            xent

/-- **`unit_like_loop` meets its contract** on every host that holds its code, at every placement `k`, at every
rank `n` and model fuel `f`, whenever the knot's entries meet theirs at rank `n`, `ctx_open`, `inst1_m`, `pm_get` and `pm_put` meet
their knot forms at `fuelTop` with a stack need `nd` of at most 64 KiB, and `unit_like_struct` meets
`unitLikeStructC W K n f'` at every model fuel `f' < f`. -/
theorem unit_like_loop_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnitLikeLoop.code k) (n f nd : Nat) (hnd : nd ≤ 65536)
    {ng : Nat} (hng : ng + 512 ≤ cStackSlack) (hpg : (DefeqC.pmGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ng).Meets 0 (Kraken.Labels.label! "pm_get"))
    {np : Nat} (hnp : np + 512 ≤ cStackSlack) (hpp : (DefeqC.pmPutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) np).Meets 0 (Kraken.Labels.label! "pm_put"))
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hV : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hfv : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hin : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hus : ∀ f', f' < f → (unitLikeStructC W K n f').Meets 0 (Kraken.Labels.label! "unit_like_struct")) :
    (unitLikeLoopC W K n f).Meets 0 (Kraken.Labels.label! "unit_like_loop") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts W K n f x R ra t).runs_label
    (fun
      | .entry => r_entry W K hk n f ng hng hpg x R ra t
      | .loop fc dc σc xc φc cur => r_loop W K hk n f nd hnd hnp hpp hK hV hfv hin hus x R ra t fc dc σc xc φc cur)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F7.UnitLikeLoop
