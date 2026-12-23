import ConLecheX86Text.Version14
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
import ConLecheX86.F2.Prove.F7.G7aText
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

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

theorem m_succ_step {f d T w dom b fv b' : Nat} {σ σ1 σ2 σ3 : RState} (h1 : k.whnf d T σ = .ok (w, σ1))
    (hv : σ1.store.viewE? w = some (.forallE dom b)) (h2 : mkFVarHF2 d dom σ1 = .ok (fv, σ2))
    (h3 : Red.inst1F2 b fv 0 σ2 = .ok (b', σ3)) :
    unitLikeLoopHF2 fe e k (f + 1) d T σ = unitLikeLoopHF2 fe e k f (d + 1) b' σ3 := by
  have h2' : Red.mkEF2 (.fvar d dom) σ1 = .ok (fv, σ2) := h2
  rw [unitLikeLoopHF2]
  rm_simp [h1, Red.view, Red.readS, hv, h2', h3]

theorem m_succ_other {f d T w : Nat} {v : NodeE} {σ σ1 : RState} (h1 : k.whnf d T σ = .ok (w, σ1))
    (hv : σ1.store.viewE? w = some v) (hne : ∀ a b, v ≠ .forallE a b) :
    unitLikeLoopHF2 fe e k (f + 1) d T σ = unitLikeStructHF2 fe e k (unitLikeLoopHF2 fe e k f) d w σ1 := by
  rw [unitLikeLoopHF2]
  cases v with
  | forallE a b => exact absurd rfl (hne a b)
  | _ => rm_simp [h1, Red.view, Red.readS, hv]

end Model

theorem fuel_sub1 {φ : Nat} (h1 : 1 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 1#64 = BitVec.ofNat 64 (φ - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem fuel_pos {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 1#64 = false) (h2 : φ < 2 ^ 64) : 1 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The cut table -/

inductive Cut (V : KView) where
  | entry
  /-- the loop head: the model fuel `fc` of the pass, the depth `dc`, the model state, the image, `S_FUEL`, the
  current type -/
  | loop (fc dc : Nat) (σc : RState) (xc : KImg V) (φc : Nat) (cur : Handle)

/-- The return cell, the two pushed words and the pad below them (`t` the entry). -/
def FrameCells (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8

/-- The same frame relative to the loop's stack pointer `b` (`b = t.rsp - 24`). -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion b 8

omit [XHost] in
theorem frame_rel {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 24#64) :
    FrameCells ra t = FrameS ra t b := by
  have e1 : b + 24#64 - 8#64 = b + 16#64 := by bv_omega
  have e2 : b + 24#64 - 16#64 = b + 8#64 := by bv_omega
  have e3 : b + 24#64 - 24#64 = b := by bv_omega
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
  unitLikeLoopHF2 x.fe x.e (K x.fe n x.e) f x.a.d x.a.i x.σ = unitLikeLoopHF2 x.fe x.e (K x.fe n x.e) fc dc cur σc ∧
  fc ≤ f ∧ KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe xc σc ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x xc ∧ x.σ.store.Ext σc.store ∧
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
    | .loop _ _ _ xc φc _ => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ _ _ φc _ => fun _ => φc

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnitLikeLoop.code k) (n f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD)
    (R : SepProp) (ra : Int64) (t : MachineData) :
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
    have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
    rw [memRegion_split_below (n := 24) h24]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by omega)
    xrun hk
    xcut (.loop f x.a.d x.σ x.x x.φ x.a.i)
    · refine ⟨by rw [hsp], hdf, hkept, hsaved.2.2.1, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
        zext32 hdi hi32, hsi, by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15,
        by rw [← hsp]; exact hal, by rw [← hsp]; omega, by rw [← hsp]; exact harea, hlo, hφn, hφt, rfl,
        Nat.le_refl _, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, by omega, hle, hacc⟩
    · simp only [FrameCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← hsp, sub24_toNat (by omega), ← hsaved.1, ← hsaved.2.1, ← h14]
      xsep hm
    · unfold fuelTop at hφt
      omega

omit [XHost] in
/-- **The memory at the return**: the return cell, the two saved words and the pad given back to the stack area,
the post's parts `A B C`, the caller's frame. -/
theorem ret_mem {m : DataMem} {b lo ra v1 v2 : BitVec 64} {A B C R : SepProp}
    (h24 : lo.toNat + 24 ≤ (b + 24#64).toNat)
    (hm : m ⊨ ((b + 24#64) ↦₆₄ ra) ∗ ((b + 16#64) ↦₆₄ v1) ∗ ((b + 8#64) ↦₆₄ v2) ∗ memRegion b 8 ∗
      memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 24#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 24#64).toNat - lo.toNat)) ∗ R) := by
  rw [frame3 h24]
  have e1 : b + 24#64 - 24#64 = b := by bv_omega
  have e2 : b + 24#64 - 16#64 = b + 8#64 := by bv_omega
  have e3 : b + 24#64 - 8#64 = b + 16#64 := by bv_omega
  rw [e1, e2, e3]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  xent

/-- **A return of the loop** (after `unit_like_struct`): the two saved words, the pad and the return cell given back
to the stack area (`b` the loop's stack pointer). -/
theorem ret_out {n f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD} {R : SepProp} {ra : Int64} {t st : MachineData}
    {b : BitVec 64} (v : Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 24#64) (hlo1 : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : unitLikeLoopHF2 x.fe x.e (K x.fe n x.e) f x.a.d x.a.i x.σ = .ok (v, σ') ∧ resB v σ' st.noMem ∧
      KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ' ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion b 8 ∗ memRegion x.lo (b.toNat - x.lo.toNat) ∗
      KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ R) :
    (unitLikeLoopC W K n f).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) v σ' x' φ' (by rw [hrsp, hb]; bv_omega) hdf hsaved hkept hres ?_
  rw [hb]
  exact ret_mem (by rw [← hb]; unfold cStackSlack at hlo1; omega) (SepProp.Satisfies.mono hP hm)

set_option maxHeartbeats 8000000 in
theorem r_loop {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnitLikeLoop.code k) (n f nd : Nat) (hnd : nd ≤ 65536)
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hfv : (mkFVarK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hus : ∀ f', f' < f → (unitLikeStructC W K n f').Meets 0 (Kraken.Labels.label! "unit_like_struct"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (fc dc : Nat) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (cur : Handle) :
    (cuts W K n f x R ra t).Region ((unitLikeLoopC W K n f).Outcome 0 x R ra t) (.loop fc dc σc xc φc cur) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h12, h13, h14, h15, hbx, hbp, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, hmod, hfc,
    hrep, hgeo, hext, hφc, hext_pk, hφfc, hcur, hacc⟩ := hpre
  have hb := t_of_s hsp
  have ht24 : 24 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hsp]; exact sub24_toNat ht24
  have hc32 : cur < 2 ^ 32 := hcur.lt32 hrep.1.wf
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have htop' : φc < 2 ^ 64 := by unfold fuelTop at hφt; omega
  have hmin := Nat.min_le_left n f
  have hminf := Nat.min_le_right n f
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc ∗
      KnotWords x.S x.lim φc x.e ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame_rel hb, ← hsp]
    exact fun _ h => h
  simp only [FrameS, KnotWords, LimitCell, FuelCell, TowerCell]
  simp only [hS, hB]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by unfold cStackSlack at hlo1; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; bv_omega] at this
  have hneed0 : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have hneedM : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  obtain ⟨hsr, hsw⟩ : StackAt 24 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo1; omega)
  rw [hb] at hsr hsw
  xrun hk
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent))
  rename_i hf
  have hφ1 := fuel_pos hf htop'
  obtain ⟨fc', rfl⟩ : ∃ fc', fc = fc' + 1 := ⟨fc - 1, by omega⟩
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
  case hn => show φc - 1 ≤ n; omega
  case htop => show φc - 1 ≤ fuelTop; omega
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
    have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hΦ1 : φ1 ≤ x.φ := by omega
    have hacc1 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 := hacc.of_geom hgeo1
    have hB1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
      rw [← hB]; exact RdOK.of_wr hacc1.1.2.1
    have hax1' : s1.regs.rax.toBitVec.toNat < x1.img.us.length := by omega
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
      have hw2u : s1.regs.rax.toBitVec.toNat + 2 < x1.img.us.length := by omega
      obtain ⟨hdw, hbw, hld, hlb⟩ := forall_kids2 hrep1.1.wf hv
      have hd32 : dom < 2 ^ 32 := Nat.lt_trans hdw hw32
      have hb32 : body < 2 ^ 32 := Nat.lt_trans hbw hw32
      have hdom : (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = dom := by
        rw [hax1]; exact unit_val hfd hd32
      have hbody : (BitVec.setWidth 64 (x1.img.us.getD (s1.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = body := by
        rw [hax1]; exact unit_val hfb hb32
      xrun hk
      xcallK hfv with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x1 σ1 φ1 (⟨dc, dom⟩ : NH)) (frame := F2)
      case hmem =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        simp only [hS, hB]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs => exact ⟨hbp, hdom, hld⟩
      case hrep => exact hrep1
      case hn => show φ1 ≤ fuelTop; omega
      case htop => show φ1 ≤ fuelTop; omega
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
        have hdc32 : dc < 2 ^ 32 := ConLecheX86.F2.Prove.F7.RecEtaTele.mkFVar_idx hrep1.1.wf hm2
        have hfv32 : fv < 2 ^ 32 := hlfv.lt32 hrep2.1.wf
        have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x2 := hG1.trans hgeo2
        have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        simp only [hS, hB]
        xrun hk
        xcallK hin with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x2 σ2 φ2 (⟨body, fv, 0⟩ : HHN)) (frame := F3)
        case hmem =>
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          simp only [hS, hB]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs => exact ⟨hbody, zext32 hfv2 hfv32, rfl, hlb.ext hext2, hlfv⟩
        case hrep => exact hrep2
        case hn => show φ2 ≤ fuelTop; omega
        case htop => show φ2 ≤ fuelTop; omega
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
              hφn, hφt, hmod.trans (m_succ_step hm1 hv hm2 hm3), by omega, hrep3, hG2.trans hgeo3,
              hX2.trans hext3, by omega, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk), by omega, hlb3, hacc.of_geom ((hgeo1.trans hgeo2).trans hgeo3)⟩
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          · rw [frame_rel hb, ← hsp]
            simp only [FrameS, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
            simp only [hS, hB]
            xsep hm
          · show φ3 < φc
            omega
    ·
      rename_i h7
      rw [hax1] at h7
      have hne := ConLecheX86.F2.Prove.F7.FormerSortLoop.tag_ne hrep1.1.arena hv h7
      have hne' : ∀ a b, v ≠ .forallE a b := fun a b he => hne (by rw [he]; rfl)
      xcallK (hus fc' (by omega)) with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x1 σ1 φ1 (⟨w, dc⟩ : HD)) (frame := F2)
      case hmem =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        simp only [hS, hB]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs => exact ⟨zext32 hax1 hw32, hbp, hlw⟩
      case hrep => exact hrep1
      case hn => show φ1 ≤ min n fc'; omega
      case htop => show φ1 ≤ fuelTop; omega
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
        xrun hk
        xend
        refine ret_out W K bb σ2 x2 φ2 hb hlo1 ?_ rfl ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept
          ⟨hmod.trans ((m_succ_other hm1 hv hne').trans hm2), hres2, hrep2, hG1.trans hgeo2, hX1.trans hext2,
            by omega, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)⟩ hm ?_
        · first | rfl | bv_omega
        · simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
          simp only [hS, hB]
          xent

/-- **`unit_like_loop` meets its contract** on every host that holds its code, at every placement `k`, at every
rank `n` and model fuel `f`, whenever the knot's entries meet theirs at rank `n`, `st_mk_fvar` and `inst1_m` meet
their knot forms at `fuelTop` with a stack need `nd` of at most 64 KiB, and `unit_like_struct` meets
`unitLikeStructC W K n f'` at every model fuel `f' < f`. -/
theorem unit_like_loop_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.UnitLikeLoop.code k) (n f nd : Nat) (hnd : nd ≤ 65536)
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hfv : (mkFVarK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hus : ∀ f', f' < f → (unitLikeStructC W K n f').Meets 0 (Kraken.Labels.label! "unit_like_struct")) :
    (unitLikeLoopC W K n f).Meets 0 (Kraken.Labels.label! "unit_like_loop") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts W K n f x R ra t).runs_label
    (fun
      | .entry => r_entry W K hk n f x R ra t
      | .loop fc dc σc xc φc cur => r_loop W K hk n f nd hnd hK hfv hin hus x R ra t fc dc σc xc φc cur)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem unit_like_loop_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.unit_like_loop k) (n f nd : Nat)
    (hnd : nd ≤ 65536) (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hfv : (mkFVarK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hus : ∀ f', f' < f → (unitLikeStructC W K n f').Meets 0 (Kraken.Labels.label! "unit_like_struct")) :
    (unitLikeLoopC W K n f).Meets 0 (Kraken.Labels.label! "unit_like_loop") :=
  unit_like_loop_meets_code W K (X86WP.infix_append_left (ConLecheX86.F2.Prove.F7.UnitLikeLoop.code_eq_text ▸ hk)) n f nd hnd hK hfv hin hus

end ConLecheX86.F2.Prove.F7.UnitLikeLoop
