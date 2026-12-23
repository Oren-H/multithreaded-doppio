import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aText
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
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
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.IsPropType
open_if_ns ConLecheX86.Prove

/-! ## The model's runs -/

theorem view_run {σ : RState} {w : Handle} {v : NodeE} (hv : σ.store.viewE? w = some v) :
    Red.view w σ = .ok (v, σ) := by
  unfold Red.view Red.readS
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind, hv,
    StateT.pure]

/-- Interning `Level.zero` when the store holds it returns that handle and leaves the state as it was. -/
theorem zeroL_run {s : RState} {z : Handle} (hz : s.store.index[Node.l .zero]? = some z) :
    Red.zeroLF2 s = .ok (z, s) := by
  unfold Red.zeroLF2 Red.runW
  simp only [Store.mkLZero2, Store.internL2, Store.intern2, hz,
    bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind, set,
    StateT.set, MonadStateOf.set]
  rfl

section
variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {T : Handle}
variable {σ σ1 σ2 σ3 : RState} {tt w z u : Handle}

/-- The head normal form is not a sort: `false`, the state after `whnf`. -/
theorem ipt_false (h1 : k.inferIO d T σ = .ok (tt, σ1)) (h2 : k.whnf d tt σ1 = .ok (w, σ2)) {nv : NodeE}
    (hv : σ2.store.viewE? w = some nv) (hns : ∀ u, nv ≠ .sort u) : isPropTypeHF2 fe e k d T σ = .ok (false, σ2) := by
  unfold isPropTypeHF2
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (view_run hv)]
  cases nv <;> first | rfl | exact absurd rfl (hns _)

/-- The head normal form is `sort u`: the answer of the level comparison against `zero`. -/
theorem ipt_sort (h1 : k.inferIO d T σ = .ok (tt, σ1)) (h2 : k.whnf d tt σ1 = .ok (w, σ2))
    (hv : σ2.store.viewE? w = some (.sort u)) (hz : σ2.store.index[Node.l .zero]? = some z) {b : Bool}
    (h3 : isEquivLHF2 u z σ2 = .ok (some b, σ3)) : isPropTypeHF2 fe e k d T σ = .ok (b, σ3) := by
  unfold isPropTypeHF2
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (view_run hv)]
  dsimp only
  rw [RM.bind_ok (zeroL_run hz), RM.bind_ok h3]
  rfl

end

/-! ## Machine facts -/

/-- A pick `P ⊢ X ∗ ?F` with an open frame, by the heap layer's pick lemmas. -/
syntax "xpickF" : tactic
macro_rules
  | `(tactic| xpickF) => `(tactic| first
      | with_reducible exact X86WP.Heap.hpick_lhere
      | with_reducible exact X86WP.Heap.hpick_rhere
      | (apply X86WP.Heap.hpick_left; xpickF)
      | (apply X86WP.Heap.hpick_right; xpickF))

/-- The read of H slot 66 (the handle of level zero) at `S + 8456`, inside the H cells at `S + 8192`. -/
theorem slot66_rd {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)}
    (h : P ⊢ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs) ∗ F) (hl : hs.length = 4096) :
    X86WP.MemRd (Satisfies P) (S + 8456#64) .W32 (hs.getD 66 0#32) := by
  have hk : (S + 8456#64 - (S + 8192#64)).toNat = 264 := by
    have : S + 8456#64 - (S + 8192#64) = 264#64 := by bv_omega
    rw [this]; rfl
  exact ConLecheX86.Prove.Store.MemRd.of_words32_in h hk (by decide) (by omega)

/-- One stack word peeled off the top of a region below `r`. -/
theorem peel8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e4 : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e4]

theorem zx32h (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  have := v.isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

/-! ## The region -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

inductive Cut | entry

def cuts (n : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "is_prop_type"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (isPropC V K n).args x s ∧ (isPropC V K n).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
  meas
    | .entry => fun _ => 0

/-- **The return** of `is_prop_type` (the pushed `rbx` given back to the stack area). -/
theorem ipt_ret {n : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat) {w1 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : isPropTypeHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.i x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w1) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (isPropC V K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [← hsp, peel8 h8]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm'

theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.IsPropType.code k) (n : Nat) (hK : KnotMeets V K n)
    (hlv : (lvlEquivC V fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv")) (hLZ : LZeroSlot V)
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K n x R ra t).Region ((isPropC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hli⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hi32 : x.a.i < 2 ^ 32 := hli.lt32 hrep.1.wf
  rw [← h14]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    have h16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    rw [memRegion_split_below (n := 8) h8]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) (by omega)
    have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
      have := harea.below (n := 16) h16
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at this
    have hal' : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by omega
    have hneed' : x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by omega
    have hneed48 : x.lo.toNat + 48 + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by
      have h64 : x.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
      omega
    xrun hk
    xcallK hK.infer with (ConLecheX86.F2.Prove.F7.KArgs.next V x x.x x.σ x.φ (⟨x.a.i, true, x.a.d⟩ : HFD)) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14, hr8]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨hdi, rfl, hsi, hli⟩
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
        (any_absorb (any_absorb hm'))))
    case hret =>
    intro s1 tt σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hG1 : KGeom V x.x x1 := hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hΦ1 : φ1 ≤ x.φ := hφ1
    have htt32 : tt < 2 ^ 32 := hres1.2.lt32 hrep1.1.wf
    xrun hk
    xcallK hK.whnf with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨tt, x.a.d⟩ : HD)) (frame := F2)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨zx32 hres1.1 htt32, hsi, hres1.2⟩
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
        (any_absorb (any_absorb hm'))))
    case hret =>
    intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
    have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
    have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
    have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
    obtain ⟨nv, hnv⟩ := Option.isSome_iff_exists.mp hres2.2
    have hw3 := viewE_span hrep2.1 hnv
    have hB : WrOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [h15]; exact (hacc.of_geom hG2).1.2.1
    have hrax2 : s2.regs.rax.toBitVec.toNat = w := hres2.1
    have hw32 : w < 2 ^ 32 := hres2.2.lt32 hrep2.1.wf
    rw [← h15]
    have hlz2 : x2.hs.length = 4096 ∧ σ2.store.index[Node.l .zero]? = some (x2.hs.getD 66 0#32).toNat := by first | exact hLZ _ _ _ hrep2.2.2.2.1 | exact hLZ _ _ _ _ hrep2.1 hrep2.2.2.2.1
    have hhs2 : x2.hs.length = 4096 := hlz2.1
    have hH : RdOK (s.regs.r14.toBitVec + 8192#64) 16384 := by
      have := (hacc.of_geom hG2).2.2.2.1; rw [hhs2] at this; rw [h14]; exact this
    have hix : (s2.regs.rax.toBitVec * 4#64).toNat / 4 = w := by
      simp only [Handle] at hw32 hrax2
      rw [BitVec.toNat_mul, hrax2]; simp only [BitVec.toNat_ofNat]; omega
    simp only [Handle] at hw3 hw32 hrax2
    have hbw : s2.regs.rax.toBitVec.toNat < x2.img.us.length := by rw [hrax2]; omega
    have hbw2 : s2.regs.rax.toBitVec.toNat + 2 < x2.img.us.length := by rw [hrax2]; omega
    have hBr : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := RdOK.of_wr hB
    xrun hk
    ·
      rename_i heq
      have ht : (BitVec.setWidth 8 (x2.img.us.getD w 0#32)).toNat = tagOf (.e nv) := viewE_tag8 hrep2.1 hnv
      rw [hrax2] at heq
      rw [heq] at ht
      obtain ⟨u, rfl⟩ : ∃ u, nv = .sort u := by
        cases nv <;> simp [tagOf] at ht ⊢
      obtain ⟨hdu, hu32, hu⟩ := viewE_sort hrep2.1 hnv
      have hz := hlz2.2
      have hix1 : (s.regs.r15.toBitVec + s2.regs.rax.toBitVec * 4#64 + 8#64 - s.regs.r15.toBitVec).toNat / 4 =
          w + 2 := by
        have e : s.regs.r15.toBitVec + s2.regs.rax.toBitVec * 4#64 + 8#64 - s.regs.r15.toBitVec =
            s2.regs.rax.toBitVec * 4#64 + 8#64 := by bv_omega
        rw [e, BitVec.toNat_add, BitVec.toNat_mul, hrax2]; simp only [BitVec.toNat_ofNat]; omega
      rw [← h14]
      have hH66 : RdOK (s.regs.r14.toBitVec + 8456#64) 4 := by
        refine RdOK.within hH ?_
        have : s.regs.r14.toBitVec + 8456#64 - (s.regs.r14.toBitVec + 8192#64) = 264#64 := by bv_omega
        rw [this]; decide
      refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp
        (slot66_rd (S := s.regs.r14.toBitVec) (by xpickF) hhs2) hH66)) WrM.reg32 ?_
      xnormt
      xrun hk
      xcallK hlv with (ConLecheX86.F2.Prove.F7.KArgs.next V x x2 σ2 φ2 (⟨u, (x2.hs.getD 66 0#32).toNat⟩ : UV)) (frame := F3)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
        rw [← h14, ← h15]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs =>
        have hu2 : (x2.img.us.getD (w + 2) 0#32).toNat = u := by
          have h1 := u64At_low x2.img.us (w + 2)
          rw [BitVec.toNat_setWidth] at hu
          exact h1.symm.trans hu
        refine ⟨?_, zx32h _, hdu, zero_decodes hrep2.1.wf2 hz, hu32, BitVec.isLt _⟩
        show (BitVec.setWidth 64 (x2.img.us.getD (s2.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = u
        rw [hrax2, zx32h]; exact hu2
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hΦ2 hφt
      case htop => exact Nat.le_trans hΦ2 hφt
      case hlo => exact hlim
      case hneed => exact hneed48
      case hacc => exact hacc.of_geom hG2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
          (any_absorb (any_absorb hm'))))
      case hret =>
      intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      have hG3 : KGeom V x.x x3 := hG2.trans hgeo3
      have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
      have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
      have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
      xrun hk
      ·
        xend
        exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.decline hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 (by first | rfl | exact hdf)
          hkept (any_absorb (any_absorb (any_absorb (any_absorb (any_frame hm)))))
      ·
        rename_i hne
        obtain ⟨b, rfl⟩ : ∃ b, v3 = some b := by
          cases v3 with
          | none =>
            exfalso
            have h2 : s3.regs.rax.toBitVec.toNat = 2 := hres3
            have h2' : BitVec.setWidth 32 s3.regs.rax.toBitVec = 2#32 := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h2]; rfl
            rw [h2'] at hne; simp at hne
          | some b => exact ⟨b, rfl⟩
        xend
        exact ipt_ret V K b σ3 x3 φ3 hsp h8 rfl (by first | rfl | exact hdf) hsaved hkept
          (ipt_sort hm1 hm2 hnv hz hm3) hres3 hrep3 hG3 hX3 hΦ3 hX3_pk hm
    ·
      rename_i hne _
      have hns : ∀ u, nv ≠ .sort u := by
        rintro u rfl
        have ht : (BitVec.setWidth 8 (x2.img.us.getD w 0#32)).toNat = _ := viewE_tag8 hrep2.1 hnv
        rw [hrax2] at hne
        have h3 : BitVec.setWidth 8 (x2.img.us.getD w 0#32) = 3#8 := BitVec.eq_of_toNat_eq ht
        rw [h3] at hne; simp at hne
      xend
      rw [h15] at hm
      exact ipt_ret V K false σ2 x2 φ2 hsp h8 rfl (by first | rfl | exact hdf) hsaved hkept
        (ipt_false hm1 hm2 hnv hns) rfl hrep2 hG2 hX2 hΦ2 hX2_pk hm

/-- **`is_prop_type` meets its contract** on every host that holds its code, at every placement `k`, when the
knot's entries meet theirs at rank `n`, `lvl_equiv` meets its contract (at `fuelTop`, so at every fuel) and the
H slot `BI_LZERO` holds the handle of `Level.zero` (`LZeroSlot V`). -/
theorem is_prop_type_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.IsPropType.code k) (n : Nat) (hK : KnotMeets V K n)
    (hlv : (lvlEquivC V fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv")) (hLZ : LZeroSlot V) :
    (isPropC V K n).Meets 0 (Kraken.Labels.label! "is_prop_type") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [isPropC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K n x R ra t).runs_label (fun | .entry => r_entry V K hk n hK hlv hLZ x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`is_prop_type` meets its contract.** The code the reader reads from the pinned text of `is_prop_type`, placed anywhere in any host program, meets `isPropC V K n` whenever the knot's entries meet theirs at rank `n`, `lvl_equiv` meets its contract and
`BI_LZERO` holds the handle of `Level.zero`: for every model state the bytes stand for (`KRep`), every live
expression handle `T` in `rdi` and depth `d` in `rsi`, the call returns `rax` = the value of
`isPropTypeH fe eager (K fe n eager) d T` with the new state's image in memory, or ends at a give-up. -/
theorem is_prop_type_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.is_prop_type k) (n : Nat)
    (hK : KnotMeets V K n) (hlv : (lvlEquivC V fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hLZ : LZeroSlot V) :
    (isPropC V K n).Meets 0 (Kraken.Labels.label! "is_prop_type") :=
  is_prop_type_meets_code V K (ConLecheX86.F2.Prove.F7.IsPropType.code_eq_text ▸ hk) n hK hlv hLZ

end ConLecheX86.F2.Prove.F7.IsPropType
