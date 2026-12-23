import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC inferC defeqC
open ConLecheX86.Prove.F11.Leaf hiding mkLZeroK mkLParamK mkLListK mkPiK mkFVarIK inst1IK abs1IK absRangeK lvlLeqK
  lpsHasK paramLevelsG ctorResidG structDomsG fieldSortsG closeTeleG whnfTeleK
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Leaf

namespace ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode (code)

/-! ## The model's side -/

section Model

variable {σ : Type} [IndCtx σ]

theorem go_nil : (paramLevels.goF2 ([] : List Handle) : AM σ (List Handle)) = pure [] := rfl

theorem go_cons (n : Handle) (ns : List Handle) :
    (paramLevels.goF2 (n :: ns) : AM σ (List Handle)) = (do
      let u ← internLNodeF2 (.param n)
      let rest ← paramLevels.goF2 ns
      pure (u :: rest)) := rfl

theorem paramLevels_eq (lps : List Handle) :
    (paramLevelsMkF2 lps : AM σ Handle) = (paramLevels.goF2 lps >>= fun l => internLsNodeMkF2 l) := rfl

/-- The rest of the model's walk after the handles `us` are made: the walk of the names `lps` left. -/
noncomputable def restRun (lps us : List Handle) : AM σ (List Handle) := do
  let rest ← paramLevels.goF2 lps
  pure (us ++ rest)

theorem restRun_start (lps : List Handle) : (restRun lps [] : AM σ (List Handle)) = paramLevels.goF2 lps := by
  simp only [restRun, List.nil_append, bind_pure]

theorem restRun_step {n : Handle} {ns us : List Handle} {s s' : σ} {u : Handle}
    (h : (internLNodeF2 (.param n) : AM σ Handle) s = .ok (u, s')) :
    (restRun (n :: ns) us : AM σ (List Handle)) s = (restRun ns (us ++ [u]) : AM σ (List Handle)) s' := by
  have e : (restRun (n :: ns) us : AM σ (List Handle)) =
      (internLNodeF2 (.param n) >>= fun u => (restRun ns (us ++ [u]) : AM σ (List Handle))) := by
    simp only [restRun, go_cons, bind_assoc, pure_bind, List.append_assoc, List.singleton_append]
  rw [e]
  show (do let p ← (internLNodeF2 (.param n) : AM σ Handle) s; (restRun ns (us ++ [p.1]) : AM σ _) p.2) = _
  rw [h]; rfl

theorem paramLevels_ok {lps us : List Handle} {s s1 s2 : σ} {v : Handle}
    (h1 : (paramLevels.goF2 lps : AM σ (List Handle)) s = .ok (us, s1))
    (h2 : (internLsNodeMkF2 us : AM σ Handle) s1 = .ok (v, s2)) : (paramLevelsMkF2 lps : AM σ Handle) s = .ok (v, s2) := by
  rw [paramLevels_eq]
  show (do let p ← (paramLevels.goF2 lps : AM σ (List Handle)) s; (internLsNodeMkF2 p.1 : AM σ Handle) p.2) = _
  rw [h1]; exact h2

theorem restRun_nil (us : List Handle) (s : σ) : (restRun [] us : AM σ (List Handle)) s = .ok (us, s) := by
  simp only [restRun, go_nil, pure_bind, List.append_nil]; rfl

end Model

/-! ## Memory -/

/-- A list of 32-bit cells is an owned region of its bytes. -/
theorem ibList_region (a : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    IbList a vs ⊢ memRegion a (4 * vs.length) := by
  induction vs generalizing a with
  | nil => simp only [IbList, pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    simp only [List.length_cons] at h
    simp only [IbList, pointsToWords32_cons, List.length_cons]
    rw [show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega, memRegion_split a 4 _ (by omega)]
    refine sepConj_mono ?_ (ih (a + 4#64) (by omega))
    have := hpick_region_of_pts32 (Q := a ↦₃₂ v) (F := emp) (a := a) (v := v) (by rw [sepConj_emp]; exact entails_refl _)
    rwa [sepConj_emp] at this

/-- A record of the chunks is readable. -/
theorem InRO.rdok [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) (hacc : ROAcc R) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub (8 * o) (8 * rec.length) (by omega)
    · exact ih ⟨c', hc', o, rfl, hl, hr⟩ hacc.2

/-- Memory that holds `P`, `P` entailing `R ∗ X`: any heap beside `R`. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- The buffer's size: `k` u32 rounded up to 16 bytes. -/
def bufOf (k : Nat) : Nat := (4 * k + 15) / 16 * 16

theorem bufOf_ge (k : Nat) : 4 * k ≤ bufOf k := by unfold bufOf; omega

theorem bufOf_mod (k : Nat) : bufOf k % 16 = 0 := by unfold bufOf; omega

/-! ## The cuts -/

variable [XHost] (T : TierI)

section Regions

variable (nd : Nat)

inductive Cut (V : KView) where
  | entry
  | loop (σm : RState) (xm : KImg V) (φm : Nat) (us : List Handle) (lw : List (BitVec 64))

def cuts (x : KArgs T.V PLvA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T.V) where
  lab | .entry => "ib_param_levels" | .loop .. => "ib_param_levels__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paramLevelsG T nd).args x s ∧ (paramLevelsG T nd).acc x s
    | .loop σm xm φm us lw => fun s =>
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbp = t.regs.rbp ∧ s.df = false ∧ Kept t s ∧
        t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
        s.regs.rbx.toBitVec = x.a.L ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 x.a.lps.length ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 us.length ∧ us.length ≤ x.a.lps.length ∧ x.a.lps.length < 2 ^ 32 ∧
        s.regs.rsp.toBitVec.toNat + bufOf x.a.lps.length + 24 = t.regs.rsp.toBitVec.toNat ∧
        x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
        KAcc T.V x.S x.B x.x ∧ ROAcc x.a.R ∧ InRO x.a.R x.a.L lw ∧ LpsAt x.a.lps lw ∧ x.φ ≤ fuelTop ∧
        (@paramLevels.goF2 RState T.I x.a.lps) x.σ = (@restRun RState T.I (x.a.lps.drop us.length) us) σm ∧
        KRep T.V x.fe xm σm ∧ KGeom T.V x.x xm ∧ x.σ.store.Ext σm.store ∧ φm ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σm.store x.x.img xm.img ∧
        (∀ h ∈ us, LiveL σm.store h) ∧ (∀ n ∈ x.a.lps, LiveNm x.σ.store n)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ ROCells x.a.R ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .loop _ xm φm us lw => fun s => SepProp.Satisfies (
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        IbList s.regs.rsp.toBitVec (u32s us) ∗
        memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * us.length)) (bufOf x.a.lps.length - 4 * us.length) ∗
        (s.regs.rbx.toBitVec ↦₆₄ᵣ* lw) ∗
        ((KCells T.V x.S x.B xm ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φm) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ ROCells x.a.R ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ _ us _ => fun _ => x.a.lps.length - us.length

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hnd : 24 ≤ nd) (x : KArgs T.V PLvA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts T nd x R ra t).Region ((paramLevelsG T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hlps, hnm⟩, hrep, hφn, hφt, hlim, hneed⟩,
    ⟨hacc, hroa, harea⟩⟩ := hpre
  obtain ⟨lw, hin, hlw⟩ := hlps
  obtain ⟨hlwl, hk0, hkj⟩ := hlw
  obtain ⟨w0, lw', rfl⟩ : ∃ w0 lw', lw = w0 :: lw' := by
    cases lw with
    | nil => simp only [List.length_nil] at hlwl; omega
    | cons w0 lw' => exact ⟨w0, lw', rfl⟩
  have hrd : RdOK s.regs.rdi.toBitVec (8 * (w0 :: lw').length) := by rw [hdi]; exact InRO.rdok hin hroa
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by
    have : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
    omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hro := ro_take hin
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ w0) ∗
      ((s.regs.rdi.toBitVec + 8#64) ↦₆₄ᵣ* lw') ∗
      ((KCells T.V x.S x.B x.x ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
        ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗ ROCells x.a.R ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R))
    (entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left hro))))) ?_) ?_
  · rw [frame3 h24, pointsToWords64RO_cons, ← hdi, ← h14]
    xent
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end T.V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end T.V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  · rename_i _ hr1 hr2 _
    have hk32 : x.a.lps.length < 2 ^ 32 := by
      have := (BitVec.setWidth 32 w0).isLt
      have e : (u32At (w0 :: lw') 0) = BitVec.setWidth 32 w0 := rfl
      rw [e] at hk0; omega
    have hW : BitVec.setWidth 64 (BitVec.setWidth 32 w0) = BitVec.ofNat 64 x.a.lps.length := by
      have e : (u32At (w0 :: lw') 0) = BitVec.setWidth 32 w0 := rfl
      rw [e] at hk0
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, hk0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hrcx : (BitVec.setWidth 64 (BitVec.setWidth 32 w0) * 4#64 + 15#64 &&& 18446744073709551600#64) =
        BitVec.ofNat 64 (bufOf x.a.lps.length) := by
      apply BitVec.eq_of_toNat_eq
      rw [and_m16_toNat', hW]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, bufOf]
      omega
    have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [hrcx] at hr2
    have hg1 : x.lim.toNat ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hr1; exact hr1
    have hg2 : bufOf x.a.lps.length ≤ (s.regs.rsp.toBitVec - 24#64).toNat - x.lim.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hr2
      have hb : (BitVec.ofNat 64 (bufOf x.a.lps.length)).toNat = bufOf x.a.lps.length := by
        rw [BitVec.toNat_ofNat]; unfold bufOf; omega
      rw [hb, BitVec.toNat_sub] at hr2
      have := x.lim.isLt
      omega
    have hSP : (s.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (bufOf x.a.lps.length)).toNat =
        s.regs.rsp.toBitVec.toNat - 24 - bufOf x.a.lps.length := by
      have hb : (BitVec.ofNat 64 (bufOf x.a.lps.length)).toNat = bufOf x.a.lps.length := by
        rw [BitVec.toNat_ofNat]; unfold bufOf; omega
      rw [BitVec.toNat_sub, hb, hr24]; omega
    have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
    have hlo : x.lo.toNat + bufOf x.a.lps.length ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by
      unfold cStackSlack at hlim; omega
    xcut (.loop x.σ x.x x.φ [] (w0 :: lw'))
    · rw [hrcx, hW]
      refine ⟨hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsaved.2.1, hdf, hkept, ?_, ?_, hdi, rfl, rfl, Nat.zero_le _,
        hk32, ?_, ?_, ?_, hlim, ?_, hacc, hroa, hin, ⟨hlwl, hk0, hkj⟩, hφt, ?_, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
        Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, by simp, hnm⟩
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · rw [hSP, ← hsp']; unfold bufOf at hg2 ⊢; omega
      · rw [hSP]; omega
      · rw [← hsp']; exact hal
      · rw [← hsp']; exact harea
      · rw [List.length_nil, List.drop_zero, @restRun_start RState T.I]
    · rw [hrcx, ← hsp', ← hsaved.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
      rw [memRegion_split_below (n := bufOf x.a.lps.length) hlo, h14] at hm
      rw [pointsToWords64RO_cons, hSP, ← hr24]
      simp only [u32s, List.map_nil, IbList, pointsToWords32_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero,
        BitVec.add_zero, emp_sepConj]
      xsep hm
    · simp only [List.length_nil, Nat.sub_zero]; omega

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (ndp ndl : Nat) (hp : ndp + 8 ≤ cStackSlack)
    (hl : ndl + 8 ≤ cStackSlack)
    (hlp : (mkLParamK T ndp).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hll : (mkLListK T ndl).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (x : KArgs T.V PLvA) (R : SepProp) (ra : Int64) (t : MachineData)
    (σm : RState) (xm : KImg T.V) (φm : Nat) (us : List Handle) (lw : List (BitVec 64)) :
    (cuts T nd x R ra t).Region ((paramLevelsG T nd).Outcome 0 x R ra t) (.loop σm xm φm us lw) := by
  xenter hk
  obtain ⟨h14, h15, hbp, hdf, hkept, hS, hB, hbx, h12, h13, hus, hk32, hsp, hlimsp, hal, hlim, harea, hacc, hroa,
    hin, hlw, hφt, hrun, hrep, hgeo, hext, hφm, hext_pk, hlive, hnm⟩ := hpre
  have hm13 : s.regs.r13.toBitVec.toNat = us.length := by
    rw [h13, BitVec.toNat_ofNat]; omega
  have hlwl : lw.length = (x.a.lps.length + 2) / 2 := hlw.1
  have hbuf := bufOf_ge x.a.lps.length
  have hbm := bufOf_mod x.a.lps.length
  have htl := t.regs.rsp.toBitVec.isLt
  have hneedp : x.lo.toNat + ndp + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hneedl : x.lo.toNat + ndl + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := t.regs.rsp.toBitVec.toNat - s.regs.rsp.toBitVec.toNat + 8) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - s.regs.rsp.toBitVec.toNat + 8) =
      s.regs.rsp.toBitVec - 8#64 by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  xrun hk
  ·
    rename_i hne
    have hlt : us.length < x.a.lps.length := by
      have hne' : s.regs.r13.toBitVec ≠ s.regs.r12.toBitVec := by simpa using hne
      rw [h13, h12] at hne'
      rcases Nat.lt_or_ge us.length x.a.lps.length with h | h
      · exact h
      · exact absurd (by rw [show us.length = x.a.lps.length by omega]) hne'
    have hrdL : RdOK s.regs.rbx.toBitVec (8 * lw.length) := by rw [hbx]; exact InRO.rdok hin hroa
    have hacc1 : RdOK (s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64 + 4#64) 4 := by
      refine hrdL.within ?_
      rw [show s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64 + 4#64 - s.regs.rbx.toBitVec =
        s.regs.r13.toBitVec * 4#64 + 4#64 by bv_omega]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hm13]
      omega
    have hm4 : (s.regs.r13.toBitVec * 4#64).toNat = 4 * us.length := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hm13]; omega
    have haddr : s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * us.length) =
        s.regs.rsp.toBitVec + s.regs.r13.toBitVec * 4#64 := by
      congr 1; apply BitVec.eq_of_toNat_eq; rw [hm4, BitVec.toNat_ofNat]; omega
    have hwr1 : WrOK (s.regs.rsp.toBitVec + s.regs.r13.toBitVec * 4#64) 4 := by
      refine harea.2.2.within ?_
      rw [BitVec.toNat_sub, BitVec.toNat_add, hm4]
      have := x.lo.isLt; have := harea.1
      omega
    have hv : (BitVec.setWidth 64 (BitVec.setWidth 32
        (lw.getD ((BitVec.toNat (s.regs.r13.toBitVec * 4#64) + 4) / 8) 0#64 >>>
          (8 * ((BitVec.toNat (s.regs.r13.toBitVec * 4#64) + 4) % 8))))).toNat = x.a.lps[us.length] := by
      rw [BitVec.toNat_setWidth, hm4, ← hlw.2.2 us.length hlt]
      have e : u32At lw (us.length + 1) = BitVec.setWidth 32
          (lw.getD ((4 * us.length + 4) / 8) 0#64 >>> (8 * ((4 * us.length + 4) % 8))) := by
        unfold u32At
        split
        · rw [show (4 * us.length + 4) / 8 = (us.length + 1) / 2 by omega,
            show 8 * ((4 * us.length + 4) % 8) = 0 by omega, BitVec.ushiftRight_zero]
        · rw [show (4 * us.length + 4) / 8 = (us.length + 1) / 2 by omega,
            show 8 * ((4 * us.length + 4) % 8) = 32 by omega]
      rw [← e]; exact Nat.mod_eq_of_lt (by have := (u32At lw (us.length + 1)).isLt; omega)
    have hsz : bufOf x.a.lps.length - 4 * us.length = 4 + (bufOf x.a.lps.length - 4 * us.length - 4) := by omega
    xrun hk
    xcallK hlp with (@KArgs.mk T.V N1 x.S x.B x.fe xm σm φm x.e x.lo x.lim ⟨x.a.lps[us.length]'hlt⟩)
      (frame := F1)
    case hmem =>
      rw [haddr, hsz, memRegion_split _ 4 _ (by omega)]
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact (congrArg (·.toBitVec) h14).trans hS
    case h15 => exact (congrArg (·.toBitVec) h15).trans hB
    case hregs => exact ⟨hv, LiveNm.ext hext (hnm _ (List.getElem_mem _))⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφm hφt
    case htop => exact Nat.le_trans hφm hφt
    case hlo => exact hlim
    case hneed => exact hneedp
    case hacc => exact hacc.of_geom hgeo
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      obtain ⟨hrax, hlv⟩ := hres1
      have hM : (@internLNodeF2 RState T.I (.param (x.a.lps[us.length]'hlt))) σm = .ok (v1, σ1) := hm1
      xrun hk
      xcut (.loop σ1 x1 φ1 (us ++ [v1]) lw)
      · refine ⟨h14, h15, hbp, by first | rfl | exact hdf, hkept, hS, hB, hbx, h12, ?_, ?_, hk32, hsp, hlimsp, hal,
          hlim, harea, hacc, hroa, hin, hlw, hφt, ?_, hrep1, hgeo.trans hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφm, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), ?_, hnm⟩
        · rw [h13, List.length_append, List.length_singleton]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        · simp only [List.length_append, List.length_singleton]; omega
        · rw [hrun, List.length_append, List.length_singleton, List.drop_eq_getElem_cons hlt]
          exact @restRun_step RState T.I _ _ _ _ _ _ hM
        · intro h hh
          rcases List.mem_append.mp hh with h' | h'
          · exact LiveL.ext hext1 (hlive _ h')
          · rw [List.mem_singleton.mp h']; exact hlv
      · have hval : BitVec.ofNat 32 v1 = BitVec.setWidth 32 s1.regs.rax.toBitVec := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, ← hrax]; rfl
        have haddr2 : s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (us.length + 1)) =
            s.regs.rsp.toBitVec + s.regs.r13.toBitVec * 4#64 + 4#64 := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hm4, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have hsz2 : bufOf x.a.lps.length - 4 * (us.length + 1) = bufOf x.a.lps.length - 4 * us.length - 4 := by
          omega
        rw [show u32s (us ++ [v1]) = u32s us ++ [BitVec.ofNat 32 v1] by simp [u32s], IbList,
          WordList.words32_append, pointsToWords32_cons, pointsToWords32_nil, List.length_map, List.length_append,
          List.length_singleton, haddr, haddr2, hsz2, hval, sepConj_emp]
        simp only [IbList] at hm
        xsep hm
      · simp only [List.length_append, List.length_singleton]; omega
  ·
    rename_i heq
    have hkm : us.length = x.a.lps.length := by
      rw [h13, h12] at heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hxa : RdOK s.regs.rsp.toBitVec (4 * us.length) := by
      refine RdOK.within_wr harea.2.2 ?_
      rw [BitVec.toNat_sub]; have := x.lo.isLt; have := harea.1; omega
    xcallK hll with (@KArgs.mk T.V PL x.S x.B x.fe xm σm φm x.e x.lo x.lim ⟨s.regs.rsp.toBitVec, us⟩)
      (frame := F2)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact (congrArg (·.toBitVec) h14).trans hS
    case h15 => exact (congrArg (·.toBitVec) h15).trans hB
    case hregs =>
      refine ⟨rfl, ?_, hlive⟩
      show s.regs.r12.toBitVec.toNat = us.length
      rw [h12, BitVec.toNat_ofNat]; omega
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφm hφt
    case htop => exact Nat.le_trans hφm hφt
    case hlo => exact hlim
    case hneed => exact hneedl
    case hacc => exact hacc.of_geom hgeo
    case hxacc => exact hxa
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      have hM : (@paramLevelsMkF2 RState T.I x.a.lps) x.σ = .ok (v2, σ2) := by
        refine @paramLevels_ok RState T.I x.a.lps us x.σ σm σ2 v2 ?_ hm2
        rw [hrun, hkm, List.drop_length]; exact @restRun_nil RState T.I us σm
      xstep 3
      have hC : (s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) =
          BitVec.ofNat 64 (bufOf x.a.lps.length) := by
        apply BitVec.eq_of_toNat_eq
        rw [and_m16_toNat', h12]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, bufOf]
        omega
      have hbk : (BitVec.ofNat 64 (bufOf x.a.lps.length)).toNat = bufOf x.a.lps.length := by
        rw [BitVec.toNat_ofNat]; omega
      have hR0 : t.regs.rsp.toBitVec - 24#64 =
          (s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) + s.regs.rsp.toBitVec := by
        rw [hC]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hR1 : t.regs.rsp.toBitVec - 16#64 =
          (s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) + s.regs.rsp.toBitVec + 8#64 := by
        rw [hC]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hR2 : t.regs.rsp.toBitVec - 8#64 =
          (s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) + s.regs.rsp.toBitVec + 16#64 := by
        rw [hC]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hR3 : t.regs.rsp.toBitVec =
          (s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) + s.regs.rsp.toBitVec + 24#64 := by
        rw [hC]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h24t : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by omega
      have hr24t : (t.regs.rsp.toBitVec - 24#64).toNat = t.regs.rsp.toBitVec.toNat - 24 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hlo2 : x.lo.toNat + bufOf x.a.lps.length ≤ (t.regs.rsp.toBitVec - 24#64).toNat := by omega
      have hSP' : t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (bufOf x.a.lps.length) = s.regs.rsp.toBitVec := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hbk, hr24t]; omega
      have hsz3 : (t.regs.rsp.toBitVec - 24#64).toNat - bufOf x.a.lps.length - x.lo.toNat =
          s.regs.rsp.toBitVec.toNat - x.lo.toNat := by omega
      have hreg : memRegion s.regs.rsp.toBitVec (bufOf x.a.lps.length) =
          memRegion s.regs.rsp.toBitVec (4 * us.length) ∗
            memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * us.length))
              (bufOf x.a.lps.length - 4 * us.length) := by
        rw [← memRegion_split _ _ _ (by omega)]; congr 1; omega
      have e1 : IbList s.regs.rsp.toBitVec (u32s us) ⊢ memRegion s.regs.rsp.toBitVec (4 * us.length) := by
        have := ibList_region s.regs.rsp.toBitVec (u32s us) (by simp only [List.length_map]; omega)
        simpa only [List.length_map] using this
      have e2 : ∀ Q : SepProp, (s.regs.rbx.toBitVec ↦₆₄ᵣ* lw) ∗ (ROCells x.a.R ∗ Q) ⊢ ROCells x.a.R ∗ Q := by
        intro Q
        rw [← sepConj_assoc, sepConj_comm (s.regs.rbx.toBitVec ↦₆₄ᵣ* lw) (ROCells x.a.R)]
        exact sepConj_mono_left (ro_give (by rw [hbx]; exact hin))
      refine wpS_ent (P' :=
          (((s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) + s.regs.rsp.toBitVec) ↦₆₄
            t.regs.r13.toBitVec) ∗
          (((s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) + s.regs.rsp.toBitVec + 8#64) ↦₆₄
            t.regs.r12.toBitVec) ∗
          (((s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) + s.regs.rsp.toBitVec + 16#64) ↦₆₄
            t.regs.rbx.toBitVec) ∗
          (((s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) + s.regs.rsp.toBitVec + 24#64) ↦₆₄
            ra.toBitVec) ∗
          ((KCells T.V x.S x.B x2 ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ2) ∗
            ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ ROCells x.a.R ∗
            memRegion x.lo (((s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) +
              s.regs.rsp.toBitVec).toNat - x.lo.toNat)) ∗ R))
        (entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono e1 (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (e2 R)))))))))) ?_) ?_
      · rw [← hR3, ← hR2, ← hR1, ← hR0, memRegion_split_below (n := bufOf x.a.lps.length) hlo2, hSP', hsz3, hreg]
        xent
      obtain ⟨hsr, -⟩ := harea.guard (slack := 24) h24t
      rw [hR0] at hsr
      have a0 : RdOK ((s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) + s.regs.rsp.toBitVec) 8 := by
        have := hsr.sub 0 8 (by omega); rwa [BitVec.add_zero] at this
      have a1 := hsr.sub 8 8 (by omega)
      have a2 := hsr.sub 16 8 (by omega)
      have a3 := hsr.sub 24 8 (by omega)
      xrun hk
      xend
      refine ConLecheX86.F2.Prove.F7.rmC.out_ret T.V v2 σ2 x2 φ2 ?_ rfl ⟨rfl, hbp, rfl, rfl, h14, h15⟩ hkept
        ⟨hM, hres2, hrep2, hgeo.trans hgeo2, hext.trans hext2, Nat.le_trans hφ2 hφm, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk)⟩ ?_
      · rw [hR3]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V x.S x.B x2 ∗ KnotWords x.S x.lim φ2 x.e ∗
          ROCells x.a.R ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
        rw [frame3 h24t, hR0, hR1, hR2, hR3]
        simp only [KnotWords, LimitCell, FuelCell, TowerCell]
        xsep hm

end Regions

/-- **`ib_param_levels` meets `paramLevelsG T nd`**, at every placement `k` of the
pinned text, for every tier `T` and every stack need `nd ≥ 24` (the three pushes), when the code at `st_mk_lparam`
and `st_mk_llist` meets its contract at a need `c` with `c + 64 ≤ cStackSlack` (they run below the buffer, which the
code tests against the limit word). The statement of `Stated.ib_param_levels_meets`. -/
theorem ib_param_levels_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_param_levels k)
    (c nd : Nat) (hnd : 24 ≤ nd) (hc : c + 64 ≤ cStackSlack)
    (hlp : (mkLParamK T c).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hll : (mkLListK T c).Meets 0 (Kraken.Labels.label! "st_mk_llist")) :
    (paramLevelsG T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels") := by
  have hk' : XInfixAt code k := ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode.code_eq_text ▸ hk
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [paramLevelsG, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero, memRegion_zero,
    emp_sepConj] at hmem
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T nd hk' hnd x R ra t
      | .loop σm xm φm us lw =>
        r_loop T nd hk' c c (by omega) (by omega) hlp hll x R ra t σm xm φm us lw)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
