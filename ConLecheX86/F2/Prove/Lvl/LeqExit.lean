import ConLecheX86.F2.Prove.Lvl.SubstMC
import ConLecheX86.Prove.Lvl.LeqFacts
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.Lvl.LeqSplit
import ConLecheX86.F2.Prove.Lvl.LeqCode
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.Hand.Prove.Lvl.LeqLlq
import ConLecheX86.Hand.Prove.Lvl.LlqSlot

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel
open ConLecheX86.F2.Prove.Lvl.SubstM (lvlSubstMC)

namespace ConLecheX86.F2.Prove.Lvl.Leq

open ConLecheX86.Prove.Lvl.Leq (msplit toNat_sub_k toNat_add_k)
open ConLecheX86.Hand.Prove.Lvl.LeqLlq
open ConLecheX86.Hand.Prove.Lvl.LlqSlot

variable [XHost]

structure Callees (V : Tables2) : Prop where
  simp : (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify")
  subst : (lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m")
  mkZero : (mkLZeroVC V).Meets 0 (Kraken.Labels.label! "st_mk_lzero")
  mkSucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")
  mkMax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax")
  mkIMax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")

/-- The target of a region of `cuts V n x R ra t` whose cut had the measure `m`. -/
abbrev Tg (V : Tables2) (n : Nat) (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (m : Nat) :
    MachineState → Prop :=
  (cuts V n x R ra t).Tgt ((leqBelow V n).Outcome 0 x R ra t) m

theorem exit_ret {V : Tables2} {n : Nat} {x : LArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (σ' : RState) (img' : StoreImg2) (vi' : V.Img)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : ∃ o, M0 x t = .ok (o, σ') ∧ st.regs.rax.toBitVec.toNat = ocode o ∧
      LPost V t.regs.r14.toBitVec x.σ σ' x.img img' vi')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (leqBelow V n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero]
  have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) hm
  refine Satisfies.mono (sepConj_mono_right ?_) hm'
  refine Entails.trans ?_ (sepConj_mono_right (sepConj_mono_left (Entails.sepExists_right σ'
    (Entails.sepExists_right img' (Entails.sepExists_right vi' (SepProp.pure_intro hφ))))))
  rw [SepProp.emp_sepConj]
  exact Entails.refl _

omit [XHost] in
/-- The slot's offset is a multiple of 32 below `2^24`. -/
theorem slotO_off (t : MachineData) : (slotO t).toNat % 32 = 0 ∧ (slotO t).toNat < 2 ^ 24 := by
  unfold slotO; exact slot_off _

omit [XHost] in
/-- The slot's address is the table's base plus the slot's offset. -/
theorem slotA_split (t : MachineData) : slotA t = llqBase t.regs.r14.toBitVec + slotO t := by
  unfold slotA
  rw [llqBase, BitVec.add_assoc, BitVec.add_comm (slotO t), ← BitVec.add_assoc]

theorem out_runs {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) {n : Nat} {x : LArgs V} {R : SepProp}
    {ra : Int64} {t : MachineData} {σ : RState} {img : StoreImg2} {vi : V.Img} {o : Option Bool}
    {s : MachineData} (m : Nat)
    (hfr : Fr x t s) (hst : St x t σ img vi) (hM : M0 x t = .ok (o, σ))
    (hax : s.regs.rax.toBitVec.toNat = ocode o)
    (hm : s.dmem ⊨ CM x t R ra img vi s.regs.rsp.toBitVec) :
    Runs (Kraken.Labels.label! "lvl_leq_core__out") s (Tg V n x R ra t m) := by
  obtain ⟨hrsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := hfr
  obtain ⟨hpost, hacc⟩ := hst
  have hcs : cSlack = 331776 := rfl
  have hr88 : s.regs.rsp.toBitVec.toNat + 88 < 2 ^ 64 := by
    have h1 := hlim
    rw [hrsp, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hT : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 88 := by
    rw [hrsp, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hq := HasLlq.len hpost.tabs
  have hqrd := HasLlq.rd hpost.tacc
  have hqwr := HasLlq.wr hpost.tacc
  obtain ⟨hO32, hOlt⟩ := slotO_off t
  have hO8 : (slotO t).toNat % 8 = 0 := by lia
  have hOq : (slotO t).toNat / 8 + 4 ≤ (HasLlq.q vi).length := by lia
  have hA := slotA_split t
  have hsW : WrOK (slotA t) 32 := hqwr.within (by rw [hA, bv_add_sub_cancel_left]; lia)
  have hsR : RdOK (slotA t) 32 := RdOK.of_wr hsW
  suffices h : ExitS (fun a s' => Runs a s' (Tg V n x R ra t m)) (Kraken.Labels.label! "lvl_leq_core__out") s
      (SepProp.Satisfies (CM x t R ra img vi s.regs.rsp.toBitVec)) from h s.dmem hm
  simp only [Tg, CM, KM, LCells, HasLlq.cells (V := V)]
  rw [slot_split (llqBase t.regs.r14.toBitVec) (slotO t) (slotA t) _ hA hO8 hOq]
  have hL4 : (slot4 (HasLlq.q vi) ((slotO t).toNat / 8)).length = 4 := rfl
  clear hA
  xrun hk
  xend
  have hA := slotA_split t
  obtain ⟨hdi32, hsi32, hwf0, hls0⟩ := hke
  rw [slot_written] at hm
  have hj4 : (slotO t).toNat / 8 = 4 * ((slotO t).toNat / 32) := by lia
  have hi : (slotO t).toNat / 32 < 2 ^ 19 := by lia
  generalize hL : ([keyW t, t.regs.rdx.toBitVec,
      putW (putW ((HasLlq.q vi).getD ((slotO t).toNat / 8 + 2) 0#64) 0 .W32
        (BitVec.setWidth 32 t.regs.rcx.toBitVec)) 4 .W32 (BitVec.setWidth 32 s.regs.rax.toBitVec),
      (HasLlq.q vi).getD ((slotO t).toNat / 8 + 3) 0#64] : List (BitVec 64)) = L at hm
  have hLl : L.length = 4 := by rw [← hL]; rfl
  have g0 : (join4 (HasLlq.q vi) ((slotO t).toNat / 8) L).getD (4 * ((slotO t).toNat / 32)) 0#64 = keyW t := by
    rw [← hj4, getD_join_at hOq hLl, ← hL]; rfl
  have g1 : (join4 (HasLlq.q vi) ((slotO t).toNat / 8) L).getD (4 * ((slotO t).toNat / 32) + 1) 0#64 =
      t.regs.rdx.toBitVec := by
    rw [← hj4, getD_join_in (k := 1) hOq hLl (by decide), ← hL]; rfl
  have g2 : (join4 (HasLlq.q vi) ((slotO t).toNat / 8) L).getD (4 * ((slotO t).toNat / 32) + 2) 0#64 =
      putW (putW ((HasLlq.q vi).getD ((slotO t).toNat / 8 + 2) 0#64) 0 .W32
        (BitVec.setWidth 32 t.regs.rcx.toBitVec)) 4 .W32 (BitVec.setWidth 32 s.regs.rax.toBitVec) := by
    rw [← hj4, getD_join_in (k := 2) hOq hLl (by decide), ← hL]; rfl
  have e1 : (BitVec.setWidth 32 (keyW t)).toNat = t.regs.rdi.toBitVec.toNat := by
    unfold keyW; rw [key_lo, Nat.mod_eq_of_lt hdi32]
  have e2 : (BitVec.setWidth 32 (keyW t >>> 32)).toNat = t.regs.rsi.toBitVec.toNat := by
    unfold keyW; rw [key_hi, Nat.mod_eq_of_lt hsi32]
  have e3 := putW2_lo ((HasLlq.q vi).getD ((slotO t).toNat / 8 + 2) 0#64) (BitVec.setWidth 32 t.regs.rcx.toBitVec)
    (BitVec.setWidth 32 s.regs.rax.toBitVec)
  have e4 := putW2_hi ((HasLlq.q vi).getD ((slotO t).toNat / 8 + 2) 0#64) (BitVec.setWidth 32 t.regs.rcx.toBitVec)
    (BitVec.setWidth 32 s.regs.rax.toBitVec)
  have hw := HasLlq.write (V := V) (i := (slotO t).toNat / 32) hpost.tabs hi (join4_length hOq hLl)
    (fun k hk => getD_join_out hOq hLl (by lia)) (by
      rw [g0, g1, g2]
      intro _ σ' hst' hls'
      have hrep := HasLlq.replay (V := V) hM hwf0 hls0 hpost.imgOK hpost.ls hst' hls'
      refine ⟨o, ?_, ?_⟩
      · rw [e3, e1, e2, BitVec.toNat_setWidth]
        exact hrep
      · rw [e4, BitVec.toNat_setWidth, hax]
        have : ocode o ≤ 2 := by cases o with | none => decide | some b => cases b <;> decide
        lia)
  refine exit_ret σ img _ ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨_, hM, hax, LPost.with_vi hpost hw (HasLlq.acc_set hpost.tacc)⟩ ?_
  · rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · simp only [LCells, HasLlq.cells_set (V := V)]
    rw [← slot_join (llqBase t.regs.r14.toBitVec) (slotO t) (slotA t) _ _ hA hO8 hOq hLl]
    rw [hrsp, frame88 (by rw [← hrsp]; lia) hr88]
    xsep hm

theorem true_runs {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) {n : Nat} {x : LArgs V} {R : SepProp}
    {ra : Int64} {t : MachineData} {σ : RState} {img : StoreImg2} {vi : V.Img} {s : MachineData} (m : Nat)
    (hfr : Fr x t s) (hst : St x t σ img vi) (hM : M0 x t = .ok (some true, σ))
    (hm : s.dmem ⊨ CM x t R ra img vi s.regs.rsp.toBitVec) :
    Runs (Kraken.Labels.label! "lvl_leq_core__true") s (Tg V n x R ra t m) := by
  have hfr' := hfr
  obtain ⟨hrsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := hfr
  suffices h : ExitS (fun a s' => Runs a s' (Tg V n x R ra t m)) (Kraken.Labels.label! "lvl_leq_core__true") s
      (SepProp.Satisfies (CM x t R ra img vi s.regs.rsp.toBitVec)) from h s.dmem hm
  simp only [CM]
  xrun hk stops ["lvl_leq_core__out"]
  intro m' hm'
  exact out_runs hk m ⟨hrsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ hst hM rfl (by simp only [CM]; xsep hm')

theorem false_runs {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) {n : Nat} {x : LArgs V} {R : SepProp}
    {ra : Int64} {t : MachineData} {σ : RState} {img : StoreImg2} {vi : V.Img} {s : MachineData} (m : Nat)
    (hfr : Fr x t s) (hst : St x t σ img vi) (hM : M0 x t = .ok (some false, σ))
    (hm : s.dmem ⊨ CM x t R ra img vi s.regs.rsp.toBitVec) :
    Runs (Kraken.Labels.label! "lvl_leq_core__false") s (Tg V n x R ra t m) := by
  obtain ⟨hrsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := hfr
  suffices h : ExitS (fun a s' => Runs a s' (Tg V n x R ra t m)) (Kraken.Labels.label! "lvl_leq_core__false") s
      (SepProp.Satisfies (CM x t R ra img vi s.regs.rsp.toBitVec)) from h s.dmem hm
  simp only [CM]
  xrun hk stops ["lvl_leq_core__out"]
  intro m' hm'
  exact out_runs hk m ⟨hrsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ hst hM rfl (by simp only [CM]; xsep hm')

theorem none_runs {k : Nat} {V : Tables2} [HasLlq V] (hk : XInfixAt code k) {n : Nat} {x : LArgs V} {R : SepProp}
    {ra : Int64} {t : MachineData} {σ : RState} {img : StoreImg2} {vi : V.Img} {s : MachineData} (m : Nat)
    (hfr : Fr x t s) (hst : St x t σ img vi) (hM : M0 x t = .ok (none, σ))
    (hm : s.dmem ⊨ CM x t R ra img vi s.regs.rsp.toBitVec) :
    Runs (Kraken.Labels.label! "lvl_leq_core__none") s (Tg V n x R ra t m) := by
  obtain ⟨hrsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ := hfr
  suffices h : ExitS (fun a s' => Runs a s' (Tg V n x R ra t m)) (Kraken.Labels.label! "lvl_leq_core__none") s
      (SepProp.Satisfies (CM x t R ra img vi s.regs.rsp.toBitVec)) from h s.dmem hm
  simp only [CM]
  xrun hk stops ["lvl_leq_core__out"]
  intro m' hm'
  exact out_runs hk m ⟨hrsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr, hke⟩ hst hM rfl (by simp only [CM]; xsep hm')

end ConLecheX86.F2.Prove.Lvl.Leq
