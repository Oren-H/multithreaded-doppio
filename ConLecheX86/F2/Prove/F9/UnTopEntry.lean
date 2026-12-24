import ConLecheX86.F2.Prove.F9.UnTopC
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.Hand.F2.Prove.F9.R2.UcTopEntry
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Env
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.Uc.CrForm
open ConLecheX86.F2.Prove.F9.UwCode
open ConLecheX86.Prove.Kit
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)

namespace ConLecheX86.F2.Prove.F9.Un.Top
open ConLecheX86.F2.Prove.F9.Uc (TopArgs TopAcc ucTopC ucExit)
open ConLecheX86.F2.Prove.F9.Uc.Top (areaTop5 anyAbs wpS_open1 litOk_eq ucExit_strOk)
open ConLecheX86.F2.Prove.F9.Uc.R2.Top.UcTopEntry (wpS_weak cells4 kept_mk litArgsT split24)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code_top k) (hL : (ConLecheX86.F2.Prove.F7.LitC.litOkX 2).Meets 16 (Kraken.Labels.label! "lit_ok")) (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (ucTopN.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hent⟩ := hpre
  obtain ⟨⟨hargsT, hno, -⟩, ⟨haccT, -⟩, hal16, hretT⟩ := id hent
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hargs0 := hargsT
  have hacc0 := haccT
  simp only [TopArgs] at hargs0
  simp only [TopAcc] at hacc0
  obtain ⟨h14, h15, hdi, himg, henv, hnode, hhn, hhw, hhs, hsl, halen, hstm, hlim, hrsp96, hA, hfu⟩ := hargs0
  obtain ⟨hsB, hsE, hsH, hs56, hs532, hs928, hsA, hsa⟩ := hacc0
  have h32 : @LT.lt Nat _ x.h (2 ^ 32) := by
    obtain ⟨v, hv⟩ := hnode
    obtain ⟨ent, hent', -⟩ := node?_eq_some hv
    exact Nat.lt_of_lt_of_le (lt_top_of_nodes himg.wf hent') (Nat.le_trans himg.wf.top_le himg.wf.cap_le)
  have hdi32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
    rw [hregs, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi, Nat.mod_eq_of_lt h32,
      Nat.mod_eq_of_lt (by lia)]
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hregs]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hregs]; exact h15
  have hspb : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hsa' : StackArea x.lo s.regs.rsp.toBitVec := by rw [hspb]; exact hsa
  have hrsp96' : x.lo.toNat + 96 ≤ s.regs.rsp.toBitVec.toNat := by rw [hspb]; exact hrsp96
  have hwr : ∀ n : Nat, n ≤ 96 → WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 n) 8 := by
    intro n hn
    refine hsa'.2.2.within ?_
    have h1 := s.regs.rsp.toBitVec.isLt
    have h2 := x.lo.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr 8 (by lia)
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr 16 (by lia)
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr 24 (by lia)
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr 32 (by lia)
  have hw40 : WrOK (s.regs.rsp.toBitVec - 40#64) 8 := hwr 40 (by lia)
  have hS4096 : WrOK s.regs.r14.toBitVec 4096 := by rw [h14s]; exact hsB.state
  have h14r : s.regs.r14 = t.regs.r14 := by rw [hregs]
  have h15r : s.regs.r15 = t.regs.r15 := by rw [hregs]
  have hlo40 : x.lo.toNat + 24 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have hw40' : WrOK (s.regs.rsp.toBitVec - 40#64) 4 := by have h := hw40.sub 0 4 (by decide); simpa using h
  have hdw : BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.ofNat 32 x.h := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hregs, hdi, BitVec.toNat_ofNat]
  refine wpS_label ?_
  xstep 1
  refine Wn.wpS_entsZero (S := x.S) (c := x.nst) (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (TopCells x.toCArgs x.gen x.aws x.f t.regs.rsp.toBitVec ∗ R)) h14s hsB.state (Entails.of_eq ?_) ?_
  · show (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((TopCells x.toCArgs x.gen x.aws x.f t.regs.rsp.toBitVec ∗ NumCells x.S x.nst) ∗ R) = _
    ac_rfl
  have hc0 : NumOK (Wn.setEnts x.nst 0#32) := Wn.setEnts_ok hno _
  generalize Wn.setEnts x.nst 0#32 = c at hc0 ⊢
  have hout := umem_out x (NumCells x.S c) R ra t
  refine wpS_weak (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (TopCells x.toCArgs x.gen x.aws x.f t.regs.rsp.toBitVec ∗ (NumCells x.S c ∗ R))) (Entails.of_eq (by ac_rfl)) ?_
  generalize hR' : NumCells x.S c ∗ R = R' at hout ⊢
  have hdrop : ∀ {m : Mem 64}, m ⊨ anyHeap ∗ R' → m ⊨ anyHeap ∗ R := fun h => by rw [← hR'] at h; exact anyAbs h
  simp only [TopCells, F2.Prove.F9.Cr.TopCells, EnvCells]
  rw [areaTop5 x.lo t.regs.rsp.toBitVec (by lia), show memRegion (t.regs.rsp.toBitVec - 40#64) 8 = _ from memRegion_split (t.regs.rsp.toBitVec - 40#64) 4 4 (by decide)]
  rw [← h14s, ← h15s, ← hsp]
  xrun hk
  xcallHe hL with (litArgsT x.toCArgs) (frame := F1)
  case hd => lia
  case hal =>
    show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
    have h1 := s.regs.rsp.toBitVec.isLt
    have h2 : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hspb]; exact hal16
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  case hdf => exact hdf
  case hacc =>
    refine ⟨?_, hsE, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img
      rw [h14s, h15s]; exact hsB
    · show RdOK (s.regs.r14.toBitVec + 8192#64) 16384
      rw [h14s]; have h := hsH; rw [hhn.1] at h; exact h
  case hstk =>
    show StackAt 16 (s.regs.rsp.toBitVec - 40#64 - 8)
    rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact (hsa'.below (n := 48) (by lia)).guard (slack := 16) (by
      have h1 : (s.regs.rsp.toBitVec - BitVec.ofNat 64 48).toNat = s.regs.rsp.toBitVec.toNat - 48 := by
        have := s.regs.rsp.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      lia)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.LitC.litOkX, ConLecheX86.F2.Prove.F7.LitC.Cells, litArgsT, EnvCells, callEntry,
      MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [ConLecheX86.F2.Prove.F7.LitC.words32_eq, split24 (lo := x.lo) (r := s.regs.rsp.toBitVec - 40#64) hlo40]
    xent
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hg, ha⟩ := hends
    have hg' : GiveUpAt t a' s'.noMem := by
      refine GiveUpAt.trans hg (by xn h14r) (by xn h15r) (kept_mk ?_ ?_ ?_ ?_)
      · xn hkept.1
      · xn hkept.2.1
      · xn hkept.2.2.1
      · xn hkept.2.2.2
    repeat (first | exact Runs.done (Or.inl (top_end hg' (Or.inl ha) (hdrop hm'))) | replace hm' := anyAbs hm')
  case hargs =>
    refine ⟨⟨himg, henv, hfu, hhn.1, hhn.2.2⟩, Or.inr (Or.inl rfl), ?_, hhn.2.1⟩
    xnormt
  case hret =>
    intro s2 hres
    have hr : s2.regs.rax.toBitVec = if strLitH x.st x.V x.V.wk then 1#64 else 0#64 := by
      rw [← litOk_eq hhw]; exact hres
    simp only [ConLecheX86.F2.Prove.F7.LitC.litOkX]
    refine wpS_open1 (fun f1 hf1 => ?_)
    have hf1' : f1 ≤ x.f := hf1
    refine wpS_weak (P' := NumCells x.S c ∗ Rest x R ra t f1) ?_ ?_
    ·
      refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _)
        (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _)
          (SepProp.sepConj_mono (SepProp.entails_refl _) (cells4 _ _ _ _ _ _ _ _ _))))) ?_
      rw [← hout, hdw]
      simp only [UMem, TopCells, UFrame, ConLecheX86.F2.Prove.F7.LitC.Cells, litArgsT, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64, h14s, h15s]
      rw [← hspb, ConLecheX86.F2.Prove.F7.LitC.words32_eq,
        split24 (lo := x.lo) (r := s.regs.rsp.toBitVec - 40#64) hlo40]
      rw [show s.regs.rsp.toBitVec - 40#64 + 4#64 = s.regs.rsp.toBitVec - 36#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    cases hb : strLitH x.st x.V x.V.wk
    ·
      rw [hb] at hr
      xrun hk
      all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr] at h; exact absurd h (by decide))
      xcut (.str c f1)
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, kept_mk ?_ ?_ ?_ ?_⟩, hent, hb, hc0, hf1'⟩
        · xnormt; rw [hspb]
        · xnormt; rw [hspb]
        · xnormt; exact hdi32
        · xn h14r
        · xn h15r
        · first | rfl | (xnormt <;> rfl)
        · xn hkept.1
        · xn hkept.2.1
        · xn hkept.2.2.1
        · xn hkept.2.2.2
      · xsep hm
      all_goals first | decide | lia
    ·
      rw [hb] at hr
      xrun hk
      all_goals try (exfalso; rename_i h; rw [hr] at h; first | exact absurd h (by decide) | exact h rfl)
      xcut (.men c f1)
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, kept_mk ?_ ?_ ?_ ?_⟩, hent, ucExit_strOk hb, hc0, hf1'⟩
        · xnormt; rw [hspb]
        · xnormt; rw [hspb]
        · xnormt; exact hdi32
        · xn h14r
        · xn h15r
        · first | rfl | (xnormt <;> rfl)
        · xn hkept.1
        · xn hkept.2.1
        · xn hkept.2.2.1
        · xn hkept.2.2.2
      · xsep hm
      all_goals first | decide | lia

end ConLecheX86.F2.Prove.F9.Un.Top
