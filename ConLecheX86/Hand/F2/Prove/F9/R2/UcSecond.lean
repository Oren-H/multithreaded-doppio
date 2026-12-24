import ConLecheX86.F2.Prove.F9.UcCuts
import ConLecheX86.Prove.F9.UcFacts
import ConLecheX86.Prove.F9.UcShape
import ConLecheX86.F2.Prove.F9.UcShape
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.F2.Prove.F9.UcCall
import ConLecheX86.F2.Prove.F9.UcOut
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (tag8 tag11 tag_eq)

namespace ConLecheX86.F2.Prove.F9.Uc.R2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

/-- The caller's frame around a call of `uc_go` from a cut with ONE word pushed (`s` = the state at the cut,
`s.rsp = t.rsp - 8`): the return cell above the frame and the pushed `rbp`. -/
def Fcut (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbp.toBitVec) ∗ R

theorem anyAbsC {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem anyFcut {R : SepProp} {ra : Int64} {t s : MachineData} {m : Mem 64}
    (hm : m ⊨ anyHeap ∗ Fcut R ra t s) :
    m ⊨ anyHeap ∗ R := by
  simp only [Fcut] at hm; exact anyAbsC (anyAbsC hm)

/-- The area a callee left still keeps what the post asks. -/
theorem aokTrans {ans : Handle → Option Bool} {x : UArgs} {aws aws' : List (BitVec 64)} (hok : AOK ans x aws)
    (hl : aws'.length = aWords) (hm : MemoOK (UcP ans) ucKind x.gen aws') (hs : StampsLe x.gen aws')
    (hlive : ∀ k, k < 16 → k ≠ ucKind → LiveFrom k x.gen aws x.gen aws') : AOK ans x aws' :=
  ⟨hl, hm, hs, fun k hk hne => (hok.2.2.2 k hk hne).trans (hlive k hk hne)⟩

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_prj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k) (ans : Handle → Option Bool) (x : UArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) (aws : List (BitVec 64))
    :
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) (.prj v aws) := by
  xenter hk
  obtain ⟨⟨hrs, hbx1, h121, h131, h141, h151, hbp, hdf, hkept⟩, hent, hv, h11, haok⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h13, hdi, hmd, hwf, har, ⟨v', hv'⟩, hspec, hal, hmo, hst, hlo, hA⟩,
    ⟨hrB, hrL, hrG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h13s : s.regs.r13.toBitVec.toNat = x.md := by rw [h131]; exact h13
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h141]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h151]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.A + 5242880#64 := by rw [hbx1]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo16 : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hrs.symm
  have hW : WrOK s.regs.rsp.toBitVec 16 := by
    have := (StackArea.guard (slack := 8) hsa (by lia)).2
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec by rw [hrs]] at this
    exact this
  have hrdS : RdOK s.regs.rsp.toBitVec 8 := RdOK.within_wr hW (by simp)
  have hlive := rd_live2 hwf har hv
  have hh : s.regs.rbp.toBitVec.toNat + 2 < x.us.length := by simp only [Handle] at *; lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hmdw : BitVec.setWidth 32 s.regs.r13.toBitVec = BitVec.ofNat 32 x.md := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, h13s, BitVec.toNat_ofNat]
  obtain ⟨sn, i, e, rfl⟩ := tag11 h11
  obtain ⟨hsnr, hsnlt⟩ := projName_rd hwf.toWF har hv
  have hmem1 : ∀ m : DataMem, m ⊨ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
      (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* aws) ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R → m ⊨ Mem1 x R ra t aws := by
    intro m hm
    simp only [Mem1, UcCells]
    rw [e3, e0, ← h14s, ← h15s]
    xsep hm
  simp only [Mem1, UcCells]
  rw [e3, e0, ← h14s, ← h15s]
  rw [← h14s] at hrL hrG
  rw [← h15s] at hrB
  xrun hk
  · have hne32 : (x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32 ==
        BitVec.setWidth 32 s.regs.r13.toBitVec) = false := by assumption
    rw [hbp, hsnr, hmdw] at hne32
    have hne : sn ≠ x.md := by
      intro he; rw [he] at hne32; simp at hne32
    xcut (.second (.e (.proj sn i e)) aws)
    · exact ⟨⟨hrs, hbx1, h121, h131, h141, h151, hbp, hdf, hkept⟩, hent, hv, trivial,
        step_proj_ne hspec hv hne, haok⟩
    · exact hmem1 m hm
  · have heq32 : x.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32 =
        BitVec.setWidth 32 s.regs.r13.toBitVec := by assumption
    rw [hbp, hsnr, hmdw] at heq32
    have heq : sn = x.md := by
      have hq := congrArg BitVec.toNat heq32
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hq
      simp only [Handle] at hsnlt hh32 ⊢
      lia
    xend
    exact uc_ret1 (aws := aws) (b := false) (by lia)
      (by show s.regs.rsp.toBitVec + 16#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
      ⟨hbx1, rfl, h121, h131, h141, h151⟩ hkept haok (step_proj_eq hspec hv heq) rfl (hmem1 m hm)

set_option maxHeartbeats 1000000 in
theorem r_second {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k) (ans : Handle → Option Bool) (x : UArgs)
    (hc : (ucGoBelow ans x.h).Meets 0 (Kraken.Labels.label! "uc_go")) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : Node) (aws : List (BitVec 64)) :
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) (.second v aws) := by
  xenter hk
  obtain ⟨⟨hrs, hbx1, h121, h131, h141, h151, hbp, hdf, hkept⟩, hent, hv, hcp, hans2, haok⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h13, hdi, hmd, hwf, har, ⟨v', hv'⟩, hspec, hal, hmo, hst, hlo, hA⟩,
    ⟨hrB, hrL, hrG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h13s : s.regs.r13.toBitVec.toNat = x.md := by rw [h131]; exact h13
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h141]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h151]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.A + 5242880#64 := by rw [hbx1]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo16 : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := rd_live2 hwf har hv
  have hw3 := compound2_words hcp
  have hu := compound2_units hcp
  have hh : s.regs.rbp.toBitVec.toNat + 3 < x.us.length := by simp only [Handle] at *; lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hrB0 := hrB
  have hrL0 := hrL
  have hrG0 := hrG
  simp only [Mem1, UcCells]
  rw [e3, e0, ← h14s, ← h15s]
  rw [← h14s] at hrL hrG
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 16) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 by
      rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hW : WrOK s.regs.rsp.toBitVec 16 := by
    have := (StackArea.guard (slack := 8) hsa (by lia)).2
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec by rw [hrs]] at this
    exact this
  have hrdS : RdOK s.regs.rsp.toBitVec 8 := RdOK.within_wr hW (by simp)
  have hrdT : BitVec.setWidth 8 (x.us.getD s.regs.rbp.toBitVec.toNat 0#32) = BitVec.ofNat 8 (tagOf v) := by
    rw [hbp]; exact rd_tag2 har hv
  have htk' : ∀ k, k < 256 → BitVec.setWidth 8 (x.us.getD s.regs.rbp.toBitVec.toNat 0#32) = BitVec.ofNat 8 k →
      tagOf v = k :=
    fun k hk h => tag_eq (hrdT.symm.trans h) hk
  have htn' : ∀ k, k < 256 → (BitVec.setWidth 8 (x.us.getD s.regs.rbp.toBitVec.toNat 0#32) == BitVec.ofNat 8 k) =
      false → tagOf v ≠ k := by
    intro k hk h e; rw [hrdT, e] at h; simp at h
  have hmem1 : ∀ (aws' : List (BitVec 64)) m, m ⊨ UcCells x aws' s.regs.rsp.toBitVec ∗ Fcut R ra t s →
      m ⊨ Mem1 x R ra t aws' := by
    intro aws' m hm
    simp only [Mem1, UcCells, Fcut] at hm ⊢
    rw [e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 → s2.regs.r14 = s.regs.r14 →
      s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp → s2.df = false → Kept t s2 → Fr1 x t s2 := by
    intro s2 h1 h2 h2b h3 h4 h5 h6 h7 h8
    exact ⟨by rw [h1, hrs], h2.trans hbx1, h2b.trans h121, h3.trans h131, h4.trans h141, h5.trans h151,
      by rw [h6]; exact hbp, h7, h8⟩
  xrun hk
  obtain ⟨hk2r, hk2lt⟩ := kid2_rd hwf.toWF har hv hcp
  have hkv := kid2_nodeE hwf.toWF hv hcp.compound
  rw [hbp, hk2r]
  refine wpS_callUc (y := { x with h := kid2 v }) (aws := aws) (F := Fcut R ra t s) (by xtgt) hc ?_ h14s h15s
    hbxs h13s ?_ hmd hwf har hkv hspec haok.1 haok.2.1 haok.2.2.1 hlo hA hk2lt hrB0 hrL0 hrG0 hwA hneed harea
    hal0 hdf ?_ ?_
  · simp only [UcCells, Fcut]
    rw [← h14s, ← h15s]
    xent
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid2 v))).toNat = kid2 v
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [Handle] at hk2lt hh32 ⊢; lia
  · intro s2 b aws' hb hrax2 hl' hm' hs' hlive'
    have haok' := aokTrans haok hl' hm' hs' hlive'
    simp only [UcCells, Fcut]
    rw [← h14s, ← h15s]
    cases b
    · have hr0 : s2.regs.rax.toBitVec = 0#64 := hrax2
      have hans : ans x.h = some false := by
        rw [hans2]; exact rest2_false (show ans (kid2 v) = some false from hb)
      xrun hk
      all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr0] at h; exact absurd h (by decide))
      xend
      exact uc_ret1 (aws := aws') (b := false) (by lia)
        (by show s.regs.rsp.toBitVec + 16#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl
        ⟨hbx1, rfl, h121, h131, h141, h151⟩ hkept haok' hans hr0
        (hmem1 aws' m (by simp only [UcCells, Fcut]; rw [← h14s, ← h15s]; xsep hm))
    · have hr1 : s2.regs.rax.toBitVec = 1#64 := hrax2
      xstep 4
      all_goals try (exfalso; have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                     rw [hr1] at h; exact absurd h (by decide))
      · have h8 := htn' 8 (by decide) (by assumption)
        have hlet : isLet v = false := by rw [isLet_eq]; simp [h8]
        xcut (.mark v aws')
        · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, ?_, haok'⟩
          rw [hans2, rest2_eq, show ans (kid2 v) = some true from hb, andA_true, hlet]; rfl
        · exact hmem1 aws' m (by simp only [UcCells, Fcut]; rw [← h14s, ← h15s]; xsep hm)
      · have h8 := htk' 8 (by decide) (by assumption)
        have hlet : isLet v = true := by rw [isLet_eq, h8]; rfl
        have hw4 := let_words hlet
        have hh3 : s.regs.rbp.toBitVec.toNat + 6 < x.us.length := by simp only [Handle] at *; lia
        obtain ⟨hk3r, hk3lt⟩ := kid3_rd hwf.toWF har hv hlet
        have hkv3 := kid3_nodeE hwf.toWF hv hlet
        xrun hk
        rw [hbp, hk3r]
        refine wpS_callUc (y := { x with h := kid3 v }) (aws := aws') (F := Fcut R ra t s) (by xtgt) hc ?_ h14s
          h15s hbxs h13s ?_ hmd hwf har hkv3 hspec hl' hm' hs' hlo hA hk3lt hrB0 hrL0 hrG0 hwA hneed harea
          hal0 rfl ?_ ?_
        · simp only [UcCells, Fcut]
          rw [← h14s, ← h15s]
          xent
        · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid3 v))).toNat = kid3 v
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          simp only [Handle] at hk3lt hh32 ⊢; lia
        · intro s3 b2 aws'' hb2 hrax3 hl'' hm'' hs'' hlive''
          have haok'' := aokTrans haok' hl'' hm'' hs'' hlive''
          simp only [UcCells, Fcut]
          rw [← h14s, ← h15s]
          cases b2
          · have hr0 : s3.regs.rax.toBitVec = 0#64 := hrax3
            have hans : ans x.h = some false := by
              rw [hans2, rest2_eq, show ans (kid2 v) = some true from hb, andA_true, hlet]
              exact hb2
            xrun hk
            all_goals try (exfalso; have h : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by
                             assumption
                           rw [hr0] at h; exact absurd h (by decide))
            xend
            exact uc_ret1 (aws := aws'') (b := false) (by lia)
              (by show s.regs.rsp.toBitVec + 16#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl
              ⟨hbx1, rfl, h121, h131, h141, h151⟩ hkept haok'' hans hr0
              (hmem1 aws'' m (by simp only [UcCells, Fcut]; rw [← h14s, ← h15s]; xsep hm))
          · have hr1 : s3.regs.rax.toBitVec = 1#64 := hrax3
            xrun hk
            all_goals try (exfalso; have h : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
                           rw [hr1] at h; exact absurd h (by decide))
            xcut (.mark v aws'')
            · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, ?_, haok''⟩
              rw [hans2, rest2_eq, show ans (kid2 v) = some true from hb, andA_true, hlet]
              exact hb2
            · exact hmem1 aws'' m (by simp only [UcCells, Fcut]; rw [← h14s, ← h15s]; xsep hm)
        · intro ra' a' s' hg hm'
          exact Runs.done (Or.inl (Or.inr
            ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 h141 h151 hkept, hg.2⟩, anyFcut hm'⟩))
  · intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (Or.inr
      ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 h141 h151 hkept, hg.2⟩, anyFcut hm'⟩))

end ConLecheX86.F2.Prove.F9.Uc.R2
