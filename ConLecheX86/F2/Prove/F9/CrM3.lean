import ConLecheX86.F2.Prove.F9.CrMiss
import ConLecheX86.F2.Prove.F9.CrSecond
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.F9.CrCode

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

/-- `r12` ≠ 0 at `baseW`: the overlay is empty. -/
theorem m3_ovl_empty {x : CArgs} {r : BitVec 64} (h12 : r = baseW x.e) (hnz : (r == 0#64) = false)
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e) : x.V.ovl.isEmpty = true := by
  have hl := hrep.ovl_len
  have hn : x.e.n = 0 := by
    rw [h12] at hnz; unfold baseW at hnz
    split at hnz
    · assumption
    · simp at hnz
  cases hV : x.V.ovl with
  | nil => rfl
  | cons _ _ => rw [hV] at hl; simp at hl; lia

/-- `r12` = 0 at `baseW`: the overlay is not empty, so the base test answers no node. -/
theorem m3_nb_r12 {x : CArgs} {r : BitVec 64} (h12 : r = baseW x.e) (hz : r = 0#64)
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e) : NotBase x := by
  show (x.V.ovl.isEmpty && x.st.resBit x.h) = false
  have hl := hrep.ovl_len
  have hn : x.e.n ≠ 0 := by
    intro h0; rw [hz] at h12; simp [baseW, h0] at h12
  cases hV : x.V.ovl with
  | nil => rw [hV] at hl; simp at hl; lia
  | cons _ _ => simp

/-- A node in the base (the overlay empty, the R bit set) answers `true`. -/
theorem m3_skip_ans {st : Store} {V : EnvV} {ln : Bool} {ls : Bool × Bool} {ans : Handle → Option Bool}
    (hspec : CrSpec st V ln ls ans) {c : Handle} {w : NodeE} (hw : st.node? c = some (.e w))
    (he : V.ovl.isEmpty = true) (hr : st.resBit c = true) : ans c = some true := by
  rw [hspec c w hw, he, hr]; rfl

/-- A node whose R bit is clear is not answered by the base test. -/
theorem m3_nb_res {x : CArgs} (hr : x.st.resBit x.h = false) : NotBase x := by
  show (x.V.ovl.isEmpty && x.st.resBit x.h) = false
  rw [hr]; simp

variable [XHost]

set_option maxHeartbeats 2000000 in
/-- **`cr_go__m3`'s region**: the push, the test of `r12`; the two calls of `cr_go_set` (`r12` = 0), or the first
child skipped or called, then `cr_go__k1` (`r12` ≠ 0); the mark or a return of 0. -/
theorem r_m3 {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : CArgs)
    (hcs : (crGoSetBelowX ans x.h).Meets 0 (Kraken.Labels.label! "cr_go_set")) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : NodeE) : (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) (.m3 v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hans⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h12, hdi, hok, hrep, -, hhs, hspec, hal, hmo, hst, hlo, hA, hf64⟩,
    ⟨hsacc, heacc, hrH, hrL, hwG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hsacc0 := hsacc
  have hwf := hok.wf
  have har := hok.arena
  have haok := aokf_init (ans := ans) hal hmo hst
  have h12s : s.regs.r12.toBitVec = baseW x.e := by rw [hsaved.2.2.1]; exact h12
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.A + 5242880#64 := by rw [hsaved.1]; exact hbx
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hrsp := s.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hlo64 : x.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsplit := split_ret (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)
  have hW : WrOK (s.regs.rsp.toBitVec - 8#64) 16 := by
    have := (StackArea.guard (slack := 8) hsa (by lia)).2
    rw [← hsp] at this; exact this
  have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := hsa.below (n := 16) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by lia
  have hlive := rd_live2 hok hv
  have hh : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by simp only [Handle] at *; lia
  have hh1 : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  obtain ⟨hwS, hwB, hwT1, hwT2, hwT3⟩ := hsacc
  rw [← h15s] at hwB
  have hfr1 : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 → s2.regs.rbx = s.regs.rbx →
      s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 → s2.regs.r14 = s.regs.r14 →
      s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rdi → s2.df = false → Kept t s2 → Fr1 x t s2 := by
    intro s2 h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨by rw [h1, hsp], h2.trans hsaved.1, h3.trans hsaved.2.2.1, h4.trans hsaved.2.2.2.1,
      h5.trans hsaved.2.2.2.2.1, h6.trans hsaved.2.2.2.2.2, by rw [h7]; exact hdis, h8, h9⟩
  have hmem1 : ∀ (aws' : List (BitVec 64)) (f' : Nat) (m : Mem 64),
      m ⊨ CrCells x aws' f' (s.regs.rsp.toBitVec - 8#64) ∗ F1 R ra s → m ⊨ Mem1 x R ra t aws' f' := by
    intro aws' f' m hm
    simp only [Mem1, F1] at hm ⊢
    rw [← hsp, ← hsaved.2.1]
    xsep hm
  obtain ⟨hk1r, hk1lt, hkv1⟩ := kid1_read3 hwf har hv hcp
  obtain ⟨hk2r, hk2lt, hkv2⟩ := kid2_read3 hwf har hv hcp
  obtain ⟨w1, hw1⟩ := hkv1
  have hstep := hans.trans (step_c3 hcp)
  have hix1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = kid1 v := by
    rw [hdis, hk1r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hb1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < x.img.us.length := by
    rw [hix1]; simp only [Handle] at *; lia
  have hres1I : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 &&&
      1024#32 = 0#32) ↔ x.st.resBit (kid1 v) = true := by
    rw [hix1]; exact rd_res har hw1
  have hres1B : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 &&&
      1024#32 == 0#32) = false → x.st.resBit (kid1 v) = false := by
    intro hb
    cases hc : x.st.resBit (kid1 v)
    · rfl
    · exact absurd (hres1I.2 hc) (by simpa using hb)
  simp only [Mem0, CrCells, StoreCells2]
  rw [← h15s, ← hsp, memRegion_zero, hsplit]
  xrun hk
  all_goals first
    | (
      have hemp := m3_ovl_empty h12s (by assumption) hrep
      have hsk := hres1I.1 ‹_›
      xcut (.k1 v x.aws x.f)
      · exact ⟨hfr1 _ rfl rfl rfl rfl rfl rfl rfl hdf hkept, hent, hv, hcp, hans, hemp,
          m3_skip_ans hspec hw1 hemp hsk, haok⟩
      · exact hmem1 x.aws x.f m (by simp only [CrCells, StoreCells2, F1]; rw [← h15s]; xsep hm))
    | (
      have hemp := m3_ovl_empty h12s (by assumption) hrep
      have hr1 := hres1B ‹_›
      refine wpS_callCrSet (y := { x with h := kid1 v }) (aws := x.aws) (fu := x.f) (F := F1 R ra s) (by xtgt) hcs ?_
        h14s h15s hbxs h12s hix1 hok hrep ⟨w1, hw1⟩ hhs hspec hal hmo hst hlo hA hf64
        (m3_nb_res (x := { x with h := kid1 v }) hr1) hk1lt hsacc0 heacc hrH hrL hwG hwA
        (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia) harea hal0 hdf ?_ ?_
      · simp only [CrCells, StoreCells2, F1]
        rw [← h15s]
        xent
      · intro s2 b aws' f' hb hrax2 hl' hm' hs' hlive' hf'
        have haok' := AOKf.trans haok hl' hm' hs' hlive' hf'
        simp only [CrCells, StoreCells2, F1]
        rw [← h15s]
        cases b
        · have hr0 : s2.regs.rax.toBitVec = 0#64 := hrax2
          have hans0 : ans x.h = some false := by rw [hstep, hb]; rfl
          xrun hk
          all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                         rw [hr0] at h; exact absurd h (by decide))
          xend
          exact cr_ret1 (aws := aws') (f := f') (b := false) (by lia)
            (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept haok' hans0 hr0
            (hmem1 aws' f' m (by simp only [CrCells, StoreCells2, F1]; rw [← h15s]; xsep hm))
        · have hr1 : s2.regs.rax.toBitVec = 1#64 := hrax2
          xrun hk
          all_goals try (exfalso; have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                         rw [hr1] at h; exact absurd h (by decide))
          xcut (.k1 v aws' f')
          · exact ⟨hfr1 _ rfl rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, hcp, hans, hemp, hb, haok'⟩
          · exact hmem1 aws' f' m (by simp only [CrCells, StoreCells2, F1]; rw [← h15s]; xsep hm)
      · intro ra' a' s' hg hm'
        exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 hsaved.2.2.2.2.1
          hsaved.2.2.2.2.2 hkept, hg.2⟩, anyF1 hm'⟩)))
    | (
      have hz : s.regs.r12.toBitVec = 0#64 := by assumption
      rw [hdis, hk1r]
      refine wpS_callCrSet (y := { x with h := kid1 v }) (aws := x.aws) (fu := x.f) (F := F1 R ra s) (by xtgt) hcs ?_
        h14s h15s hbxs h12s ?_ hok hrep ⟨w1, hw1⟩ hhs hspec hal hmo hst hlo hA hf64
        (m3_nb_r12 (x := { x with h := kid1 v }) h12s hz hrep) hk1lt hsacc0 heacc hrH hrL hwG hwA
        (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia) harea hal0 hdf ?_ ?_
      · simp only [CrCells, StoreCells2, F1]
        rw [← h15s]
        xent
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid1 v))).toNat = kid1 v
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        simp only [Handle] at hk1lt hh32 ⊢; lia
      · intro s2 b aws' f' hb hrax2 hl' hm' hs' hlive' hf'
        have haok' := AOKf.trans haok hl' hm' hs' hlive' hf'
        simp only [CrCells, StoreCells2, F1]
        rw [← h15s]
        cases b
        · have hr0 : s2.regs.rax.toBitVec = 0#64 := hrax2
          have hans0 : ans x.h = some false := by rw [hstep, hb]; rfl
          xrun hk
          all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                         rw [hr0] at h; exact absurd h (by decide))
          xend
          exact cr_ret1 (aws := aws') (f := f') (b := false) (by lia)
            (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept haok' hans0 hr0
            (hmem1 aws' f' m (by simp only [CrCells, StoreCells2, F1]; rw [← h15s]; xsep hm))
        · have hr1 : s2.regs.rax.toBitVec = 1#64 := hrax2
          xrun hk
          all_goals try (exfalso; have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                         rw [hr1] at h; exact absurd h (by decide))
          rw [hdis, hk2r]
          refine wpS_callCrSet (y := { x with h := kid2 v }) (aws := aws') (fu := f') (F := F1 R ra s) (by xtgt) hcs
            ?_ h14s h15s hbxs h12s ?_ hok hrep hkv2 hhs hspec hl' hm' hs' hlo hA (by have := haok'.2; lia)
            (m3_nb_r12 (x := { x with h := kid2 v }) h12s hz hrep) hk2lt
            hsacc0 heacc hrH hrL hwG hwA (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia)
            harea hal0 rfl ?_ ?_
          · simp only [CrCells, StoreCells2, F1]
            rw [← h15s]
            xent
          · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid2 v))).toNat = kid2 v
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
            simp only [Handle] at hk2lt hh32 ⊢; lia
          · intro s3 b2 aws'' f'' hb2 hrax3 hl'' hm'' hs'' hlive'' hf''
            have haok'' := AOKf.trans haok' hl'' hm'' hs'' hlive'' hf''
            have hans2 : ans x.h = some b2 := by
              rw [hstep, show ans (kid1 v) = some true from hb, ConLecheX86.Prove.F9.Lp.andA_true]; exact hb2
            simp only [CrCells, StoreCells2, F1]
            rw [← h15s]
            cases b2
            · have hr0 : s3.regs.rax.toBitVec = 0#64 := hrax3
              xrun hk
              all_goals try (exfalso; have h : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
                             rw [hr0] at h; exact absurd h (by decide))
              xend
              exact cr_ret1 (aws := aws'') (f := f'') (b := false) (by lia)
                (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept haok'' hans2 hr0
                (hmem1 aws'' f'' m (by simp only [CrCells, StoreCells2, F1]; rw [← h15s]; xsep hm))
            · have hr1 : s3.regs.rax.toBitVec = 1#64 := hrax3
              xrun hk
              all_goals try (exfalso; have h : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
                             rw [hr1] at h; exact absurd h (by decide))
              xcut (.mark v aws'' f'')
              · exact ⟨hfr1 _ rfl rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, hans2, haok''⟩
              · exact hmem1 aws'' f'' m (by simp only [CrCells, StoreCells2, F1]; rw [← h15s]; xsep hm)
          · intro ra' a' s' hg hm'
            exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 hsaved.2.2.2.2.1
              hsaved.2.2.2.2.2 hkept, hg.2⟩, anyF1 hm'⟩))
      · intro ra' a' s' hg hm'
        exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 hsaved.2.2.2.2.1
          hsaved.2.2.2.2.2 hkept, hg.2⟩, anyF1 hm'⟩)))

set_option maxHeartbeats 2000000 in
/-- **`cr_go__k1`'s region**: the second child of a 12-byte node (the overlay empty, the first child's answer
true): skipped (R bit clear) or called by `cr_go_set`, then the mark or a return of 0. -/
theorem r_k1 {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : CArgs)
    (hcs : (crGoSetBelowX ans x.h).Meets 0 (Kraken.Labels.label! "cr_go_set")) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : NodeE) (aws : List (BitVec 64)) (f : Nat) :
    (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) (.k1 v aws f) := by
  xenter hk
  obtain ⟨⟨hrs, hbx1, h121, h131, h141, h151, hbp, hdf, hkept⟩, hent, hv, hcp, hans, hemp, hans1, haok⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h12, hdi, hok, hrep, -, hhs, hspec, hal, hmo, hst, hlo, hA, hf64⟩,
    ⟨hsacc, heacc, hrH, hrL, hwG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hsacc0 := hsacc
  have hwf := hok.wf
  have har := hok.arena
  have h12s : s.regs.r12.toBitVec = baseW x.e := by rw [h121]; exact h12
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h141]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h151]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.A + 5242880#64 := by rw [hbx1]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := rd_live2 hok hv
  have hh : s.regs.rbp.toBitVec.toNat + 2 < x.img.us.length := by rw [hbp]; simp only [Handle] at *; lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 16) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hW : WrOK s.regs.rsp.toBitVec 16 := by
    have := (StackArea.guard (slack := 8) hsa (by lia)).2
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec from e1] at this; exact this
  have hf64' : f < 2 ^ 64 := by have := haok.2; lia
  obtain ⟨hwS, hwB, hwT1, hwT2, hwT3⟩ := hsacc
  rw [← h15s] at hwB
  have hmem1 : ∀ (aws' : List (BitVec 64)) (f' : Nat) (m : Mem 64),
      m ⊨ CrCells x aws' f' s.regs.rsp.toBitVec ∗ G1 R ra t s → m ⊨ Mem1 x R ra t aws' f' := by
    intro aws' f' m hm
    simp only [Mem1, G1] at hm ⊢
    rw [e1, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 → s2.regs.r14 = s.regs.r14 →
      s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp → s2.df = false → Kept t s2 → Fr1 x t s2 := by
    intro s2 h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨by rw [h1, hrs], h2.trans hbx1, h3.trans h121, h4.trans h131, h5.trans h141, h6.trans h151,
      by rw [h7]; exact hbp, h8, h9⟩
  have hstep := hans.trans (step_c3 hcp)
  have hans2 : ans x.h = ans (kid2 v) := by rw [hstep, hans1, ConLecheX86.Prove.F9.Lp.andA_true]
  obtain ⟨hk2r, hk2lt, hkv2⟩ := kid2_read3 hwf har hv hcp
  obtain ⟨w2, hw2⟩ := hkv2
  have hix2 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = kid2 v := by
    rw [hbp, hk2r]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hb2 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat < x.img.us.length := by
    rw [hix2]; simp only [Handle] at *; lia
  have hres2I : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&&
      1024#32 = 0#32) ↔ x.st.resBit (kid2 v) = true := by
    rw [hix2]; exact rd_res har hw2
  have hres2B : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat 0#32 &&&
      1024#32 == 0#32) = false → x.st.resBit (kid2 v) = false := by
    intro hb
    cases hc : x.st.resBit (kid2 v)
    · rfl
    · exact absurd (hres2I.2 hc) (by simpa using hb)
  simp only [Mem1, CrCells, StoreCells2]
  rw [e1, e0, ← h15s]
  xrun hk
  · xcut (.mark v aws f)
    · exact ⟨hfr _ rfl rfl rfl rfl rfl rfl rfl hdf hkept, hent, hv,
        hans2.trans (m3_skip_ans hspec hw2 hemp (hres2I.1 ‹_›)), haok⟩
    · exact hmem1 aws f m (by simp only [CrCells, StoreCells2, G1]; rw [← h15s]; xsep hm)
  · have hr2 := hres2B ‹_›
    refine wpS_callCrSet (y := { x with h := kid2 v }) (aws := aws) (fu := f) (F := G1 R ra t s) (by xtgt) hcs ?_
      h14s h15s hbxs h12s hix2 hok hrep ⟨w2, hw2⟩ hhs hspec haok.1.1 haok.1.2.1 haok.1.2.2.1 hlo hA hf64'
      (m3_nb_res (x := { x with h := kid2 v }) hr2) hk2lt hsacc0 heacc hrH hrL hwG hwA hneed harea hal0 hdf ?_ ?_
    · simp only [CrCells, StoreCells2, G1]
      rw [← h15s]
      xent
    · intro s2 b aws' f' hb hrax2 hl' hm' hs' hlive' hf'
      have haok' := AOKf.trans haok hl' hm' hs' hlive' hf'
      have hansb : ans x.h = some b := hans2.trans hb
      simp only [CrCells, StoreCells2, G1]
      rw [← h15s]
      cases b
      · have hr0 : s2.regs.rax.toBitVec = 0#64 := hrax2
        xrun hk
        all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                       rw [hr0] at h; exact absurd h (by decide))
        xend
        exact cr_ret1 (aws := aws') (f := f') (b := false) (by lia)
          (by show s.regs.rsp.toBitVec + 16#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨hbx1, rfl, h121, h131, h141, h151⟩ hkept
          haok' hansb hr0 (hmem1 aws' f' m (by simp only [CrCells, StoreCells2, G1]; rw [← h15s]; xsep hm))
      · have hr1 : s2.regs.rax.toBitVec = 1#64 := hrax2
        xrun hk
        all_goals try (exfalso; have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                       rw [hr1] at h; exact absurd h (by decide))
        xcut (.mark v aws' f')
        · exact ⟨hfr _ rfl rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, hansb, haok'⟩
        · exact hmem1 aws' f' m (by simp only [CrCells, StoreCells2, G1]; rw [← h15s]; xsep hm)
    · intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 h141 h151 hkept, hg.2⟩, anyG1 hm'⟩))

end ConLecheX86.F2.Prove.F9.Cr
