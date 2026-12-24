import ConLecheX86.F2.Prove.F9.UcCuts
import ConLecheX86.Prove.F9.UcFacts
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.Prove.F9.UcShape
import ConLecheX86.F2.Prove.F9.UcCall
import ConLecheX86.F2.Prove.F9.UcOut
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Prove.F9.UcShape
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
  ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (tag_eq tag2 tag11)

namespace ConLecheX86.F2.Prove.F9.Uc.R2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

/-- The stack area up to `r` is the one word below `r` and the area below it. -/
theorem split1 {lo r : BitVec 64} (hlo : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 8) hlo, e8]

/-- The caller's frame around a call of `uc_go` from a compound frame (`s` = the state at `uc_go__miss`):
the caller's `rbp` in the one pushed word, and the return address above it. -/
def F1 (R : SepProp) (ra : Int64) (s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R

theorem anyAbs {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem anyF1 {R : SepProp} {ra : Int64} {s : MachineData} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F1 R ra s) :
    m ⊨ anyHeap ∗ R := by
  simp only [F1] at hm; exact anyAbs (anyAbs hm)

/-- The area a callee left still keeps what the post asks. -/
theorem AOK.trans {ans : Handle → Option Bool} {x : UArgs} {aws aws' : List (BitVec 64)}
    (hok : AOK ans x aws) (hl : aws'.length = aWords) (hm : MemoOK (UcP ans) ucKind x.gen aws')
    (hs : StampsLe x.gen aws')
    (hlive : ∀ k, k < 16 → k ≠ ucKind → LiveFrom k x.gen aws x.gen aws') : AOK ans x aws' :=
  ⟨hl, hm, hs, fun k hk hne => (hok.2.2.2 k hk hne).trans (hlive k hk hne)⟩

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_miss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k) (ans : Handle → Option Bool) (x : UArgs)
    (hc : (ucGoBelow ans x.h).Meets 0 (Kraken.Labels.label! "uc_go")) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : Node) :
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) (.miss v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hcp, hrax⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h13, hdi, hmd, hwf, har, hvE, hspec, hal, hmo, hst, hlo, hA⟩,
    ⟨hrB, hrL, hrG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have haok := aok_init (ans := ans) hal hmo hst
  have h13s : s.regs.r13.toBitVec.toNat = x.md := by rw [hsaved.2.2.2.1]; exact h13
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.A + 5242880#64 := by rw [hsaved.1]; exact hbx
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have hrsp := s.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hlo16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsplit := split1 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)
  have hW : WrOK (s.regs.rsp.toBitVec - 8#64) 16 := by
    have := (StackArea.guard (slack := 8) hsa (by lia)).2
    rw [← hsp] at this; exact this
  have hlive := rd_live2 hwf har hv
  have hh : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by simp only [Handle] at *; lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hrB0 := hrB
  have hrL0 := hrL
  have hrG0 := hrG
  have htag8 : BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 (tagOf v) := by
    rw [hrax, BitVec.setWidth_setWidth_of_le _ (by decide)]; exact rd_tag2 har hv
  have htk : ∀ k, k < 256 → BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 k → tagOf v = k :=
    fun k hk h => tag_eq (htag8.symm.trans h) hk
  have htn : ∀ k, k < 256 → (BitVec.setWidth 8 s.regs.rax.toBitVec == BitVec.ofNat 8 k) = false →
      tagOf v ≠ k := by
    intro k hk h e; rw [htag8, e] at h; simp at h
  have hfr1 : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 →
      s2.regs.rbx = s.regs.rbx → s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 →
      s2.regs.r14 = s.regs.r14 →
      s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rdi → s2.df = false → Kept t s2 → Fr1 x t s2 := by
    intro s2 h1 h2 h2b h3 h4 h5 h6 h7 h8
    refine ⟨by rw [h1, hsp], h2.trans hsaved.1, h2b.trans hsaved.2.2.1, h3.trans hsaved.2.2.2.1,
      h4.trans hsaved.2.2.2.2.1,
      h5.trans hsaved.2.2.2.2.2, by rw [h6]; exact hdis, h7, h8⟩
  simp only [Mem0, UcCells]
  rw [← h14s, ← h15s, ← hsp, memRegion_zero, hsplit]
  rw [← h14s] at hrL hrG
  rw [← h15s] at hrB
  xrun hk
  · xcut (.second v x.aws)
    · have ht2 : tagOf v = 2 := htk 2 (by decide) (by assumption)
      obtain ⟨i, ty, rfl⟩ := tag2 ht2
      exact ⟨hfr1 _ rfl rfl rfl rfl rfl rfl rfl hdf hkept, hent, hv, hcp, step_fvar hspec hv, haok⟩
    · simp only [Mem1, UcCells]
      rw [← hsp, ← hsaved.2.1, ← h14s, ← h15s]
      xsep hm
  · xcut (.prj v x.aws)
    · exact ⟨hfr1 _ rfl rfl rfl rfl rfl rfl rfl hdf hkept, hent, hv, htk 11 (by decide) (by assumption), haok⟩
    · simp only [Mem1, UcCells]
      rw [← hsp, ← hsaved.2.1, ← h14s, ← h15s]
      xsep hm
  · have hlet : isLet v = true := isLet_of_tag hcp (htn 2 (by decide) (by assumption))
      (htn 11 (by decide) (by assumption))
    have hk1 : K1 v := k1_of_let hlet
    obtain ⟨hk1r, hk1lt⟩ := kid1_rd hwf.toWF har hv hlet
    have hkv := kid1_nodeE hwf.toWF hv hk1
    have hstep := step_k1 hspec hv hk1
    rw [hdis, hk1r]
    refine wpS_callUc (y := { x with h := kid1 v }) (aws := x.aws) (F := F1 R ra s) (by xtgt) hc ?_ h14s h15s
      hbxs h13s ?_ hmd hwf har hkv hspec hal hmo hst hlo hA hk1lt hrB0 hrL0 hrG0 hwA ?_ ?_ ?_ hdf ?_ ?_
    · simp only [UcCells, F1]
      rw [← h14s, ← h15s]
      xent
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid1 v))).toNat = kid1 v
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hk1lt hh32 ⊢; lia
    · show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    · have := hsa.below (n := 16) (by lia)
      rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
      exact this
    · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    · intro s2 b aws' hb hrax2 hl' hm' hs' hlive'
      have haok' := AOK.trans haok hl' hm' hs' hlive'
      simp only [UcCells, F1]
      cases b
      ·
        have hr0 : s2.regs.rax.toBitVec = 0#64 := hrax2
        have hans : ans x.h = some false := by rw [hstep, hb]; rfl
        xrun hk
        all_goals try (exfalso
                       have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                       rw [hr0] at h; exact absurd h (by decide))
        xend
        refine uc_ret1 (aws := aws') (b := false) (by rw [← hspN]; lia)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept haok' hans hr0 ?_
        simp only [Mem1, UcCells]
        rw [← hsp, ← hsaved.2.1]
        xsep hm
      ·
        have hr1 : s2.regs.rax.toBitVec = 1#64 := hrax2
        xrun hk
        all_goals try (exfalso
                       have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
                       rw [hr1] at h; exact absurd h (by decide))
        xcut (.second v aws')
        · refine ⟨hfr1 _ rfl rfl rfl rfl rfl rfl rfl rfl hkept, hent, hv, hcp, ?_, haok'⟩
          rw [hstep, hb]; rfl
        · simp only [Mem1, UcCells]
          rw [← hsp, ← hsaved.2.1]
          xsep hm
    ·
      intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg.1 hsaved.2.2.2.2.1
        hsaved.2.2.2.2.2 hkept, hg.2⟩, anyF1 hm'⟩))

end ConLecheX86.F2.Prove.F9.Uc.R2
