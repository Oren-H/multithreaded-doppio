import ConLecheX86.Hand.Prove.Lpu.Out
import ConLecheX86.F2.Prove.F9.LpMiss
import ConLecheX86.F2.Prove.F9.LpShape
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F9.LpOut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Prove.F9.Lp (LpKind kid1 kid2 kid3 K1 K2 isLet tag_eq tag20 tag21 param_lt)
open ConLecheX86.F2.Prove.F9.Lp (Compound Compound3 rd_tag2 rd_live2 rd_fields2 ls_len split3)

namespace ConLecheX86.Hand.Prove.Lpu

open ConLecheX86.Hand.Prove.Lpu.Code

/-- The code of the three entries, block by block (`codeL` unfolded to its blocks). -/
private abbrev codeLB : Program :=
  k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ k6 ++ k7 ++ k8 ++ k9 ++ k9c ++ k10 ++ k11 ++ k12 ++ k13 ++ k14 ++ k15 ++ k16 ++
    k22 ++ k23 ++ k9a ++ k9b ++ k17 ++ k18 ++ k19 ++ k20 ++ k21a ++ k21

theorem armC3_of_tag {v : Node} {k : Nat} (h : tagOf v = k) (hk : k = 5 ∨ k = 6 ∨ k = 7) : ArmC3 v := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at hk <;> exact ⟨trivial, rfl⟩

/-- Tags 4, 2, 11 (`const`, `fvar`, `proj`): the arms of `lpu_go__w1h` and `lpu_go__down`. -/
theorem armW1H_of_tag {v : Node} {k : Nat} (h : tagOf v = k) (hk : k = 4 ∨ k = 2 ∨ k = 11) : ArmW1H v := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at hk <;>
    exact ⟨trivial, trivial, rfl⟩

/-- Tags 3, 17 (`sort`, `succ`): the arm of `lpu_go__w1l`. -/
theorem armW1L_of_tag {v : Node} {k : Nat} (h : tagOf v = k) (hk : k = 3 ∨ k = 17) : ArmW1L v := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at hk <;>
    exact ⟨trivial, trivial, rfl⟩

/-- Tags 18, 19 (`max`, `imax`): the arm of `lpu_go__two`. -/
theorem armTwo_of_tag {v : Node} {k : Nat} (h : tagOf v = k) (hk : k = 18 ∨ k = 19) : ArmTwo v := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at hk <;>
    exact ⟨trivial, trivial, trivial, rfl⟩

/-- Tag 8 (`letE`): the arm of `lpu_go__let`. -/
theorem armLet_of_tag {v : Node} (h : tagOf v = 8) : ArmLet v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h <;>
    exact ⟨trivial, trivial, trivial, rfl, rfl⟩

/-- Tags 1, 9, 10, 16 (`bvar`, `natLit`, `strLit`, `zero`): no child, the empty set. -/
theorem stepU_leaf (U : Handle → Option (List Handle)) {v : Node} {k : Nat} (h : tagOf v = k)
    (hk : k = 1 ∨ k = 9 ∨ k = 10 ∨ k = 16) : stepU U v = some [] := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at hk <;> rfl

/-- Four cells and a frame `C ∗ R`, grouped as `A ∗ (C ∗ R)`. -/
theorem group4 {P1 P2 P3 P4 C R : SepProp} {m : Mem 64} (hm : m ⊨ P1 ∗ P2 ∗ P3 ∗ P4 ∗ (C ∗ R)) :
    m ⊨ (P1 ∗ P2 ∗ P3 ∗ P4) ∗ (C ∗ R) := by
  simpa only [SepProp.sepConj_assoc] using hm

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **`lpu_go_m__miss`**: from the miss of a node `v`, the scan of a level parameter, an arm of a compound node, the
put of a leaf, or the give-up at an unknown tag. -/
theorem r_miss {k : Nat} (hk : XInfixAt codeL k) (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : Node) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) (.miss v) := by
  have hkG : XInfixAt codeLB k := hk
  xenter hkG
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hlp, hrax, hrcx⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hspec, hinv, hdict, hwsl, hlo, hRw⟩,
    ⟨hrB, hrL, hwR, hwT, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hkd : LpKind v := (Option.some.inj (hv'.symm.trans hv)) ▸ hkd'
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hsaved.1]; exact hbx
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have hrsp := s.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hsplit := split3 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by omega)
  have hW : WrOK (s.regs.rsp.toBitVec - 24#64) 32 := by
    have := (StackArea.guard (slack := 24) hsa (by omega)).2
    rw [← hsp] at this; exact this
  have hlive := rd_live2 hwf har hv
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; omega
  have hh2 : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by rw [hdis]; simp only [Handle] at *; omega
  have hD63 : x.D.length ≤ 63 := hinv.length_le
  have htag8 : BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 (tagOf v) := by
    rw [hrax, BitVec.setWidth_setWidth_of_le _ (by decide)]; exact rd_tag2 har hv
  have htk : ∀ k, BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 k → k < 256 → tagOf v = k :=
    fun k h hk => tag_eq (htag8.symm.trans h) hk
  have hfr3 : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rdi → s2.df = false →
      Fr3 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hsp], h2.trans hsaved.1, h4.trans hsaved.2.2.2.2.1, h5.trans hsaved.2.2.2.2.2,
      by rw [h6]; exact hdis, h7, Kept.intro⟩
  have hUS : UState x x.D x.dw x.ws := ⟨List.prefix_refl _, hdict, hwsl, hinv⟩
  simp only [Mem0, UCells, RCells]
  rw [← h14s, ← h15s, ← hbxs, ← hsp, memRegion_zero, hsplit]
  rw [← h15s] at hrB
  rw [← h14s] at hrL
  rw [← hbxs] at hwR hwT
  xrun hkG
  all_goals try (
    xcut (.c3 v) <;>
    first
    | exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hlp, armC3_of_tag (htk _ ‹_› (by decide)) (by decide)⟩
    | (simp only [Mem0, UCells, RCells]
       rw [← h14s, ← h15s, ← hbxs, ← hsp, memRegion_zero, hsplit]
       xsep hm))
  all_goals try (
    xcut (.w1h v) <;>
    first
    | exact ⟨hfr3 _ rfl rfl rfl rfl rfl hdf, hent, hv, hlp,
        armW1H_of_tag (htk _ ‹_› (by decide)) (by decide), hrcx, by trivial⟩
    | (simp only [Mem3, UCells, RCells]
       rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← hbxs]
       xsep hm))
  all_goals try (
    xcut (.w1l v) <;>
    first
    | exact ⟨hfr3 _ rfl rfl rfl rfl rfl hdf, hent, hv, hlp,
        armW1L_of_tag (htk _ ‹_› (by decide)) (by decide), hrcx, by trivial⟩
    | (simp only [Mem3, UCells, RCells]
       rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← hbxs]
       xsep hm))
  all_goals try (
    xcut (.two v) <;>
    first
    | exact ⟨hfr3 _ rfl rfl rfl rfl rfl hdf, hent, hv, hlp,
        armTwo_of_tag (htk _ ‹_› (by decide)) (by decide), hrcx, by trivial⟩
    | (simp only [Mem3, UCells, RCells]
       rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← hbxs]
       xsep hm))
  all_goals try (
    xcut (.down v) <;>
    first
    | exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hlp, armW1H_of_tag (htk _ ‹_› (by decide)) (by decide)⟩
    | (simp only [Mem0, UCells, RCells]
       rw [← h14s, ← h15s, ← hbxs, ← hsp, memRegion_zero, hsplit]
       xsep hm))
  all_goals try (
    xcut (.lett v) <;>
    first
    | exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hlp, armLet_of_tag (htk _ ‹_› (by decide))⟩
    | (simp only [Mem0, UCells, RCells]
       rw [← h14s, ← h15s, ← hbxs, ← hsp, memRegion_zero, hsplit]
       xsep hm))
  all_goals try (
    xcut (.mark v x.D x.dw x.ws) <;>
    first
    | exact ⟨hfr3 _ rfl rfl rfl rfl rfl hdf, hent, hv, hrcx, hUS,
        by rw [hspec.step hv hkd hlp, stepU_leaf x.U (htk _ ‹_› (by decide)) (by decide)]; exact Claim.nil x.D⟩
    | (simp only [Mem3, UCells, RCells]
       rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← hbxs]
       xsep hm))
  all_goals try (xend; exact u_exh hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf Kept.intro (group4 hm))
  all_goals try (
    exfalso
    have h : (63#32).ult (BitVec.ofNat 32 x.D.length) = true := by assumption
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
    omega)
  · obtain ⟨nm, rfl⟩ := tag20 (htk 20 ‹_› (by decide))
    have hnm : (nm : Nat) < x.h := param_lt hwf.toWF hv
    have hnm32 : (nm : Nat) < 2 ^ 32 := by simp only [Handle] at hnm hh32 ⊢; omega
    have hf : u64At x.us (x.h + 2) = pack nm 0 := rd_fields2 har hv
    have hn32 : x.us.getD (x.h + 2) 0#32 = BitVec.ofNat 32 nm := (u64At_pack hf hnm32 (by decide)).1
    xcut (.scan nm 0)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hlp, hnm32, hrcx, ?_, ?_, by trivial, Nat.zero_le _,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · rw [hdis, hn32]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hnm32, Nat.mod_eq_of_lt (Nat.lt_trans hnm32 (by decide))]
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
    · simp only [Mem0, UCells, RCells]
      rw [← h14s, ← h15s, ← hbxs, ← hsp, memRegion_zero, hsplit]
      xsep hm
  · obtain ⟨us, rfl⟩ := tag21 (htk 21 ‹_› (by decide))
    have hlen := (ls_len hwf.toWF har hv).2
    xcut (.lloop us 0 x.D x.dw x.ws)
    · refine ⟨hfr3 _ rfl rfl rfl rfl rfl hdf, hent, hv, hlp, by trivial, Nat.zero_le _, hUS, ?_⟩
      rw [List.take_zero]
      exact Claim.nil x.D
    · simp only [Mem3, UCells, RCells]
      rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← hbxs]
      xsep hm
    · omega

end ConLecheX86.Hand.Prove.Lpu
