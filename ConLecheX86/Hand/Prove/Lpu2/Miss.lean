import ConLecheX86.Hand.Prove.Lpu2.Out
import ConLecheX86.F2.Prove.F9.LpMiss
import ConLecheX86.F2.Prove.F9.LpShape
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F9.LpOut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Hand.Prove.Lpu (RCells)
open ConLecheX86.Prove.F9.Lp (LpKind kid1 kid2 kid3 K1 K2 isLet tag_eq tag20 tag21 param_lt)
open ConLecheX86.F2.Prove.F9.Lp (Compound Compound3 rd_tag2 rd_live2 rd_fields2 ls_len split3 kid1_read kid2_read
  compound_units)

namespace ConLecheX86.Hand.Prove.Lpu2

open ConLecheX86.Hand.Prove.Lpu2.Code

/-- Tags 5, 6, 7 (`app`, `lam`, `forallE`): the arm of `lpu2_go__c3`. -/
private theorem armC3_of_tag {v : Node} {k : Nat} (h : tagOf v = k) (hk : k = 5 ∨ k = 6 ∨ k = 7) : ArmC3 v := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at hk <;> exact ⟨trivial, rfl⟩

/-- Tags 4, 2, 11 (`const`, `fvar`, `proj`): the arm of `lpu2_go__w1h`. -/
private theorem armW1H_of_tag {v : Node} {k : Nat} (h : tagOf v = k) (hk : k = 4 ∨ k = 2 ∨ k = 11) :
    ArmW1H v := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at hk <;>
    exact ⟨trivial, trivial, rfl⟩

/-- Tags 3, 17 (`sort`, `succ`): the arm of `lpu2_go__w1l`. -/
private theorem armW1L_of_tag {v : Node} {k : Nat} (h : tagOf v = k) (hk : k = 3 ∨ k = 17) : ArmW1L v := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at hk <;>
    exact ⟨trivial, trivial, rfl⟩

/-- Tags 18, 19 (`max`, `imax`): the arm of `lpu2_go__two`. -/
private theorem armTwo_of_tag {v : Node} {k : Nat} (h : tagOf v = k) (hk : k = 18 ∨ k = 19) : ArmTwo v := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at hk <;>
    exact ⟨trivial, trivial, trivial, rfl⟩

/-- Tag 8 (`letE`): the arm of `lpu2_go__let`. -/
private theorem armLet_of_tag {v : Node} (h : tagOf v = 8) : ArmLet v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at h <;>
    exact ⟨trivial, trivial, trivial, rfl, rfl⟩

/-- Tags 1, 9, 10, 16 (`bvar`, `natLit`, `strLit`, `zero`): no child, the empty set. -/
private theorem stepU_leaf (U : Handle → Option (List Handle)) {v : Node} {k : Nat} (h : tagOf v = k)
    (hk : k = 1 ∨ k = 9 ∨ k = 10 ∨ k = 16) : stepU U v = some [] := by
  subst h
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf] at hk <;> rfl

/-- A compound node has at least 2 words. -/
private theorem words_two (v : Node) : 2 ≤ v.words := by
  unfold Node.words; split <;> (try split) <;> lia

/-- Four cells and a frame `C ∗ R`, grouped as `A ∗ (C ∗ R)`. -/
private theorem group4 {P1 P2 P3 P4 C R : SepProp} {m : Mem 64} (hm : m ⊨ P1 ∗ P2 ∗ P3 ∗ P4 ∗ (C ∗ R)) :
    m ⊨ (P1 ∗ P2 ∗ P3 ∗ P4) ∗ (C ∗ R) := by
  simpa only [SepProp.sepConj_assoc] using hm

private theorem sat_ex {α : Sort _} {P : α → SepProp} {m : Mem 64} (h : m ⊨ ∃∗ a, P a) : ∃ a, m ⊨ P a := by
  obtain ⟨hh, ⟨a, ha⟩, hk⟩ := h; exact ⟨a, hh, ha, hk⟩

/-- The stack area below three words is the two words below them and the area below those. -/
private theorem split2b {lo r : BitVec 64} (hlo : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo ((r - 24#64).toNat - lo.toNat) = memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗
      memRegion lo ((r - 40#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e24 : (r - 24#64).toNat = r.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e40 : (r - 40#64).toNat = r.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h16 : lo.toNat + 16 ≤ (r - 24#64).toNat := by lia
  rw [memRegion_split_below (n := 16) h16]
  have s1 := memRegion_split (r - 40#64) 8 8 (by lia)
  have ea : r - 24#64 - BitVec.ofNat 64 16 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have eb : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [eb] at s1
  rw [ea, show (16 : Nat) = 8 + 8 from rfl, s1, e24, e40, show r.toNat - 24 - (8 + 8) = r.toNat - 40 by lia,
    sepConj_assoc, sepConj_left_comm (memRegion (r - 40#64) 8) (memRegion (r - 32#64) 8)]

/-- An exit whose memory holds, for some words `w1`, `w0`, an assertion `N w1 w0`: the exit for each. -/
private theorem exitS_pick {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {M : DataMem → Prop}
    {N : BitVec 64 → BitVec 64 → DataMem → Prop} (hMN : ∀ m, M m → ∃ w1 w0, N w1 w0 m)
    (h : ∀ w1 w0, ExitS E a s (N w1 w0)) : ExitS E a s M := fun m hm => by
  obtain ⟨w1, w0, hn⟩ := hMN m hm
  exact h w1 w0 m hn

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **`lpu2_go__miss`**: from the miss of a node `v`, the scan of a level parameter, an arm of a compound node, the
put of a leaf, or the give-up at an unknown tag. -/
theorem r_miss {k : Nat} (hk : XInfixAt codeGo k) (x : U2Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : Node) :
    (u2cuts x R ra t).Region (lpu2C.Outcome 0 x R ra t) (.miss v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hrax, hrcx⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hlp, hspec, hinvU, hdict, hwsl, hinv2, hdict2, hws2l,
    hlo, hRb⟩, ⟨hrB, hrL, hrR, hrT, hwD2, hwS, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hkd : LpKind v := (Option.some.inj (hv'.symm.trans hv)) ▸ hkd'
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hsaved.1]; exact hbx
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have hrsp := s.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hlo40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsplit := split3 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)
  have hW : WrOK (s.regs.rsp.toBitVec - 24#64) 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).2
    rw [← hsp] at this; exact this
  have hlive := rd_live2 hwf har hv
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hh2 : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by rw [hdis]; simp only [Handle] at *; lia
  have hD63 : x.D.length ≤ 63 := hinvU.length_le
  have htag8 : BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 (tagOf v) := by
    rw [hrax, BitVec.setWidth_setWidth_of_le _ (by decide)]; exact rd_tag2 har hv
  have htk : ∀ k, BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 k → k < 256 → tagOf v = k :=
    fun k h hk => tag_eq (htag8.symm.trans h) hk
  have hfr : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rdi → s2.df = false →
      FrN 24 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hsp] <;> rfl, h2.trans hsaved.1, h4.trans hsaved.2.2.2.2.1, h5.trans hsaved.2.2.2.2.2,
      by rw [h6]; exact hdis, h7, Kept.intro⟩
  have hfr40 : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rdi → s2.df = false →
      FrN 40 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hsp] <;> rfl, h2.trans hsaved.1, h4.trans hsaved.2.2.2.2.1, h5.trans hsaved.2.2.2.2.2,
      by rw [h6]; exact hdis, h7, Kept.intro⟩
  have hUS : U2State x x.D2 x.dw2 x.ws2 := ⟨List.prefix_refl _, hdict2, hws2l, hinv2⟩
  simp only [Mem0, U2Cells, RCells, R2Cells]
  rw [← h14s, ← h15s, ← hbxs, ← hsp, memRegion_zero, hsplit]
  rw [← h15s] at hrB
  rw [← h14s] at hrL
  rw [← hbxs] at hrR hrT hwD2 hwS
  xrun hk stops ["lpu2_go__w1h", "lpu2_go__w1l", "lpu2_go__list"]
  all_goals try (
    xcut (.c3 v) <;>
    first
    | exact ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, armC3_of_tag (htk _ ‹_› (by decide)) (by decide), by first | rfl | simp | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by first | rfl | simp | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
    | (simp only [Mem3, U2Cells, RCells, R2Cells]
       rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← hbxs]
       xsep hm))
  all_goals try (
    xcut (.two v) <;>
    first
    | exact ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, armTwo_of_tag (htk _ ‹_› (by decide)) (by decide), by first | rfl | simp | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by first | rfl | simp | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
    | (simp only [Mem3, U2Cells, RCells, R2Cells]
       rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← hbxs]
       xsep hm))
  all_goals try (
    xcut (.lett v) <;>
    first
    | exact ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, armLet_of_tag (htk _ ‹_› (by decide)), by first | rfl | simp | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by first | rfl | simp | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
    | (simp only [Mem3, U2Cells, RCells, R2Cells]
       rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← hbxs]
       xsep hm))
  all_goals try (
    xcut (.mark v x.D2 x.dw2 x.ws2) <;>
    first
    | exact ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, hUS,
        by rw [hspec.step hv hkd hlp, stepU_leaf x.U (htk _ ‹_› (by decide)) (by decide)]; exact Claim2.nil x.D x.D2⟩
    | (simp only [Mem3, U2Cells, RCells, R2Cells]
       rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← hbxs]
       xsep hm))
  all_goals try (xend; exact u2_exh hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf Kept.intro (group4 hm))
  all_goals try (
    exfalso
    have h : (63#32).ult (BitVec.ofNat 32 x.D.length) = true := by assumption
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
    lia)
  all_goals try (
    obtain ⟨hcp, hk2, hkids⟩ := armW1H_of_tag (htk _ ‹_› (by decide)) (by decide)
    obtain ⟨hk2r, hk2lt⟩ := kid2_read hwf.toWF har hv hcp hk2
    have hu := compound_units hcp
    have hw2 := words_two v
    have hh3 : s.regs.rdi.toBitVec.toNat + 3 < x.us.length := by rw [hdis]; simp only [Handle] at *; lia
    xrun hk
    xcut (.last v [] (kid2 v) x.D2 x.dw2 x.ws2)
    · refine ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, Or.inl hcp, hkids, ?_, hUS, Claim2.nil x.D x.D2⟩
      simp only [hdis, hk2r, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hk2lt hh32 ⊢
      lia
    · simp only [Mem3, U2Cells, RCells, R2Cells]
      rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← hbxs]
      xsep hm
    done)
  all_goals try (
    obtain ⟨hcp, hk1, hkids⟩ := armW1L_of_tag (htk _ ‹_› (by decide)) (by decide)
    obtain ⟨hk1r, hk1lt⟩ := kid1_read hwf.toWF har hv hcp hk1
    xrun hk
    xcut (.last v [] (kid1 v) x.D2 x.dw2 x.ws2)
    · refine ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, Or.inl hcp, hkids, ?_, hUS, Claim2.nil x.D x.D2⟩
      simp only [hdis, hk1r, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hk1lt hh32 ⊢
      lia
    · simp only [Mem3, U2Cells, RCells, R2Cells]
      rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← hbxs]
      xsep hm
    done)
  all_goals try (
    obtain ⟨us, rfl⟩ := tag21 (htk 21 ‹_› (by decide))
    have hlen := (ls_len hwf.toWF har hv).2
    xrun hk
    refine exitS_pick (N := fun w1 w0 => SepProp.Satisfies (Mem5 x R ra t x.D2 x.dw2 x.ws2 w0 w1)) ?_ ?_
    · intro m hm
      rw [split2b (lo := x.lo) (r := s.regs.rsp.toBitVec) hlo40] at hm
      simp only [memRegion_eight, sepExists_sepConj, sepConj_sepExists] at hm
      obtain ⟨w0, hm⟩ := sat_ex hm
      obtain ⟨w1, hm⟩ := sat_ex hm
      refine ⟨w1, w0, ?_⟩
      show m ⊨ Mem5 x R ra t x.D2 x.dw2 x.ws2 w0 w1
      simp only [Mem5, U2Cells, RCells, R2Cells]
      rw [← hsp, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14s, ← h15s, ← hbxs]
      xsep hm
    · intro w1 w0
      xcut (.lloop us 0 x.D2 x.dw2 x.ws2 w0 w1)
      · refine ⟨hfr40 _ (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl rfl rfl rfl hdf, hent, hv, by trivial, Nat.zero_le _,
          hUS, ?_⟩
        rw [List.take_zero]
        exact Claim2.nil x.D x.D2
      · exact hm
      · lia
    done)
  all_goals (
    obtain ⟨nm, rfl⟩ := tag20 (htk 20 ‹_› (by decide))
    have hnm : (nm : Nat) < x.h := param_lt hwf.toWF hv
    have hnm32 : (nm : Nat) < 2 ^ 32 := by simp only [Handle] at hnm hh32 ⊢; lia
    have hf : u64At x.us (x.h + 2) = pack nm 0 := rd_fields2 har hv
    have hn32 : x.us.getD (x.h + 2) 0#32 = BitVec.ofNat 32 nm := (u64At_pack hf hnm32 (by decide)).1
    xcut (.scan nm 0)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hnm32, hrcx, ?_, ?_, by trivial, Nat.zero_le _,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · rw [hdis, hn32]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hnm32, Nat.mod_eq_of_lt (Nat.lt_trans hnm32 (by decide))]
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        lia
    · simp only [Mem0, U2Cells, RCells, R2Cells]
      rw [← h14s, ← h15s, ← hbxs, ← hsp, memRegion_zero, hsplit]
      xsep hm)

end ConLecheX86.Hand.Prove.Lpu2
