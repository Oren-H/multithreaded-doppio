import ConLecheX86.Prove.F9.LpRO
import ConLecheX86.F2.Prove.F9.LpCuts
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.F2.Prove.F9.LpCode2
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Prove.F9.LpOut

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.LpCode

namespace ConLecheX86.F2.Prove.F9.Lp
open_if_ns ConLecheX86.Prove.F9.Lp

theorem contains_true {pv : List (BitVec 32)} {i nm : Nat} (hi : i + 1 < pv.length)
    (he : (pv.getD (i + 1) 0#32).toNat = nm) : (names pv).contains nm = true := by
  simp only [names, List.contains_iff_mem, List.mem_map]
  refine ⟨pv.getD (i + 1) 0#32, ?_, he⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.mem_drop_iff_getElem.mpr ⟨i, by lia, by simp [Nat.add_comm]⟩

theorem contains_false {pv : List (BitVec 32)} {nm : Nat} (hc : (pv.getD 0 0#32).toNat + 1 = pv.length)
    (hall : ∀ i', i' < (pv.getD 0 0#32).toNat → (pv.getD (i' + 1) 0#32).toNat ≠ nm) :
    (names pv).contains nm = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [names, List.contains_iff_mem, List.mem_map] at h
  obtain ⟨w, hw, he⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.mp hw
  refine hall i (by lia) ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some]
  simpa [Nat.add_comm] using he

variable [XHost]

theorem r_scan {k : Nat} (hk : XInfixAt codeGo k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (nm i : Nat) :
    (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) (.scan nm i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hlp, hnm, hdx, hcx, hsi, hic, hall⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h12, hdi, hwf, har, -, ⟨hps1, hps2⟩, hspec, hal, hmo, hst, hlo, hA⟩,
    ⟨hrB, hrP, hrL, hwG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have haok := aok_init (ans := ans) hal hmo hst
  have hpar : ans x.h = some ((names x.pv).contains nm) := by
    rw [hspec x.h _ hv trivial, hlp]; rfl
  have h12s : s.regs.r12.toBitVec = x.ps := by rw [hsaved.2.2.1]; exact h12
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  simp only [Mem0, LpCells]
  rw [← h14s, ← h15s, ← h12s, ← hsp, memRegion_zero]
  rw [← h12s] at hrP
  rw [← h14s] at hrL hwG
  rw [← h15s] at hrB
  have hcN : (x.pv.getD 0 0#32).toNat < 2 ^ 32 := (x.pv.getD 0 0#32).isLt
  have hsiN : s.regs.rsi.toBitVec.toNat = i := by rw [hsi, BitVec.toNat_ofNat]; lia
  have hcxN : s.regs.rcx.toBitVec.toNat = (x.pv.getD 0 0#32).toNat := by
    rw [hcx, BitVec.toNat_setWidth]; lia
  have hmemR : ∀ m, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗
      ConLecheX86.Prove.F9.pointsToWords32RO s.regs.r12.toBitVec x.pv ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* x.aws) ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R → m ⊨ Mem0 x R ra t := by
    intro m hm
    simp only [Mem0, LpCells]
    rw [← h14s, ← h15s, ← h12s, ← hsp, memRegion_zero]
    exact SepProp.Satisfies.mono (by xent) hm
  xrun hk
  rotate_left
  · have he : i = (x.pv.getD 0 0#32).toNat := by
      have := congrArg BitVec.toNat ‹s.regs.rsi.toBitVec = s.regs.rcx.toBitVec›
      lia
    xrun hk
    xend
    exact lp_ret0 (aws := x.aws) (b := false) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
      hkept haok (by rw [hpar, contains_false hps2 (by rw [← he]; exact hall)]) rfl (hmemR m hm)
  · have hlt : i < (x.pv.getD 0 0#32).toNat := by
      have h1 := ‹(s.regs.rsi.toBitVec == s.regs.rcx.toBitVec) = false›
      have h2 : s.regs.rsi.toBitVec ≠ s.regs.rcx.toBitVec := by simpa using h1
      have h3 : s.regs.rsi.toBitVec.toNat ≠ s.regs.rcx.toBitVec.toNat := fun e => h2 (BitVec.eq_of_toNat_eq e)
      lia
    have e4 : (s.regs.rsi.toBitVec * 4#64 + 4#64).toNat / 4 = i + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hsiN]; simp only [BitVec.toNat_ofNat]; lia
    have hdx32 : BitVec.setWidth 32 s.regs.rdx.toBitVec = BitVec.ofNat 32 nm := by
      rw [hdx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    have hcell : ∀ c : BitVec 32, c = BitVec.ofNat 32 nm ↔ c.toNat = nm := by
      intro c; constructor
      · intro e; rw [e, BitVec.toNat_ofNat]; lia
      · intro e; apply BitVec.eq_of_toNat_eq; rw [e, BitVec.toNat_ofNat]; lia
    have hlt1 : s.regs.rsi.toBitVec.toNat + 1 < x.pv.length := by rw [hsiN]; lia
    have hmemS : ∀ m, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗
        (ConLecheX86.Prove.F9.pointsToWords32RO s.regs.r12.toBitVec (x.pv.take (i + 1)) ∗
          ((s.regs.r12.toBitVec + s.regs.rsi.toBitVec * 4#64 + 4#64) ↦₃₂ᵣ x.pv.getD (i + 1) 0#32) ∗
          ConLecheX86.Prove.F9.pointsToWords32RO (s.regs.r12.toBitVec + s.regs.rsi.toBitVec * 4#64 + 8#64)
            (x.pv.drop (i + 1 + 1))) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* x.aws) ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R → m ⊨ Mem0 x R ra t := by
      intro m hm
      apply hmemR
      have e8a : s.regs.r12.toBitVec + s.regs.rsi.toBitVec * 4#64 + 4#64 + 4#64 =
          s.regs.r12.toBitVec + s.regs.rsi.toBitVec * 4#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [words32RO_splitB1 _ s.regs.rsi.toBitVec x.pv hlt1, hsiN, e8a]
      exact hm
    rw [words32RO_splitB1 _ s.regs.rsi.toBitVec x.pv hlt1]
    xrun hk
    all_goals simp only [hsiN, hdx32] at *
    · xcut (.scan nm (i + 1))
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hlp, hnm, hdx, hcx, ?_, by lia, ?_⟩
        · rw [hsi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · intro i' hi'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
          · exact hall i' h
          · subst h
            have h1 := ‹(x.pv.getD (i' + 1) 0#32 == BitVec.ofNat 32 nm) = false›
            have h2 : x.pv.getD (i' + 1) 0#32 ≠ BitVec.ofNat 32 nm := by simpa using h1
            exact fun e => h2 ((hcell _).mpr e)
      · exact hmemS m hm
      · lia
    · xend
      have he := (hcell _).mp ‹x.pv.getD (i + 1) 0#32 = BitVec.ofNat 32 nm›
      exact lp_ret0 (aws := x.aws) (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
        hkept haok (by rw [hpar, contains_true (by lia) he]) rfl (hmemS m hm)

end ConLecheX86.F2.Prove.F9.Lp
