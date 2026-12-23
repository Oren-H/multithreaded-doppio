import ConLecheX86.F2.Prove.F7.LeafGoProof
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf hiding GoArgs GoMem GoPost GuardArgs GuardMem GuardPost code code_eq_text g0 g1 g2 g3 g4 g5 g6 l0 l1 l10 l11 l12 l13 l2 l3 l4 l5 l6 l7 l8 l9 leafGoC leafGuardNC
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

theorem r_scan1 {k : Nat} (hk : XInfixAt code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i ty j : Nat) :
    (cuts2 N x R ra t).Region ((leafGoC N).Outcome 0 x R ra t) (.scan1 i ty j) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hmd, hrcx, hr8, hr9, hfj, hjc, hinv⟩ := hpre
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hWs
  obtain ⟨hlen, hc1, hfc, hnd, -⟩ := id hbok
  simp only [ArmMem, GoMem, BlkCells]
  rw [← hbp] at hWs ⊢
  have he32 : x.e < 2 ^ 32 := by
    have hwf := himg.wf2
    have har := himg.arena
    have hal' := har.len
    obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hdec
    obtain ⟨hs1, hs2⟩ := F2.Prove.F11.viewE_span hwf har hv
    try simp only [Handle] at hs1 hs2
    have hw3 := ConLecheX86.Prove.F11.words_e_ge v
    have hwu := ConLecheX86.Model.Node.words_le_units (.e v)
    have hcap := hwf.cap_le
    simp only [Handle]; omega
  have hbx32 : BitVec.setWidth 32 s.regs.rbx.toBitVec = BitVec.ofNat 32 x.e := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hbx]
  have hj4 : (s.regs.rcx.toBitVec * 4#64).toNat = 4 * j := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hf4 : (s.regs.r9.toBitVec * 4#64).toNat = 4 * x.b.found := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hbok1 : BlkOK true x.b := hmd ▸ hbok
  have hjlt : j < x.b.c := hjc
  have hj' : BitVec.toNat (s.regs.rcx.toBitVec * 4#64) / 4 = j := by rw [hj4]; omega
  have hf' : BitVec.toNat (s.regs.r9.toBitVec * 4#64) / 4 = x.b.found := by rw [hf4]; omega
  xrun hk
  ·
    have hFj : (x.b.F.getD (BitVec.toNat (s.regs.rcx.toBitVec * 4#64) / 4) 0#32 ==
        BitVec.setWidth 32 s.regs.rbx.toBitVec) = false := by assumption
    rw [hj', hbx32] at hFj
    have hFj' : (x.b.F.getD j 0#32).toNat ≠ x.e := by
      intro h
      have : x.b.F.getD j 0#32 = BitVec.ofNat 32 x.e := by
        rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [this] at hFj; simp at hFj
    have hrc1 : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hinv' : ∀ k, x.b.found ≤ k → k < j + 1 → (x.b.F.getD k 0#32).toNat ≠ x.e := by
      intro k h1 h2
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h | h
      · exact hinv k h1 h
      · subst h; exact hFj'
    have hne' : j + 1 ≠ x.b.c := by
      have h : (s.regs.rcx.toBitVec + 1#64 == s.regs.r8.toBitVec) = false := by assumption
      intro e
      exact absurd (BitVec.eq_of_toNat_eq (by rw [hrc1, hr8, e])) (beq_eq_false_iff_ne.mp h)
    xcut (Cut2.scan1 i ty (j + 1))
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hmd, hrc1, hr8, hr9, by omega, by omega, hinv'⟩
    · simp only [ArmMem, GoMem, BlkCells]
      rw [← hbp]
      xsep hm
    · omega
  ·
    have hFj : (x.b.F.getD (BitVec.toNat (s.regs.rcx.toBitVec * 4#64) / 4) 0#32 ==
        BitVec.setWidth 32 s.regs.rbx.toBitVec) = false := by assumption
    rw [hj', hbx32] at hFj
    have hFj' : (x.b.F.getD j 0#32).toNat ≠ x.e := by
      intro h
      have : x.b.F.getD j 0#32 = BitVec.ofNat 32 x.e := by
        rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [this] at hFj; simp at hFj
    have hrc1 : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hinv' : ∀ k, x.b.found ≤ k → k < j + 1 → (x.b.F.getD k 0#32).toNat ≠ x.e := by
      intro k h1 h2
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h | h
      · exact hinv k h1 h
      · subst h; exact hFj'
    have hjc' : j + 1 = x.b.c := by
      have h : s.regs.rcx.toBitVec + 1#64 = s.regs.r8.toBitVec := by assumption
      rw [← hrc1, h, hr8]
    xcut (Cut2.type i ty x.b)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hbok, ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, ?_⟩
      rw [hmd]; exact step1_none hbok1 (fun k h1 h2 => hinv' k h1 (by omega))
    · simp only [ArmMem, GoMem, BlkCells]
      rw [← hbp]
      xsep hm
    · omega
  ·
    have hFj : x.b.F.getD (BitVec.toNat (s.regs.rcx.toBitVec * 4#64) / 4) 0#32 =
        BitVec.setWidth 32 s.regs.rbx.toBitVec := by assumption
    rw [hj', hbx32] at hFj
    have hFj' : (x.b.F.getD j 0#32).toNat = x.e := by
      rw [hFj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he32]
    obtain ⟨hok', hgr', hdn'⟩ := step1_hit hbok1 hfj hjlt hFj'
    have hr91 : s.regs.r9.toBitVec + 1#64 = BitVec.ofNat 64 (x.b.found + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xcut (Cut2.type i ty (x.b.swap j x.e))
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, ?_, ?_, ?_⟩
      · rw [hmd]; exact hok'
      · rw [hmd]; exact hgr'
      · rw [hmd]; exact hdn'
    · simp only [ArmMem, GoMem, BlkCells, Blk.swap, swapF]
      rw [← hbp]
      rw [hj', hf', hbx32, hr91] at hm
      xsep hm
    · omega

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
