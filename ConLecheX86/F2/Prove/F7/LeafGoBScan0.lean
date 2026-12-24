import ConLecheX86.F2.Prove.F7.LeafGoBProof
import ConLecheX86.F2.Prove.F7.LeafGoBCall
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardBC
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

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProofB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.LeafB

theorem ofNat_toNat_small {n : Nat} (h : n ≤ 1024) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; lia

theorem w32_toNat {r : BitVec 64} {e : Nat} (h : r.toNat = e) (he : e < 2 ^ 32) :
    (BitVec.setWidth 32 r).toNat = e := by
  rw [BitVec.toNat_setWidth, h]; lia

theorem w32_eq {r : BitVec 64} {e : Nat} (h : r.toNat = e) (he : e < 2 ^ 32) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 e := by
  apply BitVec.eq_of_toNat_eq; rw [w32_toNat h he, BitVec.toNat_ofNat]; lia

theorem ne_of_beq64 {a b : BitVec 64} (h : (a == b) = false) : a.toNat ≠ b.toNat :=
  fun h' => absurd (BitVec.eq_of_toNat_eq h') (beq_eq_false_iff_ne.mp h)

theorem ne_of_beq32 {a b : BitVec 32} (h : (a == b) = false) : a.toNat ≠ b.toNat :=
  fun h' => absurd (BitVec.eq_of_toNat_eq h') (beq_eq_false_iff_ne.mp h)

theorem scan_more {F : List (BitVec 32)} {e j : Nat} (h : ∀ k, k < j → (F.getD k 0#32).toNat ≠ e)
    (hj : (F.getD j 0#32).toNat ≠ e) : ∀ k, k < j + 1 → (F.getD k 0#32).toNat ≠ e := by
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
  · exact h k hk
  · exact hj

theorem add1_eq {r : BitVec 64} {n : Nat} (h : r.toNat = n) (hn : n < 1024) :
    r + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h, BitVec.toNat_ofNat, BitVec.toNat_ofNat] <;> lia

variable [XHost]

theorem r_fvar {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i ty : Nat) :
    (cuts2 N x R ra t).Region ((leafGoC N).Outcome 0 x R ra t) (.fvar i ty) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv⟩ := hpre
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11, hmd⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hWs hSA
  have hWs' : WrOK s.regs.rbp.toBitVec 4120 := by rw [hbp]; exact hWs
  simp only [ArmMem, GoMem, hmd, BlkCells]
  rw [← hbp]
  obtain ⟨hFl, hc1024, hnd⟩ := id hbok
  xrun hk
  ·
    rename_i hc
    have hm0 := hmd
    have hc0 : x.b.c = 0 := by
      have h := congrArg BitVec.toNat hc
      rw [ofNat_toNat_small hc1024] at h
      simpa using h.symm
    xcut (Cut2.app i ty)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm0, ofNat_toNat_small hc1024,
        fun k hk => absurd hk (by rw [hc0]; exact Nat.not_lt_zero k)⟩
    · simp only [ArmMem, GoMem, hmd, BlkCells]
      rw [← hbp]
      xsep hm
  ·
    rename_i hc
    have hm0 := hmd
    have hc0 : 0 < x.b.c := by
      have h := ne_of_beq64 hc
      rw [ofNat_toNat_small hc1024] at h
      simp only [BitVec.toNat_ofNat] at h
      lia
    xcut (Cut2.scan0 i ty 0)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm0, trivial, ofNat_toNat_small hc1024,
        hc0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · simp only [ArmMem, GoMem, hmd, BlkCells]
      rw [← hbp]
      xsep hm

theorem r_scan0 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i ty j : Nat) :
    (cuts2 N x R ra t).Region ((leafGoC N).Outcome 0 x R ra t) (.scan0 i ty j) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm0, hrcx, hr8, hjc, hne⟩ := hpre
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11, hmd⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hWs hSA
  have hWs' : WrOK s.regs.rbp.toBitVec 4120 := by rw [hbp]; exact hWs
  obtain ⟨hFl, hc1024, hnd⟩ := id hbok
  have hwf := himg.wf2
  have har := himg.arena
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hdec
  obtain ⟨hs1, hs2⟩ := F2.Prove.F11.viewE_span hwf har hv
  try simp only [Handle] at hs1 hs2
  have hcap := hwf.cap_le
  have hlen := har.len
  have hw3 := ConLecheX86.Prove.F11.words_e_ge v
  have hwu := ConLecheX86.Model.Node.words_le_units (.e v)
  have he32 : x.e < 2 ^ 32 := by simp only [Handle] at *; lia
  simp only [ArmMem, GoMem, hmd, BlkCells]
  rw [← hbp]
  have hjlt : j < x.b.c := hjc
  have h4 : (s.regs.rcx.toBitVec * 4#64).toNat = 4 * j := by
    rw [BitVec.toNat_mul, hrcx]; simp only [BitVec.toNat_ofNat]; lia
  have h4' : (s.regs.rcx.toBitVec * 4#64).toNat / 4 = j := by lia
  xrun hk
  ·
    rename_i hhit
    rw [h4'] at hhit
    have hF : (x.b.F.getD j 0#32).toNat = x.e := by rw [hhit]; exact w32_toNat hbx he32
    xcut (Cut2.type i ty x.b)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hbok, ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, ?_⟩
      rw [hm0]; exact step0_found (by rw [← hm0]; exact hbok) hjlt hF
    · simp only [ArmMem, GoMem, hmd, BlkCells]
      rw [← hbp]
      xsep hm
    · lia
  ·
    rename_i hmiss hend
    rw [h4'] at hmiss
    have hF : (x.b.F.getD j 0#32).toNat ≠ x.e := by
      have := ne_of_beq32 hmiss; rwa [w32_toNat hbx he32] at this
    have hj1 : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
      rw [add1_eq hrcx (by lia), BitVec.toNat_ofNat]; lia
    have hne' := ne_of_beq64 hend
    rw [hj1, hr8] at hne'
    xcut (Cut2.scan0 i ty (j + 1))
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm0, hj1, hr8, by lia, scan_more hne hF⟩
    · simp only [ArmMem, GoMem, hmd, BlkCells]
      rw [← hbp]
      xsep hm
    · lia
  ·
    rename_i hmiss hend
    rw [h4'] at hmiss
    have hF : (x.b.F.getD j 0#32).toNat ≠ x.e := by
      have := ne_of_beq32 hmiss; rwa [w32_toNat hbx he32] at this
    have hj1 : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
      rw [add1_eq hrcx (by lia), BitVec.toNat_ofNat]; lia
    have hjc' : j + 1 = x.b.c := by rw [← hj1, hend, hr8]
    xcut (Cut2.app i ty)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm0, hr8, by rw [← hjc']; exact scan_more hne hF⟩
    · simp only [ArmMem, GoMem, hmd, BlkCells]
      rw [← hbp]
      xsep hm
    · lia

theorem r_append {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i ty : Nat) :
    (cuts2 N x R ra t).Region ((leafGoC N).Outcome 0 x R ra t) (.app i ty) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm0, hr8, hne⟩ := hpre
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11, hmd⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hWs hSA
  have hWs' : WrOK s.regs.rbp.toBitVec 4120 := by rw [hbp]; exact hWs
  obtain ⟨hFl, hc1024, hnd⟩ := id hbok
  obtain ⟨he32, -⟩ := e_bounds himg hdec
  simp only [ArmMem, GoMem, hmd, BlkCells]
  rw [← hbp]
  xrun hk
  ·
    xend
    exact go_end GiveUp.exhausted (by xn h14) (by xn h15) (by xn hdf)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      (ConLecheX86.F2.Prove.F7.IotaB.LeafB.any_absorb (ConLecheX86.F2.Prove.F7.IotaB.LeafB.any_absorb (ConLecheX86.F2.Prove.F7.IotaB.LeafB.any_absorb (ConLecheX86.F2.Prove.F7.IotaB.LeafB.any_frame hm))))
  ·
    rename_i hne1024
    have hc' : x.b.c < 1024 := by
      have h1 := ne_of_beq64 hne1024
      simp only [BitVec.toNat_ofNat] at h1
      lia
    have h4 : (s.regs.r8.toBitVec * 4#64).toNat = 4 * x.b.c := by
      rw [BitVec.toNat_mul, hr8]; simp only [BitVec.toNat_ofNat]; lia
    have h4' : (s.regs.r8.toBitVec * 4#64).toNat / 4 = x.b.c := by lia
    xrun hk
    obtain ⟨hok', hg', hd'⟩ := step0_append (by rw [← hm0]; exact hbok) he32 hne hc'
    xcut (Cut2.type i ty { F := x.b.F.set x.b.c (BitVec.ofNat 32 x.e), c := x.b.c + 1 })
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, ?_, ?_, ?_⟩
      · rw [hm0]; exact hok'
      · rw [hm0]; exact hg'
      · rw [hm0]; exact hd'
    · simp only [ArmMem, GoMem, hmd, BlkCells]
      rw [← hbp]
      rw [h4', w32_eq hbx he32, add1_eq hr8 hc'] at hm
      xsep hm

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProofB
