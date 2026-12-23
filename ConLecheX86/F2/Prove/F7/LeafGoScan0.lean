import ConLecheX86.F2.Prove.F7.LeafGoProof
import ConLecheX86.F2.Prove.F7.LeafGoCall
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

theorem mode_false {m : Bool} (h : BitVec.ofNat 64 m.toNat = 0#64) : m = false := by
  cases m
  · rfl
  · exact absurd h (by decide)

theorem mode_true {m : Bool} (h : (BitVec.ofNat 64 m.toNat == 0#64) = false) : m = true := by
  cases m
  · exact absurd h (by decide)
  · rfl

theorem ofNat_toNat_small {n : Nat} (h : n ≤ 1024) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; omega

theorem w32_toNat {r : BitVec 64} {e : Nat} (h : r.toNat = e) (he : e < 2 ^ 32) :
    (BitVec.setWidth 32 r).toNat = e := by
  rw [BitVec.toNat_setWidth, h]; omega

theorem w32_eq {r : BitVec 64} {e : Nat} (h : r.toNat = e) (he : e < 2 ^ 32) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 e := by
  apply BitVec.eq_of_toNat_eq; rw [w32_toNat h he, BitVec.toNat_ofNat]; omega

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
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h, BitVec.toNat_ofNat, BitVec.toNat_ofNat] <;> omega

variable [XHost]

theorem r_fvar {k : Nat} (hk : XInfixAt code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i ty : Nat) :
    (cuts2 N x R ra t).Region ((leafGoC N).Outcome 0 x R ra t) (.fvar i ty) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv⟩ := hpre
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hWs hSA
  have hWs' : WrOK s.regs.rbp.toBitVec 4120 := by rw [hbp]; exact hWs
  simp only [ArmMem, GoMem, BlkCells]
  rw [← hbp]
  obtain ⟨hFl, hc1024, hfc, hnd, hf0⟩ := id hbok
  xrun hk
  ·
    rename_i hmode _ hc
    have hm0 := mode_false hmode
    have hc0 : x.b.c = 0 := by
      have h := congrArg BitVec.toNat hc
      rw [ofNat_toNat_small hc1024] at h
      simpa using h.symm
    xcut (Cut2.app i ty)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm0, ofNat_toNat_small hc1024,
        fun k hk => absurd hk (by rw [hc0]; exact Nat.not_lt_zero k)⟩
    · simp only [ArmMem, GoMem, BlkCells]
      rw [← hbp]
      xsep hm
  ·
    rename_i hmode _ hc
    have hm0 := mode_false hmode
    have hc0 : 0 < x.b.c := by
      have h := ne_of_beq64 hc
      rw [ofNat_toNat_small hc1024] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
    xcut (Cut2.scan0 i ty 0)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm0, trivial, ofNat_toNat_small hc1024,
        hc0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · simp only [ArmMem, GoMem, BlkCells]
      rw [← hbp]
      xsep hm
  ·
    rename_i hmode hc
    have hm1 := mode_true hmode
    have hfc' : x.b.found = x.b.c := by
      have h := congrArg BitVec.toNat hc
      rwa [ofNat_toNat_small hc1024, ofNat_toNat_small (by omega)] at h
    xcut (Cut2.type i ty x.b)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hbok, ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, ?_⟩
      rw [hm1]
      exact step1_none (hm1 ▸ hbok) (fun k h1 h2 => absurd h2 (by omega))
    · simp only [ArmMem, GoMem, BlkCells]
      rw [← hbp]
      xsep hm
  ·
    rename_i hmode hc
    have hm1 := mode_true hmode
    have hfc' : x.b.found < x.b.c := by
      have h := ne_of_beq64 hc
      rw [ofNat_toNat_small hc1024, ofNat_toNat_small (by omega)] at h
      omega
    xcut (Cut2.scan1 i ty x.b.found)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm1, ofNat_toNat_small (by omega),
        ofNat_toNat_small hc1024, ofNat_toNat_small (by omega), Nat.le_refl _, hfc',
        fun k h1 h2 => absurd h2 (by omega)⟩
    · simp only [ArmMem, GoMem, BlkCells]
      rw [← hbp]
      xsep hm
    · omega

theorem r_scan0 {k : Nat} (hk : XInfixAt code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i ty j : Nat) :
    (cuts2 N x R ra t).Region ((leafGoC N).Outcome 0 x R ra t) (.scan0 i ty j) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm0, hrcx, hr8, hjc, hne⟩ := hpre
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hWs hSA
  have hWs' : WrOK s.regs.rbp.toBitVec 4120 := by rw [hbp]; exact hWs
  obtain ⟨hFl, hc1024, hfc, hnd, hf0⟩ := id hbok
  have hwf := himg.wf2
  have har := himg.arena
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hdec
  obtain ⟨hs1, hs2⟩ := F2.Prove.F11.viewE_span hwf har hv
  try simp only [Handle] at hs1 hs2
  have hcap := hwf.cap_le
  have hlen := har.len
  have hw3 := ConLecheX86.Prove.F11.words_e_ge v
  have hwu := ConLecheX86.Model.Node.words_le_units (.e v)
  have he32 : x.e < 2 ^ 32 := by simp only [Handle] at *; omega
  simp only [ArmMem, GoMem, BlkCells]
  rw [← hbp]
  have hjlt : j < x.b.c := hjc
  have h4 : (s.regs.rcx.toBitVec * 4#64).toNat = 4 * j := by
    rw [BitVec.toNat_mul, hrcx]; simp only [BitVec.toNat_ofNat]; omega
  have h4' : (s.regs.rcx.toBitVec * 4#64).toNat / 4 = j := by omega
  xrun hk
  ·
    rename_i hhit
    rw [h4'] at hhit
    have hF : (x.b.F.getD j 0#32).toNat = x.e := by rw [hhit]; exact w32_toNat hbx he32
    xcut (Cut2.type i ty x.b)
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hbok, ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, ?_⟩
      rw [hm0]; exact step0_found (by rw [← hm0]; exact hbok) hjlt hF
    · simp only [ArmMem, GoMem, BlkCells]
      rw [← hbp]
      xsep hm
    · omega
  ·
    rename_i hmiss hend
    rw [h4'] at hmiss
    have hF : (x.b.F.getD j 0#32).toNat ≠ x.e := by
      have := ne_of_beq32 hmiss; rwa [w32_toNat hbx he32] at this
    have hj1 : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
      rw [add1_eq hrcx (by omega), BitVec.toNat_ofNat]; omega
    have hne' := ne_of_beq64 hend
    rw [hj1, hr8] at hne'
    xcut (Cut2.scan0 i ty (j + 1))
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm0, hj1, hr8, by omega, scan_more hne hF⟩
    · simp only [ArmMem, GoMem, BlkCells]
      rw [← hbp]
      xsep hm
    · omega
  ·
    rename_i hmiss hend
    rw [h4'] at hmiss
    have hF : (x.b.F.getD j 0#32).toNat ≠ x.e := by
      have := ne_of_beq32 hmiss; rwa [w32_toNat hbx he32] at this
    have hj1 : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
      rw [add1_eq hrcx (by omega), BitVec.toNat_ofNat]; omega
    have hjc' : j + 1 = x.b.c := by rw [← hj1, hend, hr8]
    xcut (Cut2.app i ty)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm0, hr8, by rw [← hjc']; exact scan_more hne hF⟩
    · simp only [ArmMem, GoMem, BlkCells]
      rw [← hbp]
      xsep hm
    · omega

theorem r_append {k : Nat} (hk : XInfixAt code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i ty : Nat) :
    (cuts2 N x R ra t).Region ((leafGoC N).Outcome 0 x R ra t) (.app i ty) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, hm0, hr8, hne⟩ := hpre
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hWs hSA
  have hWs' : WrOK s.regs.rbp.toBitVec 4120 := by rw [hbp]; exact hWs
  obtain ⟨hFl, hc1024, hfc, hnd, hf0⟩ := id hbok
  obtain ⟨he32, -⟩ := e_bounds himg hdec
  simp only [ArmMem, GoMem, BlkCells]
  rw [← hbp]
  xrun hk
  ·
    xend
    exact go_end GiveUp.exhausted (by xn h14) (by xn h15) (by xn hdf)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      (any_absorb (any_absorb (any_absorb (any_frame hm))))
  ·
    rename_i hne1024
    have hc' : x.b.c < 1024 := by
      have h1 := ne_of_beq64 hne1024
      simp only [BitVec.toNat_ofNat] at h1
      omega
    have h4 : (s.regs.r8.toBitVec * 4#64).toNat = 4 * x.b.c := by
      rw [BitVec.toNat_mul, hr8]; simp only [BitVec.toNat_ofNat]; omega
    have h4' : (s.regs.r8.toBitVec * 4#64).toNat / 4 = x.b.c := by omega
    xrun hk
    obtain ⟨hok', hg', hd'⟩ := step0_append (by rw [← hm0]; exact hbok) he32 hne hc'
    xcut (Cut2.type i ty { F := x.b.F.set x.b.c (BitVec.ofNat 32 x.e), c := x.b.c + 1, found := x.b.found })
    · refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, h10, h11, hdf, hkept⟩, hstatic, hfv, ?_, ?_, ?_⟩
      · rw [hm0]; exact hok'
      · rw [hm0]; exact hg'
      · rw [hm0]; exact hd'
    · simp only [ArmMem, GoMem, BlkCells]
      rw [← hbp]
      rw [h4', w32_eq hbx he32, add1_eq hr8 hc'] at hm
      xsep hm

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
