import ConLecheX86.Prove.F1.PaIndBuildFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem wn Rsv namesR exprsR rawR TysAt CtsAt RcsAt TyAt CtAt RcAt ListAt CountsOK
  OptBoolAt flagsMask)

namespace ConLecheX86.Prove.F1.PaIndBuild

open ConLecheX86.Prove.F1.Apply

variable [XHost]

omit [XHost] in
/-- The header word as the code builds it (`nC << 16 | nR << 32 | nT`). -/
theorem hdr_eq {a b c : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (hc : c < 2 ^ 16) :
    (BitVec.ofNat 64 b <<< 16 ||| BitVec.ofNat 64 c <<< 32 ||| BitVec.ofNat 64 a) =
      BitVec.ofNat 64 (a + 2 ^ 16 * b + 2 ^ 32 * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a + 2 ^ 16 * b + 2 ^ 32 * c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b <<< 16 < 2 ^ 64 by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show c <<< 32 < 2 ^ 64 by rw [Nat.shiftLeft_eq]; omega),
    Nat.or_comm (b <<< 16), Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt ha,
    ← Nat.shiftLeft_add_eq_or_of_lt (show b <<< 16 + a < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

omit [XHost] in
/-- The pad word and the callee's return cell below the four saved registers. -/
theorem pad16 (r : BitVec 64) :
    memRegion (r - 48#64) 16 = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 := by
  show memRegion _ (8 + 8) = _
  rw [memRegion_split (r - 48#64) 8 8 (by omega), show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 by bv_omega]

set_option maxHeartbeats 4000000 in
theorem r_sum {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts x R ra t).Region (buildC.Outcome 48 x R ra t) (.sum j) := by
  xenter hk
  obtain ⟨hc, hj, hax, hcx, hdx, hlt⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc, a1, a2, a3⟩ := hc
  have hacc0 := hacc
  obtain ⟨hDA, hNM, hLR, hOW, hIW, hLW, hUW⟩ := hacc
  have hSW : WrOK (t.regs.rsp.toBitVec - 48#64) 56 := hstk.2
  have hrc := hin.rcs.1
  have hib := hin.ib64
  have hlrl := hin.lrl
  have hcxn : s.regs.rcx.toBitVec.toNat = x.ib.toNat + 8 * (x.oR + 15 * j) := by
    rw [hcx, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hLR' : RdOK s.regs.r13.toBitVec (8 * x.LR.length) := by
    rw [h13]; exact hLR
  simp only [Fr, buildC, DeclCells, IdCells, Bufs]
  rw [← h14]
  rw [← h13]
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hDA.1
  have hBB : WrOK x.d.bb (8 * x.d.bw.length) := hDA.2.2
  by_cases hjl : j < x.rcs.length
  · xrun hk
    · xend
      exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩, give_mem (by simp only [← SepProp.sepConj_assoc] at hm; exact hm)⟩
    · rename_i hb
      have hidx : (s.regs.rcx.toBitVec + 104#64 - x.ib).toNat / 8 = x.oR + 15 * j + 13 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hidx] at hb
      have hru := (hin.rules j hjl).1
      have hb' := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at hb'
      have hr32 : x.rcs[j].rules.length < 2 ^ 32 := by simp only [wn] at hru; omega
      have hle := rulesBefore_le x j hlt hj
      have hsucc := rulesBefore_succ x hjl
      xcut (.sum (j + 1))
      · rw [hidx]
        refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, hjl, ?_, ?_, ?_, ?_⟩
        · simp only [wn] at hru
          rw [BitVec.toNat_add, hsucc, hax, hru]; omega
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        · intro j' h1 h2
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
          · exact hlt j' h h2
          · subst h; exact hr32
      · simp only [Fr, buildC, DeclCells, IdCells, Bufs]
        rw [← h14, ← h13]
        xsep hm
      · omega
    · exfalso; rename_i hb; rw [hb] at hdx; simp at hdx; omega
  · xrun hk
    · exfalso; rename_i hb
      have : s.regs.rdx.toBitVec = 0#64 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
      simp [this] at hb
    · have hSW' : WrOK s.regs.rsp.toBitVec 8 := hSW.within (by rw [hsp]; bv_omega)
      have hjn : j = x.rcs.length := by omega
      subst hjn
      have hw3 := hin.w3
      have hw5 := hin.w5
      have hw7 := hin.w7
      have hle := rulesBefore_le x x.rcs.length hlt (Nat.le_refl _)
      have hb32 := hin.decls.bcap32
      have htle := hin.decls.tle
      have hbl := hin.decls.blen
      have hnW : nW x ≤ 2 ^ 50 := by simp only [nW]; omega
      have hnW1 : 1 ≤ nW x := by simp only [nW]; omega
      have hV : BitVec.ofNat 64 x.d.top +
          (s.regs.rax.toBitVec + (x.LR.getD 7 0#64 + (x.LR.getD 5 0#64 + x.LR.getD 3 0#64)) * 2#64 +
            (s.regs.rax.toBitVec + (x.LR.getD 7 0#64 + (x.LR.getD 5 0#64 + x.LR.getD 3 0#64)) * 2#64) + 1#64) =
          BitVec.ofNat 64 (x.d.top + nW x) := by
        apply BitVec.eq_of_toNat_eq
        rw [hw3, hw5, hw7]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hax, nW]
        omega
      have hH : x.LR.getD 5 0#64 <<< 16 ||| x.LR.getD 7 0#64 <<< 32 ||| x.LR.getD 3 0#64 = hdr x := by
        rw [hw3, hw5, hw7]; exact hdr_eq a1 a2 a3
      rw [pad16, ← hsp]
      xrun hk
      · xend
        exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩,
          give_mem (by simp only [← SepProp.sepConj_assoc] at hm; exact hm)⟩
      · rename_i hja _ _ _ _ _ _
        rw [hV] at hja
        have hroom : x.d.top + nW x ≤ x.d.bcap := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at hja
          omega
        have htop32 : x.d.top < 2 ^ 32 := by omega
        xrun hk
        have hi0 : (BitVec.ofNat 64 x.d.top * 8#64).toNat / 8 = x.d.top := by
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
        xcut (.ty 0 (x.d.bw.set x.d.top (hdr x)) (x.d.top + nW x))
        · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, fun j' hj' => hlt j' hj' hj',
            Nat.zero_le _, by simp only [hw3, BitVec.toNat_ofNat]; omega,
            by simp only [hin.w2], ?_, [], rfl, rfl,
            by rw [List.length_set]; exact hbl, BlkKeep.set (Nat.le_refl _) (hdr x), ?_, Nat.le_refl _, hroom,
            trivial, trivial⟩
          · apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, mpos, Width.bits]; omega
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (show x.d.top < x.d.bw.length by omega),
              Option.getD_some]
        · simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
          rw [← h14, ← h13, ← hsp]
          rw [hV, hH, hi0] at hm
          xsep hm
        · show 2 ^ 59 + (x.tys.length - 0) < 2 ^ 60 + (x.rcs.length - x.rcs.length); omega

end ConLecheX86.Prove.F1.PaIndBuild
