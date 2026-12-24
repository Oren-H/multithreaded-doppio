import ConLecheX86.Prove.F1.PaIndBuildFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (Bnd Look lpCv lpTy lpCt lpRc end_mem wn Rsv namesR exprsR rawR TysAt CtsAt RcsAt TyAt CtAt RcAt ListAt CountsOK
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
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by lia), Nat.mod_eq_of_lt (show b < 2 ^ 64 by lia),
    Nat.mod_eq_of_lt (show c < 2 ^ 64 by lia),
    Nat.mod_eq_of_lt (show a + 2 ^ 16 * b + 2 ^ 32 * c < 2 ^ 64 by lia),
    Nat.mod_eq_of_lt (show b <<< 16 < 2 ^ 64 by rw [Nat.shiftLeft_eq]; lia),
    Nat.mod_eq_of_lt (show c <<< 32 < 2 ^ 64 by rw [Nat.shiftLeft_eq]; lia),
    Nat.or_comm (b <<< 16), Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt ha,
    ← Nat.shiftLeft_add_eq_or_of_lt (show b <<< 16 + a < 2 ^ 32 by rw [Nat.shiftLeft_eq]; lia),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  lia

omit [XHost] in
/-- The pad word and the callee's return cell below the four saved registers. -/
theorem pad16 (r : BitVec 64) :
    memRegion (r - 48#64) 16 = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 := by
  show memRegion _ (8 + 8) = _
  rw [memRegion_split (r - 48#64) 8 8 (by lia), show r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

set_option maxHeartbeats 4000000 in
theorem r_sum {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts x R ra t).Region (buildC.Outcome 48 x R ra t) (.sum j) := by
  xenter hk
  obtain ⟨hc, hj, hax, hcx, hdx, hlt⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc, a1, a2, a3⟩ := hc
  have hacc0 := hacc
  obtain ⟨hDA, hNM, hLR, hOW, hIW, hLW, hUW, -⟩ := hacc
  have hSW : WrOK (t.regs.rsp.toBitVec - 48#64) 56 := hstk.2
  have hrc := hin.rcs.1
  have hib := hin.ib64
  have hlrl := hin.lrl
  have hcxn : s.regs.rcx.toBitVec.toNat = x.ib.toNat + 8 * (x.oR + 15 * j) := by
    rw [hcx, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hLR' : RdOK s.regs.r13.toBitVec (8 * x.LR.length) := by
    rw [h13]; exact hLR
  simp only [Fr, buildC, DeclCells, IdCells, Bufs]
  rw [← h14]
  rw [← h13]
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hDA.1
  have hBB : WrOK x.d.bb (8 * x.d.bw.length) := hDA.2.2
  have F := fun (_ : Unit) => And.intro hj <| And.intro hax <| And.intro hcx <| And.intro hdx <| And.intro hlt <|
    And.intro hsp <| And.intro h13 <| And.intro h14 <| And.intro h15 <| And.intro hdf <| And.intro hkept <|
    And.intro hal <| And.intro hstk <| And.intro hin <| And.intro hacc0 <| And.intro a1 <| And.intro a2 <|
    And.intro a3 <| And.intro hrc <| And.intro hib hcxn
  by_cases hjl : j < x.rcs.length
  · have hdx0 : s.regs.rdx.toBitVec ≠ 0#64 := fun h => by rw [h] at hdx; simp at hdx; lia
    have hcw : (s.regs.rcx.toBitVec + 104#64 - x.ib).toNat = 8 * (x.oR + 15 * j + 13) := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hcR : RdOK s.regs.rcx.toBitVec 120 := hIW.within (by simp only [BitVec.toNat_sub]; lia)
    have G := And.intro hcw (show x.oR + 15 * j + 15 ≤ x.IW.length by lia)
    clear hj hax hcx hdx hlt hsp h13 h14 h15 hdf hkept hal hstk hin hacc0 a1 a2 a3 hrc hib hcxn hcw hlrl hSW hDA hNM
      hLR hOW hIW hLW hUW hLR' hS hBB
    xrun hk
    · obtain ⟨-, -, -, -, -, -, -, h14, h15, hdf, hkept, -⟩ := F ()
      xend
      exact Or.inr ⟨⟨GiveUp.decline, h14, h15, hdf, hkept⟩, give_mem (by simp only [← SepProp.sepConj_assoc] at hm; exact hm)⟩
    · rename_i hb
      have hidx : (s.regs.rcx.toBitVec + 104#64 - x.ib).toNat / 8 = x.oR + 15 * j + 13 := by lia
      rw [hidx] at hb
      xcut (.sum (j + 1))
      · rw [hidx]
        clear G hdx0 hcR
        obtain ⟨hj, hax, hcx, hdx, hlt, hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0, a1, a2, a3, hrc, hib,
          hcxn⟩ := F ()
        have hru := (hin.rules j hjl).1
        have hb' := congrArg BitVec.toNat hb
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at hb'
        have hr32 : x.rcs[j].rules.length < 2 ^ 32 := by simp only [wn] at hru; lia
        have hle := rulesBefore_le x j hlt hj
        have hsucc := rulesBefore_succ x hjl
        refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, hjl, ?_, ?_, ?_, ?_⟩
        · simp only [wn] at hru
          rw [BitVec.toNat_add, hsucc, hax, hru]; lia
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        · intro j' h1 h2
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
          · exact hlt j' h h2
          · subst h; exact hr32
      · obtain ⟨-, -, -, -, -, -, h13, h14, -⟩ := F ()
        simp only [Fr, buildC, DeclCells, IdCells, Bufs]
        rw [← h14, ← h13]
        xsep hm
      · lia
  · have hjn : j = x.rcs.length := by lia
    subst hjn
    have hdx0 : s.regs.rdx.toBitVec = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; lia
    have hSW' : WrOK s.regs.rsp.toBitVec 8 := hSW.within (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have htle := hin.decls.tle
    have hbl := hin.decls.blen
    have hb32 := hin.decls.bcap32
    have G := And.intro hlrl <| And.intro htle <| And.intro hbl hb32
    rw [pad16, ← hsp]
    clear hj hax hcx hdx hlt hsp h13 h14 h15 hdf hkept hal hstk hin hacc0 a1 a2 a3 hrc hib hcxn hlrl hSW hDA hNM
      hLR hOW hIW hLW hUW htle hbl hb32
    xstep 3
    rotate_left
    · exfalso; rename_i hb; simp [hdx0] at hb
    clear hdx0
    xrun hk
    · obtain ⟨-, -, -, -, -, -, -, h14, h15, hdf, hkept, -⟩ := F ()
      xend
      exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩,
        give_mem (by simp only [← SepProp.sepConj_assoc] at hm; exact hm)⟩
    · rename_i hja _ _ _ _ _ _
      have hV : BitVec.ofNat 64 x.d.top +
          (s.regs.rax.toBitVec + (x.LR.getD 7 0#64 + (x.LR.getD 5 0#64 + x.LR.getD 3 0#64)) * 2#64 +
            (s.regs.rax.toBitVec + (x.LR.getD 7 0#64 + (x.LR.getD 5 0#64 + x.LR.getD 3 0#64)) * 2#64) + 1#64) =
          BitVec.ofNat 64 (x.d.top + nW x) := by
        obtain ⟨-, hax, -, -, hlt, -, -, -, -, -, -, -, -, hin, -, a1, a2, a3, -⟩ := F ()
        have hw3 := hin.w3
        have hw5 := hin.w5
        have hw7 := hin.w7
        have hle := rulesBefore_le x x.rcs.length hlt (Nat.le_refl _)
        clear hin hlt hja F
        apply BitVec.eq_of_toNat_eq
        rw [hw3, hw5, hw7]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hax, nW]
        lia
      have hroom : x.d.top + nW x ≤ x.d.bcap := by
        obtain ⟨-, -, -, -, hlt, -, -, -, -, -, -, -, -, -, -, a1, a2, a3, -⟩ := F ()
        have hle := rulesBefore_le x x.rcs.length hlt (Nat.le_refl _)
        have hnW : nW x ≤ 2 ^ 50 := by clear G; simp only [nW]; lia
        rw [hV] at hja
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at hja
        clear hV hlt F
        lia
      have hnW1 : 1 ≤ nW x := by simp only [nW]; lia
      have hi0 : (BitVec.ofNat 64 x.d.top * 8#64).toNat = 8 * x.d.top := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
      have hdR : WrOK (x.d.bb + BitVec.ofNat 64 x.d.top * 8#64) 8 := hBB.within (by
        rw [show x.d.bb + BitVec.ofNat 64 x.d.top * 8#64 - x.d.bb = BitVec.ofNat 64 x.d.top * 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hi0]
        lia)
      have G' := And.intro G <| And.intro hi0 <| And.intro hroom hnW1
      have F' := fun (_ : Unit) => hV
      clear G hi0 hroom hnW1 hja hV
      xrun hk
      have hi0 : (BitVec.ofNat 64 x.d.top * 8#64).toNat / 8 = x.d.top := by lia
      obtain ⟨⟨hlrl, htle, hbl, hb32⟩, -, hroom, hnW1⟩ := G'
      have hV := F' ()
      xcut (.ty 0 (x.d.bw.set x.d.top (hdr x)) (x.d.top + nW x))
      · obtain ⟨-, hax, -, -, hlt, hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0, a1, a2, a3, -, -, -⟩ := F ()
        refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, fun j' hj' => hlt j' hj' hj',
          Nat.zero_le _, by simp only [hin.w3, BitVec.toNat_ofNat]; lia,
          by simp only [hin.w2], ?_, [], rfl, rfl,
          by rw [List.length_set]; exact hbl, BlkKeep.set (Nat.le_refl _) (hdr x), ?_, Nat.le_refl _, hroom,
          trivial, trivial⟩
        · apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, mpos, Width.bits]; lia
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (show x.d.top < x.d.bw.length by lia),
            Option.getD_some]
      · obtain ⟨-, -, -, -, -, hsp, h13, h14, -, -, -, -, -, hin, -, a1, a2, a3, -⟩ := F ()
        have hH : x.LR.getD 5 0#64 <<< 16 ||| x.LR.getD 7 0#64 <<< 32 ||| x.LR.getD 3 0#64 = hdr x := by
          rw [hin.w3, hin.w5, hin.w7]; exact hdr_eq a1 a2 a3
        simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
        rw [← h14, ← h13, ← hsp]
        rw [hV, hH, hi0] at hm
        xsep hm
      · show 2 ^ 59 + (x.tys.length - 0) < 2 ^ 60 + (x.rcs.length - x.rcs.length)
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a1, -⟩ := F ()
        lia

end ConLecheX86.Prove.F1.PaIndBuild
