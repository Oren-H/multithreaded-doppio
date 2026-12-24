import ConLecheX86.F2.Prove.F9.CrCompound
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.F9.CrCode
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc IsPlace Place keyP numW oWn wnWords)
open ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

theorem off_small {i : Place} (hi : IsPlace i) : i.off.toNat < 2 ^ 31 ∨ (2 ^ 64 - 2 ^ 31 ≤ i.off.toNat ∧ i.off.toNat ≤ 2 ^ 64 - 2) := by
  cases i with
  | own j =>
    have h : j < 131072 := hi
    left; show (BitVec.ofNat 64 (2 * j)).toNat < _; rw [BitVec.toNat_ofNat]; lia
  | far p =>
    have h : p < 16384 + 8388608 := hi
    show (ConLecheX86.Hand.Kept.WkTab.wkOff p).toNat < _ ∨ _ ≤ (ConLecheX86.Hand.Kept.WkTab.wkOff p).toNat ∧ (ConLecheX86.Hand.Kept.WkTab.wkOff p).toNat ≤ _
    unfold ConLecheX86.Hand.Kept.WkTab.wkOff ConLecheX86.Hand.Kept.WkTab.wkFront
    split
    · right; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
    · left; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia

theorem and_m2 (y : BitVec 64) : (y &&& 18446744073709551614#64).toNat = 2 * (y.toNat / 2) := by
  rw [BitVec.toNat_and, show (18446744073709551614#64).toNat = (2 ^ 63 - 1) <<< 1 by decide, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  lia

theorem place_pack {i : Place} (hi : IsPlace i) {e : BitVec 64} (he : e.toNat < 2 ^ 32) : (packW i.off e).sshiftRight 31 &&& 18446744073709551614#64 = i.off := by
  have h2 := off_even i
  have hs := off_small hi
  generalize i.off = o at h2 hs ⊢
  have hp : (packW o e).toNat = (o.toNat * 2 ^ 31 % 2 ^ 64 + e.toNat) % 2 ^ 64 := by
    unfold packW; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  apply BitVec.eq_of_toNat_eq
  rw [and_m2]
  rcases hs with hs | ⟨hs1, hs2⟩
  · have hm : (packW o e).msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt, hp]; lia
    rw [BitVec.sshiftRight_eq_of_msb_false hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hp]
    lia
  · have hm : (packW o e).msb = true := by rw [BitVec.msb_eq_true_iff_two_mul_ge, hp]; lia
    rw [BitVec.sshiftRight_eq_of_msb_true hm, BitVec.toNat_not, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_not, hp]
    lia

variable [XHost]

def PutRest (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    (StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R

omit [XHost] in
theorem mem1_eq (x : GArgs) (R : SepProp) (ra : Int64) (t : MachineData) (nst : NumSt) (f : Nat) : Mem1 x R ra t nst f = NumCells x.S nst ∗ PutRest x R ra t f := by
  unfold Mem1 CrCells PutRest
  generalize NumCells x.S nst = N
  ac_rfl

set_option maxHeartbeats 2000000 in
theorem r_markB {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : GArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) (nst : NumSt) (f : Nat) :
    (cuts ans x R ra t).Region (OutC ans x R ra t) (.mark v nst f) := by
  xenter hk
  obtain ⟨⟨hrs, hbx1, h121, h131, h141, h151, ⟨i, hi, hbp⟩, hdi0, hdf, hkept⟩, hent, hv, hans, haok⟩ := hpre
  obtain ⟨⟨h14, h15, h12, hdi, hok, hrep, -, hhs, hspec, -, hlo, hf64⟩,
    ⟨hsacc, heacc, hrH, hrL, hwN, hsa⟩, hal16, hlim, hretT⟩ := id hent
  have hmo : MOK ans nst := haok.1.1
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h141]; exact h14
  have hh32 := live_lt hok hv
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo8 : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hrs.symm
  have hR : RdOK s.regs.rsp.toBitVec 16 := by
    have := (StackArea.guard (slack := 8) hsa (by lia)).2
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec from e1] at this
    exact RdOK.of_wr this
  have hrN : RdOK (x.S + 3640#64) 4 := RdOK.of_wr (hsacc.state.sub 3640 4 (by decide))
  rw [← h14s] at hrN hwN
  rw [mem1_eq, ← h14s]
  have hrd : X86WP.MemRd (Satisfies (NumCells s.regs.r14.toBitVec nst ∗ PutRest x R ra t f)) (s.regs.r14.toBitVec + 3640#64) .W32 (numW nst.num) :=
    MemRd.of_pts32 (Entails.of_eq (by unfold NumCells; rw [sepConj_assoc]))
  have hnode : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec) = t.regs.rdi.toBitVec := by
    rw [hbp]; exact nodeW_pack i (by rw [hdi0]; exact hh32)
  have hplace : s.regs.rbp.toBitVec.sshiftRight 31 &&& 18446744073709551614#64 = i.off := by
    rw [hbp]; exact place_pack hi (by rw [hdi0]; exact hh32)
  have hkey : BitVec.setWidth 64 (numW nst.num) <<< 32 + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec) = keyP x.h 0 nst.num := by
    rw [hnode]; unfold Wn.numW; exact Wn.keyP_reg0 hmo.pos hmo.ok.num hh32 hdi0
  xstep 9
  rw [hkey, hplace]
  refine Wn.Key.wpS_putK (S := s.regs.r14.toBitVec) (c := nst) (i := i) (F := PutRest x R ra t f) rfl hmo.ok hi rfl hwN.1 hwN.2.2 (Entails.refl _) ?_
  show wpS _ _ _ _ (Satisfies (NumCells s.regs.r14.toBitVec (Wn.Key.putK nst i (keyP x.h 0 nst.num) _) ∗ _))
  generalize hc' : Wn.Key.putK nst i (keyP x.h 0 nst.num) _ = c'
  have haok' : AOKf ans x c' f := by
    subst hc'
    exact ⟨⟨hmo.put hi hh32 hans _, haok.1.2.trans (SameNum.put _ _ _ _)⟩, haok.2⟩
  unfold PutRest
  rw [e1, e0]
  xrun hk
  xend
  refine cr_ret1 (b := true) hlo8 (by show s.regs.rsp.toBitVec + 16#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf ⟨hbx1, rfl, h121, h131, h141, h151⟩ hkept haok' hans rfl ?_
  rw [mem1_eq, ← h14s]
  unfold PutRest
  rw [e1, e0]
  xsep hm

end ConLecheX86.F2.Prove.F9.Cr
