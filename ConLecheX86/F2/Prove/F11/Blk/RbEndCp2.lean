import ConLecheX86.F2.Prove.F11.Blk.RbLoopCp2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC)
open ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.F2.Prove.F11.Blk.RbCut
open_if_ns ConLecheX86.Prove.F11.Blk.RbCut ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-- `movzwl %ax, %ebp` after `shrq $16` of the BLOCK entry's header word: the CTOR count. -/
theorem cge_nC_ebp (x : RbA) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 ((x.b.bw.drop x.o).getD 0 0#64 >>> 16))) =
      BitVec.ofNat 64 (x.nC - 0) := by
  rw [getD_drop64, Nat.add_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [RbA.nC, RbA.hw, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, Nat.sub_zero]
  lia

section Region
variable [XHost] (T : TierI) (nd : Nat)

set_option maxHeartbeats 8000000 in
theorem r_cpEnd {k : Nat} (hk : XInfixAt RbCode.code k) (a : IArgs T RbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (ns : List Nat) (w : W T) :
    (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.cpEnd ns w) := by
  xenter hk
  have h13 := hpre.r13
  have hargs := hpre.ent.1
  have hacc := hpre.ent.2
  simp only [readBlockIC, ibC, rbSig, RbA.regs] at hargs hacc
  obtain ⟨-, -, ⟨⟨-, -, -, hnPd, hblk, htop, hbbw, -⟩, -⟩, -, -, -, hneed, -⟩ := hargs
  obtain ⟨-, -, ⟨hBr, hSr⟩, hsa⟩ := hacc
  have hTn := t.regs.rsp.toBitVec.isLt
  have hspT : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 := by rw [hpre.sp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ⟨hr72, hw72⟩ := StackArea.guard (slack := 72) hsa (by lia)
  rw [← hspT, show 72 + 8 = 80 from rfl] at hr72 hw72
  have hnCl : a.a.nC < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have ho := rbc_hdr_lt hblk
  have hlt : (a.a.b.bw.take a.a.o).length = a.a.o := by rw [List.length_take]; lia
  have hd0 : 0 < (a.a.b.bw.drop a.a.o).length := by rw [List.length_drop]; lia
  have hra : RdOK a.a.a (8 * (a.a.b.bw.drop a.a.o).length) := by
    rw [List.length_drop]; exact hBr.sub _ _ (by lia)
  simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells]
  rw [wordsRO_split a.a.b.bb a.a.b.bw a.a.o, hlt, show a.a.b.bb + BitVec.ofNat 64 (8 * a.a.o) = a.a.a from rfl]
  have hph : ph = 2 ^ 17 := rfl
  xrun hk
  xcut (.cl 0 ns w)
  · refine { hpre with le := Nat.zero_le _, rbp := ?_, r12 := ?_, cl := ?_ }
    · exact cge_nC_ebp a.a
    · exact h13
    · unfold ClUpTo; simp
  · simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells]
    rw [wordsRO_split a.a.b.bb a.a.b.bw a.a.o, hlt, show a.a.b.bb + BitVec.ofNat 64 (8 * a.a.o) = a.a.a from rfl]
    xsep hm
  · lia
end Region

end ConLecheX86.F2.Prove.F11.Blk.RbCut
