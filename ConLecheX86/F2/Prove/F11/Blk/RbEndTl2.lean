import ConLecheX86.F2.Prove.F11.Blk.RbEndCp2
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

/-- `movl 0(%rbx), %eax; imulq $32; leaq 8(%r12,%rax)` with `r12` the entry and `SH_K = nT`: CTOR record 0. -/
theorem cge_ctorA0 {T : TierI} (a : IArgs T RbA) {h0 : BitVec 64} (hk : (BitVec.setWidth 32 h0).toNat = a.a.nT) :
    a.a.a + BitVec.setWidth 64 (BitVec.setWidth 32 h0) * 32#64 + 8#64 = ctorA a 0 := by
  have hk' : h0.toNat % 2 ^ 32 = a.a.nT := by simpa only [BitVec.toNat_setWidth] using hk
  have hnT : a.a.nT < 2 ^ 16 := Nat.mod_lt _ (by decide)
  simp only [ctorA]
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := h0.toNat % 2 ^ 32) (by lia), hk']
  lia

section Region
variable [XHost] (T : TierI) (nd : Nat)

set_option maxHeartbeats 8000000 in
theorem r_tlEnd {k : Nat} (hk : XInfixAt RbCode.code k) (a : IArgs T RbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (ns : List Nat) (w : W T) :
    (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.tlEnd ns w) := by
  xenter hk
  have hrbx := hpre.rbx
  have hhl : w.hdr.length = 9 := hpre.hdr.len
  have hk0 := hpre.hdr.k
  have hargs := hpre.ent.1
  have hacc := hpre.ent.2
  simp only [readBlockIC, ibC, rbSig, RbA.regs] at hargs hacc
  obtain ⟨-, -, ⟨⟨-, -, -, hnPd, hblk, htop, hbbw, -⟩, -⟩, -, -, -, hneed, -⟩ := hargs
  obtain ⟨-, ⟨-, -, -, hRw⟩, ⟨hBr, hSr⟩, hsa⟩ := hacc
  have hTn := t.regs.rsp.toBitVec.isLt
  have hspT : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 := by rw [hpre.sp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ⟨hr72, hw72⟩ := StackArea.guard (slack := 72) hsa (by lia)
  rw [← hspT, show 72 + 8 = 80 from rfl] at hr72 hw72
  have hroom := hpre.room
  have hhA : RdOK s.regs.rbx.toBitVec 72 := by
    rw [hrbx]; apply RdOK.within_wr hRw; simp only [hA, BitVec.sub_self, BitVec.toNat_zero]
    have := hroom.le2; have := hpre.fit; lia
  have hnCl : a.a.nC < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have ho := rbc_hdr_lt hblk
  have hlt : (a.a.b.bw.take a.a.o).length = a.a.o := by rw [List.length_take]; lia
  have hd0 : 0 < (a.a.b.bw.drop a.a.o).length := by rw [List.length_drop]; lia
  have hra : RdOK a.a.a (8 * (a.a.b.bw.drop a.a.o).length) := by
    rw [List.length_drop]; exact hBr.sub _ _ (by lia)
  simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells]
  rw [wordsRO_split a.a.b.bb a.a.b.bw a.a.o, hlt, show a.a.b.bb + BitVec.ofNat 64 (8 * a.a.o) = a.a.a from rfl,
    ← hrbx]
  have hph : ph = 2 ^ 17 := rfl
  xrun hk
  xcut (.cp 0 ns w)
  · refine { hpre with le := Nat.zero_le _, rbp := ?_, r12 := ?_, r13 := ?_, cp := ?_ }
    · exact cge_nC_ebp a.a
    · exact cge_ctorA0 a hk0
    · exact cge_ctorA0 a hk0
    · unfold CpUpTo; simp
  · simp only [memR, MemL, Frm, Core, RecsR, rbSig, Blk.cells]
    rw [wordsRO_split a.a.b.bb a.a.b.bw a.a.o, hlt, show a.a.b.bb + BitVec.ofNat 64 (8 * a.a.o) = a.a.a from rfl,
      ← hrbx]
    xsep hm
  · lia
end Region

end ConLecheX86.F2.Prove.F11.Blk.RbCut
