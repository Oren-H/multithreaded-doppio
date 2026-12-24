import ConLecheX86.F2.Prove.F1.Gap.Obj.Ol
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PlacedObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc ConLecheX86.Prove.F1.PiObj
open ConLecheX86.F2.Prove.F1.Gap (Rd Spans Pairs)
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.Rd.cells

variable [XHost]

private theorem ds_rdRO {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (i off : Nat) (w : Width)
    {addr : BitVec 64} (h : ∃ F, P ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hi : i < W.length) (hoff : off + w.bytes ≤ 8)
    (haddr : addr = a + BitVec.ofNat 64 (8 * i + off))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w ((W.getD i 0#64 >>> (8 * off)).setWidth w.bits) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) :=
  let ⟨_, hF⟩ := h; k (rdRO_at i off w hF hi hoff haddr)

omit [XHost] in
/-- `cmpl $v,%ecx` on the zero-extended byte `vk`: equal iff `vk = v`. -/
private theorem ds_vk {vk v : Nat} (hvk : vk < 256) (hv : v < 256) :
    BitVec.setWidth 32 (BitVec.ofNat 8 vk) = BitVec.ofNat 32 v ↔ vk = v := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    lia
  · rintro rfl
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia

omit [XHost] in
private theorem ds_vk_ne {vk v : Nat} (hvk : vk < 256) (hv : v < 256)
    (h : (BitVec.setWidth 32 (BitVec.ofNat 8 vk) == BitVec.ofNat 32 v) = false) : vk ≠ v :=
  fun e => by rw [(ds_vk hvk hv).mpr e] at h; simp at h

set_option maxHeartbeats 1600000 in
/-- **The dispatch of the member region** (text: `movzbl 20(%rax),%ecx`, `cmpl`/`je` on 1, 2, 3, the OBJLIST
tail), from the state after the row's offset is in `rsi`. -/
theorem r_disp {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hol : ∀ r' < r, (objlistC r').Meets (dList r') (Kraken.Labels.label! "pi_objlist"))
    (x : OArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (kvs : List (String × Json)) (sn : Nat)
    (cc : Cells) (c3 j : Nat) (key : String) (s : MachineData)
    (hE : ERegs x t s (sn ||| 2 ^ j)) (hdi : s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 c3)
    (hsi : s.regs.rsi.toBitVec = (areaOf x.k x.c).b + BitVec.ofNat 64 (8 * (x.ob + (rowOf x.k j).off)))
    (hax : s.regs.rax.toBitVec = rowAddr x.k j)
    (hfix : Fix r x Q t) (hv : VInv Q x c3 j key kvs sn cc) (hc : c ≤ c3) :
    X86WP.wpS ⸨prog|
  movzbl 20(%rax), %ecx
  cmpl $1, %ecx
  je pi_obj__nat
  cmpl $2, %ecx
  je pi_obj__bool
  cmpl $3, %ecx
  je pi_obj__natlist
  movzbl 22(%rax), %edx
  callq pi_objlist
  jmp pi_obj__after⸩
      (fun s' => X86WP.Runs (Host.addrOf (kk + b0.length + b1.length)) s'
        ((cuts r x Q R ra t).Tgt ((objC r).Outcome (dObj r) (x, Q) R ra t) (8 * (x.L.length + 1 - c) + 6)))
      (fun a s' => X86WP.Runs a s'
        ((cuts r x Q R ra t).Tgt ((objC r).Outcome (dObj r) (x, Q) R ra t) (8 * (x.L.length + 1 - c) + 6)))
      s (SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec (s.regs.rsp.toBitVec ↦₆₄ rowAddr x.k j) cc)) := by
  have hE' := hE
  obtain ⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩ := hE
  have hk1 := hfix.k1
  have hk5 := hfix.k5
  have hj := hv.j_lt
  obtain ⟨hbit, hv1, hv4, -, -, hoff256, hsub256, -, -⟩ := rows_ok x.k hk1 hk5 j hj
  have hm16 := tab_m x.k hk1 hk5
  have hrd := descAcc_of ⟨hk1, hk5⟩ hfix.acc.2.2.2.2.2
  rw [descWords_length] at hrd
  have hr20 : X86WP.RdOK (s.regs.rax.toBitVec + 20#64) 1 := by
    rw [hax]; exact hrd.within (by simp only [rowAddr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hbit32 : (rowOf x.k j).bit < 2 ^ 32 := by
    rw [hbit]; exact Nat.pow_lt_pow_right (by decide) (by lia)
  have hvv : ((rowsW x.k).getD (4 * j + 2) 0#64 >>> (8 * 4)).setWidth Width.W8.bits =
      BitVec.ofNat 8 (rowOf x.k j).vk := by
    rw [rowsW_get2 hk1 hk5 hj]
    exact row_vk hbit32 (by lia) hoff256 hsub256 (by have := idk_le hk1 hk5 hj; lia)
  refine ds_rdRO (a := descAddr x.k + 32#64) (W := rowsW x.k) (4 * j + 2) 4 .W8
    (rows_in hk1 hk5 (by unfold FMem; xent)) (by rw [rowsW_length]; lia) (by decide)
    (addr := s.regs.rax.toBitVec + 20#64) (by rw [hax]; simp only [rowAddr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (fun rv => ?_)
  rw [hvv] at rv
  have hvk256 : (rowOf x.k j).vk < 256 := by lia
  xrun hk
  · rename_i h1
    have hvk1 := (ds_vk hvk256 (by decide)).mp h1
    xcut (.nat c3 j key kvs sn cc)
    · exact ⟨⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdi, hsi, hax⟩, hvk1, hfix, hv⟩
    · exact hm
    · show 8 * (x.L.length + 1 - c3) + 5 < 8 * (x.L.length + 1 - c) + 6
      lia
  · rename_i _ h2
    have hvk2 := (ds_vk hvk256 (by decide)).mp h2
    xcut (.bool c3 j key kvs sn cc)
    · exact ⟨⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdi, hsi, hax⟩, hvk2, hfix, hv⟩
    · exact hm
    · show 8 * (x.L.length + 1 - c3) + 5 < 8 * (x.L.length + 1 - c) + 6
      lia
  · rename_i _ _ h3
    have hvk3 := (ds_vk hvk256 (by decide)).mp h3
    xcut (.natlist c3 j key kvs sn cc)
    · exact ⟨⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdi, hsi, hax⟩, hvk3, hfix, hv⟩
    · exact SepProp.Satisfies.mono (fmem_slot r x (Q.cells x.S ∗ R) ra t _ (rowAddr x.k j) _) hm
    · show 8 * (x.L.length + 1 - c3) + 5 < 8 * (x.L.length + 1 - c) + 6
      lia
  rename_i n1 n2 n3
  have hvk4 : (rowOf x.k j).vk = 4 := by
    have := ds_vk_ne hvk256 (by decide) n1
    have := ds_vk_ne hvk256 (by decide) n2
    have := ds_vk_ne hvk256 (by decide) n3
    lia
  exact r_ol hk r hr hol x Q R ra t c kvs sn cc c3 j key _ ⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩ hdi hsi hax
    hvk4 hfix hv hc

end ConLecheX86.Prove.F1.PlacedObj
