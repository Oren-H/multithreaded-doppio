import ConLecheX86.Prove.F1.PiObjMem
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

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

variable [XHost]

/-- The stack cells inside the frame, from the entry's stack fact. -/
private theorem stk_in {r : Nat} (_hr : r ≤ 2) {q tr : BitVec 64} (h : StackAt (dObj r) tr) (hq : tr = q + 40#64) :
    X86WP.RdOK (q - 8#64) 56 ∧ X86WP.WrOK (q - 8#64) 56 := by
  have hdo : dObj r = 80 + 96 * r := rfl
  subst hq
  rw [hdo] at h
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> bv_omega

/-- A narrow load from a read-only word list, stated at the goal. -/
private theorem wpS_rdRO {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (i off : Nat) (w : Width)
    (h : ∃ F, P ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hi : i < W.length) (hoff : off + w.bytes ≤ 8) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (8 * i + off))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w ((W.getD i 0#64 >>> (8 * off)).setWidth w.bits) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) :=
  let ⟨_, hF⟩ := h; k (rdRO_at i off w hF hi hoff haddr)

omit [XHost] in
/-- The block's area keeps its base and capacity in `Tr`'s sense. -/
private theorem tr_area {k o : Nat} {c c' : Cells} (h : Tr k o c c') :
    (areaOf k c').b = (areaOf k c).b ∧ (areaOf k c').W.length = (areaOf k c).W.length := by
  obtain ⟨-, -, hI, hR, -⟩ := h
  unfold areaOf
  split
  · exact ⟨hR.1, hR.2.1⟩
  · exact ⟨hI.1, hI.2.1⟩

/-- The block's area is writable. -/
private theorem area_wr {S : BitVec 64} {c : Cells} (k : Nat) (h : ObjAcc S c) :
    X86WP.WrOK (areaOf k c).b (8 * (areaOf k c).W.length) := by
  obtain ⟨-, -, -, hI, hR, -⟩ := h
  unfold areaOf; split
  · exact hR.1
  · exact hI.1

/-- The region of a NAT member's value: `callq ps_nat`, `jmp pi_obj__store`, the store of the NAT at the row's
word, then `pi_obj__after` with the member read. -/
theorem r_nat {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hnat : PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat"))
    (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c3 j : Nat) (key : String)
    (kvs : List (String × Json)) (sn : Nat) (cc : Cells) :
    (cuts r x R ra t).Region ((objC r).Outcome (dObj r) x R ra t) (.nat c3 j key kvs sn cc) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdi, hsi⟩, hvk, hfix, hv⟩ := hpre
  have hLI := hfix.li
  have hc3 := hv.c_le
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hrc : X86WP.RdOK s.regs.rdi.toBitVec (x.L.length - c3) := NatList.rd_from hfix.rdL hdi hc3 (by omega)
  obtain ⟨hsr, hsw⟩ := stk_in hr hfix.stk hsp
  rw [FMem, NatList.ro_split x.p x.L hc3, ← hdi]
  xrun hk
  xcallHe hnat with (⟨s.regs.rdi.toBitVec, x.L.drop c3⟩ : LineArgs) (frame := f1)
  case hd => omega
  case hmem =>
    simp only [PsNat.psNatC, memRegion_zero]
    xnormt
    xent
  case hal =>
    have := hfix.al
    rw [hsp] at this
    bv_omega
  case hdf => exact hdf
  case hargs => exact ⟨rfl, NatList.lineInv_drop hLI hv.nolf⟩
  case hacc =>
    show X86WP.RdOK _ (x.L.drop c3).length
    rw [List.length_drop]; exact hrc
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by bv_omega), hsw.within (by bv_omega)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ob_end (st := s') hends h14 h15 hkept hm'
      (by simp only [← SepProp.sepConj_assoc]; exact any_frame)))
  case hret =>
    intro s' hres
    obtain ⟨⟨n, v, hrdx, hrax, hv19, hnL, hnolf, hparse⟩, -⟩ := hres
    simp only [X86WP.afterCall] at hrdx hrax hnL hnolf hparse
    simp only [List.length_drop] at hnL
    xrun hk
    have hk1 := hfix.k1
    have hk5 := hfix.k5
    have hj := hv.j_lt
    obtain ⟨hbit, hv1, hv4, hoff1, hoffw, hoff256, hsub256, -, -⟩ := rows_ok x.k hk1 hk5 j hj
    have hm16 := tab_m x.k hk1 hk5
    have hrd := descAcc_of ⟨hk1, hk5⟩ hfix.acc.2.2.2.2.2
    rw [descWords_length] at hrd
    have hr21 : X86WP.RdOK (rowAddr x.k j + 21#64) 1 := hrd.within (by simp only [rowAddr]; bv_omega)
    refine wpS_rdRO (a := descAddr x.k + 32#64) (W := rowsW x.k) (4 * j + 2) 5 .W8
      (rows_in hk1 hk5 (by simp only [PsNat.psNatC]; xent)) (by rw [rowsW_length]; omega) (by decide)
      (addr := rowAddr x.k j + 21#64)
      (by simp only [rowAddr]; bv_omega)
      (fun r1 => ?_)
    have hval : (((rowsW x.k).getD (4 * j + 2) 0#64 >>> (8 * 5)).setWidth Width.W8.bits : BitVec 8) =
        BitVec.ofNat 8 (rowOf x.k j).off := by
      show ((rowsW x.k).getD (4 * j + 2) 0#64 >>> 40).setWidth 8 = _
      rw [rowsW_get2 x.k hj,
        row_off (by rw [hbit]; exact Nat.pow_lt_pow_right (by decide) (by omega)) (by omega) hoff256 hsub256]
    rw [hval] at r1
    xrun hk
    have htr := hv.st.tr
    obtain ⟨hbA, hlA⟩ := tr_area htr
    have hobn := hfix.ob
    have hAok : (areaOf x.k x.c).n ≤ (areaOf x.k x.c).W.length ∧
        (areaOf x.k x.c).b.toNat + 8 * (areaOf x.k x.c).W.length < 2 ^ 64 := by
      obtain ⟨-, hI, hR⟩ := hfix.ok
      unfold areaOf; split
      · exact hR
      · exact hI
    have hiW : x.ob + (rowOf x.k j).off < (areaOf x.k cc).W.length := by
      have : 1 ≤ width (rowOf x.k j) := by unfold width; split <;> omega
      omega
    simp only [PsNat.psNatC]
    obtain ⟨Fc, e1, e2⟩ := objCells_cell x.S x.k cc hiW
    rw [e1]
    have hA : (areaOf x.k cc).b + BitVec.ofNat 64 (8 * (x.ob + (rowOf x.k j).off)) =
        s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 (rowOf x.k j).off)) * 8#64 := by
      rw [hbp, hbA]; bv_omega
    have hwA : X86WP.WrOK (s.regs.rbp.toBitVec +
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 (rowOf x.k j).off)) * 8#64) 8 := by
      rw [← hA, hbA]
      exact (area_wr x.k hfix.acc).within (by rw [off_toNat (by omega)]; omega)
    rw [hA]
    xrun hk
    xcut (.after (c3 + n) (kvs ++ [(key, .num (v : Int))]) (sn ||| 2 ^ j)
      (setW x.k cc (x.ob + (rowOf x.k j).off) (BitVec.ofNat 64 v)))
    · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, ?_, hfix, ?_⟩
      · show s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c3 + n)
        rw [hrdx, hdi, BitVec.ofNat_add, BitVec.add_assoc]
      · exact ⟨by omega, NatList.nolf_add hv.nolf hnolf,
          hv.cont _ _ (nat_value (by rw [List.length_drop]; exact hnL) hnolf hparse) (by omega),
          ost_nat hk1 hk5 hobn hv.st hj hv.key hv.free hvk v (by omega)⟩
    · refine SepProp.Satisfies.mono (fmem_slot r x R ra t _ (rowAddr x.k j) _) ?_
      unfold FMem
      rw [e2, NatList.ro_split x.p x.L hc3, ← hdi, hA, ← hrax]
      xnormt
      xsep hm
    · show 4 * (x.L.length + 1 - (c3 + n)) + 1 < 4 * (x.L.length + 1 - c3) + 2
      omega

/-- The region of a BOOL member's value: `callq pi_bool`, the store of the BOOL at the row's word, then
`pi_obj__after` with the member read. -/
theorem r_bool {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hbool : piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool"))
    (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c3 j : Nat) (key : String)
    (kvs : List (String × Json)) (sn : Nat) (cc : Cells) :
    (cuts r x R ra t).Region ((objC r).Outcome (dObj r) x R ra t) (.bool c3 j key kvs sn cc) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdi, hsi⟩, hvk, hfix, hv⟩ := hpre
  have hLI := hfix.li
  have hc3 := hv.c_le
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hrc : X86WP.RdOK s.regs.rdi.toBitVec (x.L.length - c3) := NatList.rd_from hfix.rdL hdi hc3 (by omega)
  obtain ⟨hsr, hsw⟩ := stk_in hr hfix.stk hsp
  rw [FMem, NatList.ro_split x.p x.L hc3, ← hdi]
  xrun hk
  xcallHe hbool with (⟨s.regs.rdi.toBitVec, x.L.drop c3⟩ : LineArgs) (frame := f1)
  case hd => omega
  case hmem =>
    simp only [piBoolC, memRegion_zero]
    xnormt
    xent
  case hal =>
    have := hfix.al
    rw [hsp] at this
    bv_omega
  case hdf => exact hdf
  case hargs => exact ⟨rfl, NatList.lineInv_drop hLI hv.nolf⟩
  case hacc =>
    show X86WP.RdOK _ (x.L.drop c3).length
    rw [List.length_drop]; exact hrc
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by bv_omega), hsw.within (by bv_omega)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ob_end (st := s') hends h14 h15 hkept hm'
      (by simp only [← SepProp.sepConj_assoc]; exact any_frame)))
  case hret =>
    intro s' hres
    obtain ⟨n, b, hrdx, hrax, hnL, hnolf, hvt⟩ := hres
    simp only [X86WP.afterCall] at hrdx hrax hnL hnolf hvt
    simp only [List.length_drop] at hnL
    xrun hk
    have hk1 := hfix.k1
    have hk5 := hfix.k5
    have hj := hv.j_lt
    obtain ⟨hbit, hv1, hv4, hoff1, hoffw, hoff256, hsub256, -, -⟩ := rows_ok x.k hk1 hk5 j hj
    have hm16 := tab_m x.k hk1 hk5
    have hrd := descAcc_of ⟨hk1, hk5⟩ hfix.acc.2.2.2.2.2
    rw [descWords_length] at hrd
    have hr21 : X86WP.RdOK (rowAddr x.k j + 21#64) 1 := hrd.within (by simp only [rowAddr]; bv_omega)
    refine wpS_rdRO (a := descAddr x.k + 32#64) (W := rowsW x.k) (4 * j + 2) 5 .W8
      (rows_in hk1 hk5 (by simp only [piBoolC]; xent)) (by rw [rowsW_length]; omega) (by decide)
      (addr := rowAddr x.k j + 21#64)
      (by simp only [rowAddr]; bv_omega)
      (fun r1 => ?_)
    have hval : (((rowsW x.k).getD (4 * j + 2) 0#64 >>> (8 * 5)).setWidth Width.W8.bits : BitVec 8) =
        BitVec.ofNat 8 (rowOf x.k j).off := by
      show ((rowsW x.k).getD (4 * j + 2) 0#64 >>> 40).setWidth 8 = _
      rw [rowsW_get2 x.k hj,
        row_off (by rw [hbit]; exact Nat.pow_lt_pow_right (by decide) (by omega)) (by omega) hoff256 hsub256]
    rw [hval] at r1
    xrun hk
    have htr := hv.st.tr
    obtain ⟨hbA, hlA⟩ := tr_area htr
    have hobn := hfix.ob
    have hAok : (areaOf x.k x.c).n ≤ (areaOf x.k x.c).W.length ∧
        (areaOf x.k x.c).b.toNat + 8 * (areaOf x.k x.c).W.length < 2 ^ 64 := by
      obtain ⟨-, hI, hR⟩ := hfix.ok
      unfold areaOf; split
      · exact hR
      · exact hI
    have hiW : x.ob + (rowOf x.k j).off < (areaOf x.k cc).W.length := by
      have : 1 ≤ width (rowOf x.k j) := by unfold width; split <;> omega
      omega
    simp only [piBoolC]
    obtain ⟨Fc, e1, e2⟩ := objCells_cell x.S x.k cc hiW
    rw [e1]
    have hA : (areaOf x.k cc).b + BitVec.ofNat 64 (8 * (x.ob + (rowOf x.k j).off)) =
        s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 (rowOf x.k j).off)) * 8#64 := by
      rw [hbp, hbA]; bv_omega
    have hwA : X86WP.WrOK (s.regs.rbp.toBitVec +
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 (rowOf x.k j).off)) * 8#64) 8 := by
      rw [← hA, hbA]
      exact (area_wr x.k hfix.acc).within (by rw [off_toNat (by omega)]; omega)
    rw [hA]
    xrun hk
    xcut (.after (c3 + n) (kvs ++ [(key, .bool b)]) (sn ||| 2 ^ j)
      (setW x.k cc (x.ob + (rowOf x.k j).off) (BitVec.ofNat 64 b.toNat)))
    · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, ?_, hfix, ?_⟩
      · show s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c3 + n)
        rw [hrdx, hdi, BitVec.ofNat_add, BitVec.add_assoc]
      · exact ⟨by omega, NatList.nolf_add hv.nolf hnolf,
          hv.cont _ _ (bool_value (by rw [List.length_drop]; exact hnL) hnolf hvt) (by omega),
          ost_bool hk1 hk5 hobn hv.st hj hv.key hv.free hvk b⟩
    · refine SepProp.Satisfies.mono (fmem_slot r x R ra t _ (rowAddr x.k j) _) ?_
      unfold FMem
      rw [e2, NatList.ro_split x.p x.L hc3, ← hdi, hA, ← hrax]
      xnormt
      xsep hm
    · show 4 * (x.L.length + 1 - (c3 + n)) + 1 < 4 * (x.L.length + 1 - c3) + 2
      omega

end ConLecheX86.Prove.F1.PiObj
