import ConLecheX86.F2.Prove.F1.Gap.Obj.Mem
import ConLecheX86.F2.Prove.F1.Gap.OpId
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
open ConLecheX86.F2.Prove.F1.Gap (Rd Spans Pairs OpA opIdC)
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.Rd.cells

variable [XHost]

/-- The stack cells inside the frame, from the entry's stack fact. -/
private theorem stk_in {r : Nat} (_hr : r ≤ 2) {q tr : BitVec 64} (h : StackAt (dObj r) tr) (hq : tr = q + 40#64) :
    X86WP.RdOK (q - 8#64) 56 ∧ X86WP.WrOK (q - 8#64) 56 := by
  have hdo : dObj r = 136 + 96 * r := rfl
  subst hq
  rw [hdo] at h
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The stack a callee with 56 bytes needs, from the entry's stack fact. -/
private theorem stk_56 {r : Nat} (_hr : r ≤ 2) {q tr : BitVec 64} (h : StackAt (dObj r) tr) (hq : tr = q + 40#64) : StackAt 56 (q - 8#64) := by
  have hdo : dObj r = 136 + 96 * r := rfl
  subst hq
  rw [hdo] at h
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The callees' grant with 56 bytes at its top. -/
theorem grantId_lt (r : Nat) (q : BitVec 64) (hd : dIn r < 2 ^ 64) :
    memRegion (q - 8#64 - BitVec.ofNat 64 (dIn r)) (dIn r) =
      memRegion (q - 8#64 - BitVec.ofNat 64 56) 56 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 56 - BitVec.ofNat 64 (32 + 96 * r)) (32 + 96 * r) := by
  have hdi : dIn r = 88 + 96 * r := rfl
  rw [X86WP.region_top_split (r := q - 8#64) (n := 56) (by lia) hd, show dIn r - 56 = 32 + 96 * r by lia]

/-- A narrow load from a read-only word list, stated at the goal. -/
private theorem wpS_rdRO {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (i off : Nat) (w : Width)
    (h : ∃ F, P ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hi : i < W.length) (hoff : off + w.bytes ≤ 8) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (8 * i + off))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w ((W.getD i 0#64 >>> (8 * off)).setWidth w.bits) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) :=
  let ⟨_, hF⟩ := h; k (PiObj.rdRO_at i off w hF hi hoff haddr)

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

omit [XHost] in
/-- The kind's byte, widened twice. -/
theorem id_word {i : Nat} (h : i < 256) : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 i)) = BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem id_zero {i : Nat} (h : i < 256) (h0 : BitVec.setWidth 32 (BitVec.ofNat 8 i) = 0#32) : i = 0 := by
  have := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; lia

/-- The store of a number's or a flag's word at the row's word (`pi_obj__store`), then `pi_obj__after`. -/
theorem r_store {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2) (x : OArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c4 j : Nat)
    (kvs : List (String × Json)) (sn : Nat) (cc : Cells) (v : BitVec 64) :
    (cuts r x Q R ra t).Region ((objC r).Outcome (dObj r) (x, Q) R ra t) (.store c4 j kvs sn cc v) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdx, hrax, hfix, hv⟩ := hpre
  have hk1 := hfix.k1
  have hk5 := hfix.k5
  have hj := hv.j_lt
  obtain ⟨hbit, hv1, hv4, hoff1, hoffw, hoff256, hsub256, -, -⟩ := rows_ok x.k hk1 hk5 j hj
  have hm16 := tab_m x.k hk1 hk5
  obtain ⟨hsr, hsw⟩ := stk_in hr hfix.stk hsp
  have hrd := descAcc_of ⟨hk1, hk5⟩ hfix.acc.2.2.2.2.2
  rw [descWords_length] at hrd
  have hr21 : X86WP.RdOK (rowAddr x.k j + 21#64) 1 := hrd.within (by simp only [rowAddr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨hbA, hlA⟩ := tr_area hv.tr
  have hobn := hfix.ob
  have hAok : (areaOf x.k x.c).n ≤ (areaOf x.k x.c).W.length ∧ (areaOf x.k x.c).b.toNat + 8 * (areaOf x.k x.c).W.length < 2 ^ 64 := by
    obtain ⟨-, hI, hR⟩ := hfix.ok
    unfold areaOf; split
    · exact hR
    · exact hI
  have hiW : x.ob + (rowOf x.k j).off < (areaOf x.k cc).W.length := by
    have : 1 ≤ width (rowOf x.k j) := by unfold width; split <;> lia
    lia
  obtain ⟨Fc, e1, e2⟩ := objCells_cell x.S x.k cc hiW
  have hA : (areaOf x.k cc).b + BitVec.ofNat 64 (8 * (x.ob + (rowOf x.k j).off)) =
      s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 (rowOf x.k j).off)) * 8#64 := by
    rw [hbp, hbA]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hwA : X86WP.WrOK (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 (rowOf x.k j).off)) * 8#64) 8 := by
    rw [← hA, hbA]
    exact (area_wr x.k hfix.acc).within (by rw [off_toNat (by lia)]; lia)
  have hval : (((rowsW x.k).getD (4 * j + 2) 0#64 >>> (8 * 5)).setWidth Width.W8.bits : BitVec 8) = BitVec.ofNat 8 (rowOf x.k j).off := by
    show ((rowsW x.k).getD (4 * j + 2) 0#64 >>> 40).setWidth 8 = _
    rw [rowsW_get2 hk1 hk5 hj, row_off (by rw [hbit]; exact Nat.pow_lt_pow_right (by decide) (by lia)) (by lia) hoff256 hsub256
      (by have := idk_le hk1 hk5 hj; lia)]
  rw [FMem, e1, hA]
  xstep 2
  refine wpS_rdRO (a := descAddr x.k + 32#64) (W := rowsW x.k) (4 * j + 2) 5 .W8 (rows_in hk1 hk5 (by xent)) (by rw [rowsW_length]; lia) (by decide)
    (addr := rowAddr x.k j + 21#64) (by simp only [rowAddr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (fun r1 => ?_)
  rw [hval] at r1
  xrun hk
  xcut (.after c4 kvs sn (setW x.k cc (x.ob + (rowOf x.k j).off) v))
  · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdx, hfix, ⟨hv.c_le, hv.nolf, hv.cont, hv.st⟩⟩
  · refine SepProp.Satisfies.mono (fmem_slot r x (Q.cells x.S ∗ R) ra t _ (rowAddr x.k j) _) ?_
    unfold FMem
    rw [e2, hA, ← hrax]
    xnormt
    xsep hm
  · show 8 * (x.L.length + 1 - c4) + 1 < 8 * (x.L.length + 1 - c4) + 3
    lia

/-- The region of a BOOL member's value: `callq pi_bool`, the store of the BOOL at the row's word, then
`pi_obj__after` with the member read. -/
theorem r_bool {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hbool : piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool"))
    (x : OArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c3 j : Nat) (key : String)
    (kvs : List (String × Json)) (sn : Nat) (cc : Cells) :
    (cuts r x Q R ra t).Region ((objC r).Outcome (dObj r) (x, Q) R ra t) (.bool c3 j key kvs sn cc) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdi, hsi, hax⟩, hvk, hfix, hv⟩ := hpre
  have hLI := hfix.li
  have hc3 := hv.c_le
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hrc : X86WP.RdOK s.regs.rdi.toBitVec (x.L.length - c3) := NatList.rd_from hfix.rdL hdi hc3 (by lia)
  obtain ⟨hsr, hsw⟩ := stk_in hr hfix.stk hsp
  rw [FMem, NatList.ro_split x.p x.L hc3, ← hdi]
  xrun hk
  xcallHe hbool with (⟨s.regs.rdi.toBitVec, x.L.drop c3⟩ : LineArgs) (frame := f1)
  case hd => lia
  case hmem =>
    simp only [piBoolC, memRegion_zero]
    xnormt
    xent
  case hal =>
    have := hfix.al
    rw [hsp] at this
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨rfl, NatList.lineInv_drop hLI hv.nolf⟩
  case hacc =>
    show X86WP.RdOK _ (x.L.drop c3).length
    rw [List.length_drop]; exact hrc
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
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
    xcut (.store (c3 + n) j (kvs ++ [(key, .bool b)]) (sn ||| 2 ^ j) cc (BitVec.ofNat 64 b.toNat))
    · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, ?_, hrax, hfix, ?_⟩
      · show s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c3 + n)
        rw [hrdx, hdi, BitVec.ofNat_add, BitVec.add_assoc]
      · exact ⟨by lia, NatList.nolf_add hv.nolf hnolf,
          hv.cont _ _ _ (bool_value (by rw [List.length_drop]; exact hnL) hnolf hvt) (vr_plain (by lia) (by lia) (idk_bool hk1 hk5 hj hvk)) (by lia),
          hj, hv.st.tr, ost_bool hk1 hk5 hfix.ob hv.st hj hv.key hv.free hvk b⟩
    · simp only [piBoolC, Reg64s.get64, BitVec.ofNat_eq_ofNat, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj] at hm
      unfold FMem
      rw [NatList.ro_split x.p x.L hc3, ← hdi]
      xnormt
      xsep hm
    · show 8 * (x.L.length + 1 - (c3 + n)) + 3 < 8 * (x.L.length + 1 - c3) + 5
      lia

/-- The region of a NAT member's value: `callq ps_nat`, `jmp pi_obj__store`, the store of the NAT at the row's
word, then `pi_obj__after` with the member read. -/
theorem r_nat {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hid : opIdC.Meets 56 (Kraken.Labels.label! "ps_id"))
    (hnat : PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat"))
    (x : OArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c3 j : Nat) (key : String)
    (kvs : List (String × Json)) (sn : Nat) (cc : Cells) :
    (cuts r x Q R ra t).Region ((objC r).Outcome (dObj r) (x, Q) R ra t) (.nat c3 j key kvs sn cc) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdi, hsi, hax⟩, hvk, hfix, hv⟩ := hpre
  have hLI := hfix.li
  have hc3 := hv.c_le
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hrc : X86WP.RdOK s.regs.rdi.toBitVec (x.L.length - c3) := NatList.rd_from hfix.rdL hdi hc3 (by lia)
  obtain ⟨hsr, hsw⟩ := stk_in hr hfix.stk hsp
  have hk1 := hfix.k1
  have hk5 := hfix.k5
  have hj := hv.j_lt
  obtain ⟨hbit, hv1, hv4, hoff1, hoffw, hoff256, hsub256, -, -⟩ := rows_ok x.k hk1 hk5 j hj
  have hi3 := idk_le hk1 hk5 hj
  have hm16 := tab_m x.k hk1 hk5
  have hS : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have hrd := descAcc_of ⟨hk1, hk5⟩ hfix.acc.2.2.2.2.2
  rw [descWords_length] at hrd
  have hr23 : X86WP.RdOK (s.regs.rax.toBitVec + 23#64) 1 := by rw [hax]; exact hrd.within (by simp only [rowAddr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hvi : ((rowsW x.k).getD (4 * j + 2) 0#64 >>> (8 * 7)).setWidth Width.W8.bits = BitVec.ofNat 8 (idk x.k j) := by
    rw [rowsW_get2 hk1 hk5 hj]
    exact row_idk (by rw [hbit]; exact Nat.pow_lt_pow_right (by decide) (by lia)) (by lia) hoff256 hsub256 (by lia)
  rw [FMem, NatList.ro_split x.p x.L hc3, ← hdi, ← hS]
  xstep 1
  refine wpS_rdRO (a := descAddr x.k + 32#64) (W := rowsW x.k) (4 * j + 2) 7 .W8 (rows_in hk1 hk5 (by xent)) (by rw [rowsW_length]; lia) (by decide)
    (addr := s.regs.rax.toBitVec + 23#64) (by rw [hax]; simp only [rowAddr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (fun r1 => ?_)
  rw [hvi] at r1
  xrun hk
  ·
    rename_i h0
    have hi1 : 1 ≤ idk x.k j := by
      rcases Nat.eq_zero_or_pos (idk x.k j) with e | e
      · exact absurd h0 (by rw [e]; decide)
      · exact e
    rw [grantId_lt r _ (by simp only [dIn]; lia)]
    xcallHe hid with (⟨⟨s.regs.rdi.toBitVec, x.L.drop c3⟩, idk x.k j, Q⟩ : OpA) (frame := f1)
    case hd => lia
    case hmem =>
      simp only [opIdC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      xent
    case hal =>
      have := hfix.al
      rw [hsp] at this
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨rfl, NatList.lineInv_drop hLI hv.nolf, hi1, hi3, ?_, hfix.qok, ?_⟩
      · exact id_word (by lia)
      · show Spans Q.cs s.regs.rdi.toBitVec (x.L.drop c3)
        rw [hdi]; exact hfix.spans.drop hc3
    case hacc =>
      refine ⟨?_, ?_⟩
      · show X86WP.RdOK _ (x.L.drop c3).length
        rw [List.length_drop]; exact hrc
      · show Q.acc s.regs.r14.toBitVec
        rw [hS]; exact hfix.qacc
    case hstk => exact stk_56 hr hfix.stk hsp
    case hend =>
      intro ra' a' s' hends hm'
      exact X86WP.Runs.done (Or.inl (ob_end (st := s') hends h14 h15 hkept hm'
        (by simp only [← SepProp.sepConj_assoc]; exact any_frame)))
    case hret =>
      intro s' hres
      obtain ⟨⟨n, v, hrdx, hsv, hnL, hnolf, hparse⟩, -⟩ := hres
      simp only [X86WP.afterCall] at hrdx hsv hnL hnolf hparse
      simp only [List.length_drop] at hnL
      have hp64 : s'.regs.rax.toBitVec.toNat < 2 ^ 64 := s'.regs.rax.toBitVec.isLt
      have hrax : s'.regs.rax.toBitVec = BitVec.ofNat 64 s'.regs.rax.toBitVec.toNat := by simp
      generalize s'.regs.rax.toBitVec.toNat = p at hp64 hrax hsv
      xrun hk
      xcut (.store (c3 + n) j (kvs ++ [(key, .num (p : Int))]) (sn ||| 2 ^ j) cc (BitVec.ofNat 64 p))
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, ?_, hrax, hfix, ?_⟩
        · show s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c3 + n)
          rw [hrdx, hdi, BitVec.ofNat_add, BitVec.add_assoc]
        · exact ⟨by lia, NatList.nolf_add hv.nolf hnolf,
            hv.cont _ _ _ (nat_value (by rw [List.length_drop]; exact hnL) hnolf hparse) (vr_id hvk (by lia) hsv) (by lia),
            hj, hv.st.tr, ost_nat hk1 hk5 hfix.ob hv.st hj hv.key hv.free hvk p (by lia)⟩
      · simp only [opIdC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
        unfold FMem
        rw [NatList.ro_split x.p x.L hc3, ← hdi, grantId_lt r _ (by simp only [dIn]; lia), ← hS]
        xnormt
        xsep hm
      · show 8 * (x.L.length + 1 - (c3 + n)) + 3 < 8 * (x.L.length + 1 - c3) + 5
        lia
  ·
    rename_i h0
    have hi0 : idk x.k j = 0 := id_zero (by lia) h0
    xcallHe hnat with (⟨s.regs.rdi.toBitVec, x.L.drop c3⟩ : LineArgs) (frame := f2)
    case hd => lia
    case hmem =>
      simp only [PsNat.psNatC, memRegion_zero]
      xnormt
      xent
    case hal =>
      have := hfix.al
      rw [hsp] at this
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨rfl, NatList.lineInv_drop hLI hv.nolf⟩
    case hacc =>
      show X86WP.RdOK _ (x.L.drop c3).length
      rw [List.length_drop]; exact hrc
    case hstk =>
      show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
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
      xcut (.store (c3 + n) j (kvs ++ [(key, .num (v : Int))]) (sn ||| 2 ^ j) cc (BitVec.ofNat 64 v))
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, ?_, hrax, hfix, ?_⟩
        · show s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c3 + n)
          rw [hrdx, hdi, BitVec.ofNat_add, BitVec.add_assoc]
        · exact ⟨by lia, NatList.nolf_add hv.nolf hnolf,
            hv.cont _ _ _ (nat_value (by rw [List.length_drop]; exact hnL) hnolf hparse) (vr_plain (by lia) (by lia) hi0) (by lia),
            hj, hv.st.tr, ost_nat hk1 hk5 hfix.ob hv.st hj hv.key hv.free hvk v (by lia)⟩
      · simp only [PsNat.psNatC] at hm
        unfold FMem
        rw [NatList.ro_split x.p x.L hc3, ← hdi, ← hS]
        xnormt
        xsep hm
      · show 8 * (x.L.length + 1 - (c3 + n)) + 3 < 8 * (x.L.length + 1 - c3) + 5
        lia

end ConLecheX86.Prove.F1.PlacedObj
