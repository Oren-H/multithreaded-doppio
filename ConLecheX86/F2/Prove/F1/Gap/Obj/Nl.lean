import ConLecheX86.F2.Prove.F1.Gap.Obj.Mem
import ConLecheX86.Prove.F1.PiObjNl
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
open ConLecheX86.F2.Prove.F1.Gap (Rd Spans Pairs ListA idListC)
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.Rd.cells

variable [XHost]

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
/-- The kind's byte, widened, as `pi_natlist` reads it. -/
theorem id_word32 {i : Nat} (h : i < 256) : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 i))) = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

theorem r_natlist {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hnl : idListC.Meets 88 (Kraken.Labels.label! "pi_natlist"))
    (x : OArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c3 j : Nat) (key : String)
    (kvs : List (String × Json)) (sn : Nat) (cc : Cells) :
    (cuts r x Q R ra t).Region ((objC r).Outcome (dObj r) (x, Q) R ra t) (.natlist c3 j key kvs sn cc) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdi, hsi, hax⟩, hvk, hfix, hv⟩ := hpre
  have hk1 := hfix.k1
  have hk5 := hfix.k5
  obtain ⟨-, -, -, -, hoffw, -, -, -, -⟩ := rows_ok x.k hk1 hk5 j hv.j_lt
  have hw2 : width (rowOf x.k j) = 2 := by simp [width, hvk]
  obtain ⟨hbA, hlA⟩ := tr_area hv.st.tr
  obtain ⟨hnA, hA64⟩ := ok_area x.k hfix.ok
  have hob := hfix.ob
  have hi : x.ob + (rowOf x.k j).off + 1 < (areaOf x.k cc).W.length := by
    rw [hlA]; lia
  obtain ⟨F, hF1, hF2⟩ := objCells_nl x.S x.k cc hi (x.p + BitVec.ofNat 64 c3) (x.L.drop c3)
  have hj := hv.j_lt
  obtain ⟨hbit, hv1, hv4, -, -, hoff256, hsub256, -, -⟩ := rows_ok x.k hk1 hk5 j hj
  have hi3 := idk_le hk1 hk5 hj
  have hi1 := idk_list hk1 hk5 hj hvk
  have hm16 := tab_m x.k hk1 hk5
  have hrd := descAcc_of ⟨hk1, hk5⟩ hfix.acc.2.2.2.2.2
  rw [descWords_length] at hrd
  have hr23 : X86WP.RdOK (s.regs.rax.toBitVec + 23#64) 1 := by rw [hax]; exact hrd.within (by simp only [rowAddr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hvi : ((rowsW x.k).getD (4 * j + 2) 0#64 >>> (8 * 7)).setWidth Width.W8.bits = BitVec.ofNat 8 (idk x.k j) := by
    rw [rowsW_get2 hk1 hk5 hj]
    exact row_idk (by rw [hbit]; exact Nat.pow_lt_pow_right (by decide) (by lia)) (by lia) hoff256 hsub256 (by lia)
  unfold FMem
  rw [hF1, NatList.ro_split x.p x.L hv.c_le, grantNl_lt r _ (by simp only [dIn]; lia)]
  xstep 1
  refine wpS_rdRO (a := descAddr x.k + 32#64) (W := rowsW x.k) (4 * j + 2) 7 .W8 (rows_in hk1 hk5 (by xent)) (by rw [rowsW_length]; lia) (by decide)
    (addr := s.regs.rax.toBitVec + 23#64) (by rw [hax]; simp only [rowAddr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (fun r1 => ?_)
  rw [hvi] at r1
  xrun hk
  xcallHe hnl with (⟨nlArgs (x.p + BitVec.ofNat 64 c3) (x.L.drop c3) x.S x.k cc (x.ob + (rowOf x.k j).off), idk x.k j, Q⟩ : ListA)
    (frame := f1)
  case hd => lia
  case hmem =>
    simp only [idListC, nlArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    xent
  case hal =>
    have h := hfix.al
    rw [hsp] at h
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [idListC, nlArgs]
    refine ⟨hdi, NatList.lineInv_drop hfix.li hv.nolf, ?_, ?_, hv.st.ok.1.1, ?_, hi1, hi3, ?_, hfix.qok, hfix.spans.drop hv.c_le⟩
    · show s.regs.rsi.toBitVec = _
      rw [hsi, hbA]
    · show s.regs.r14.toBitVec = x.S
      rw [h14]; exact hfix.S
    · have := hv.st.ok.1.2; lia
    · exact id_word32 (by lia)
  case hacc =>
    have hacc := objAcc_tr hfix.acc hv.st.tr
    have hwA := acc_area x.k hacc
    obtain ⟨-, hw64, ⟨hwLA, hw760⟩, -, -, -⟩ := hacc
    simp only [idListC, NatList.AccX, nlArgs]
    refine ⟨⟨?_, ?_, hwLA, hw760.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), X86WP.RdOK.within_wr hw760 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hw64⟩, hfix.qacc⟩
    · rw [List.length_drop]
      exact NatList.rd_from hfix.rdL rfl hv.c_le (by have := hfix.li.2; have := hv.c_le; lia)
    · exact hwA.within (by rw [off_toNat (by lia)]; lia)
  case hstk =>
    obtain ⟨hsr, hsw⟩ := hfix.stk
    have hdo : dObj r = 136 + 96 * r := rfl
    rw [hdo] at hsr hsw
    refine ⟨hsr.within ?_, hsw.within ?_⟩
    all_goals
      simp only [Reg64s.get64]
      rw [hsp]
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ob_end hends h14 h15 hkept hm'
      (by simp only [← SepProp.sepConj_assoc]; exact any_frame)))
  case hret =>
    intro s' _
    simp only [idListC]
    refine nl_wpS_open2 (fun xs f hres => ?_)
    obtain ⟨n, us, hrdx, hnL, hnolf, hparse, hus, hxs, hroom, hfuel⟩ := hres
    simp only [X86WP.afterCall, nlArgs] at hrdx hnL hnolf hparse hroom
    rw [List.length_drop] at hnL
    have hc3 := hv.c_le
    have hval : Json.parseValue (line (x.L.drop c3)) =
        some (.arr (us.map NatList.numJ), line (x.L.drop (c3 + n))) := by
      rw [hparse, drop_line (by rw [List.length_drop]; exact hnL) hnolf]
    xrun hk
    xcut (.after (c3 + n) (kvs ++ [(key, .arr (xs.map NatList.numJ))]) (sn ||| 2 ^ j)
      (nlCells x.k cc (x.ob + (rowOf x.k j).off) xs f))
    · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, ?_, hfix, ?_⟩
      · show s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c3 + n)
        rw [hrdx, BitVec.ofNat_add, BitVec.add_assoc]
      · exact ⟨by lia, NatList.nolf_add hv.nolf hnolf, hv.cont _ _ _ hval (vr_ids hvk hus) (by lia),
          ost_natlist hk1 hk5 hob hv.st hv.j_lt hv.key hv.free hvk xs f hxs hroom
            (by simp only [nlArgs] at hfuel; lia)⟩
    · unfold FMem
      rw [hF2 xs f hroom, NatList.ro_split x.p x.L hv.c_le, grantNl_lt r _ (by simp only [dIn]; lia)]
      simp only [nlArgs] at hm ⊢
      xnormt
      xsep hm
    · show 8 * (x.L.length + 1 - (c3 + n)) + 1 < 8 * (x.L.length + 1 - c3) + 5
      lia

end ConLecheX86.Prove.F1.PlacedObj
