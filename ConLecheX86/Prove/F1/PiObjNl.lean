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
open X86WP.Heap.SepProp

/-- The memory after a call whose post opens two ghost values under a pure fact (a copy of `Apply.sat_open2`). -/
theorem nl_sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

variable [XHost]

/-- `nl_sat_open2` under a WP judgement. -/
theorem nl_wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := nl_sat_open2 hm; h a b hφ m hm'

omit [XHost] in
/-- The area of kind `k` keeps its base and capacity through `Tr`. -/
theorem tr_area {k o : Nat} {c c' : Cells} (h : Tr k o c c') :
    (areaOf k c').b = (areaOf k c).b ∧ (areaOf k c').W.length = (areaOf k c).W.length := by
  obtain ⟨-, -, hI, hR, -⟩ := h
  unfold areaOf
  split
  · exact ⟨hR.1, hR.2.1⟩
  · exact ⟨hI.1, hI.2.1⟩

omit [XHost] in
/-- The area of kind `k` is well formed. -/
theorem ok_area {c : Cells} (k : Nat) (h : c.OK) : (areaOf k c).OK := by
  obtain ⟨-, hI, hR⟩ := h
  unfold areaOf
  split
  · exact hR
  · exact hI

/-- The area of kind `k` is writable. -/
theorem acc_area {S : BitVec 64} {c : Cells} (k : Nat) (h : ObjAcc S c) :
    X86WP.WrOK (areaOf k c).b (8 * (areaOf k c).W.length) := by
  obtain ⟨-, -, -, hI, hR, -⟩ := h
  unfold areaOf
  split
  · exact hR.1
  · exact hI.1

theorem r_natlist {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hnl : NatList.natListC.Meets 32 (Kraken.Labels.label! "pi_natlist"))
    (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c3 j : Nat) (key : String)
    (kvs : List (String × Json)) (sn : Nat) (cc : Cells) :
    (cuts r x R ra t).Region ((objC r).Outcome (dObj r) x R ra t) (.natlist c3 j key kvs sn cc) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hdi, hsi⟩, hvk, hfix, hv⟩ := hpre
  have hk1 := hfix.k1
  have hk5 := hfix.k5
  obtain ⟨-, -, -, -, hoffw, -, -, -, -⟩ := rows_ok x.k hk1 hk5 j hv.j_lt
  have hw2 : width (rowOf x.k j) = 2 := by simp [width, hvk]
  obtain ⟨hbA, hlA⟩ := tr_area hv.st.tr
  obtain ⟨hnA, hA64⟩ := ok_area x.k hfix.ok
  have hob := hfix.ob
  have hi : x.ob + (rowOf x.k j).off + 1 < (areaOf x.k cc).W.length := by
    rw [hlA]; omega
  obtain ⟨F, hF1, hF2⟩ := objCells_nl x.S x.k cc hi (x.p + BitVec.ofNat 64 c3) (x.L.drop c3)
  unfold FMem
  rw [hF1, NatList.ro_split x.p x.L hv.c_le, grantNl_lt r _ (by simp only [dIn]; omega)]
  xrun hk
  xcallHe hnl with (nlArgs (x.p + BitVec.ofNat 64 c3) (x.L.drop c3) x.S x.k cc (x.ob + (rowOf x.k j).off))
    (frame := f1)
  case hd => omega
  case hmem =>
    simp only [NatList.natListC, nlArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    xent
  case hal =>
    have h := hfix.al
    rw [hsp] at h
    bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [NatList.natListC, nlArgs]
    refine ⟨hdi, NatList.lineInv_drop hfix.li hv.nolf, ?_, ?_, hv.st.ok.1.1, ?_⟩
    · show s.regs.rsi.toBitVec = _
      rw [hsi, hbA]
    · show s.regs.r14.toBitVec = x.S
      rw [h14]; exact hfix.S
    · have := hv.st.ok.1.2; omega
  case hacc =>
    have hacc := objAcc_tr hfix.acc hv.st.tr
    have hwA := acc_area x.k hacc
    obtain ⟨-, hw64, ⟨hwLA, hw760⟩, -, -, -⟩ := hacc
    simp only [NatList.natListC, NatList.AccX, nlArgs]
    refine ⟨?_, ?_, hwLA, hw760.within (by bv_omega), X86WP.RdOK.within_wr hw760 (by bv_omega), hw64⟩
    · rw [List.length_drop]
      exact NatList.rd_from hfix.rdL rfl hv.c_le (by have := hfix.li.2; have := hv.c_le; omega)
    · exact hwA.within (by rw [off_toNat (by omega)]; omega)
  case hstk =>
    obtain ⟨hsr, hsw⟩ := hfix.stk
    have hdo : dObj r = 80 + 96 * r := rfl
    rw [hdo] at hsr hsw
    refine ⟨hsr.within ?_, hsw.within ?_⟩
    all_goals
      simp only [Reg64s.get64]
      rw [hsp]
      bv_omega
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ob_end hends h14 h15 hkept hm'
      (by simp only [← SepProp.sepConj_assoc]; exact any_frame)))
  case hret =>
    intro s' _
    simp only [NatList.natListC]
    refine nl_wpS_open2 (fun xs f hres => ?_)
    obtain ⟨n, hrdx, hnL, hnolf, hparse, hxs, hroom, hfuel⟩ := hres
    simp only [X86WP.afterCall, nlArgs] at hrdx hnL hnolf hparse hroom
    rw [List.length_drop] at hnL
    have hc3 := hv.c_le
    have hval : Json.parseValue (line (x.L.drop c3)) =
        some (.arr (xs.map NatList.numJ), line (x.L.drop (c3 + n))) := by
      rw [hparse, drop_line (by rw [List.length_drop]; exact hnL) hnolf]
    xrun hk
    xcut (.after (c3 + n) (kvs ++ [(key, .arr (xs.map NatList.numJ))]) (sn ||| 2 ^ j)
      (nlCells x.k cc (x.ob + (rowOf x.k j).off) xs f))
    · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, ?_, hfix, ?_⟩
      · show s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c3 + n)
        rw [hrdx, BitVec.ofNat_add, BitVec.add_assoc]
      · exact ⟨by omega, NatList.nolf_add hv.nolf hnolf, hv.cont _ _ hval (by omega),
          ost_natlist hk1 hk5 hob hv.st hv.j_lt hv.key hv.free hvk xs f hxs hroom
            (by simp only [nlArgs] at hfuel; omega)⟩
    · unfold FMem
      rw [hF2 xs f hroom, NatList.ro_split x.p x.L hv.c_le, grantNl_lt r _ (by simp only [dIn]; omega)]
      simp only [nlArgs] at hm ⊢
      xnormt
      xsep hm
    · show 4 * (x.L.length + 1 - (c3 + n)) + 1 < 4 * (x.L.length + 1 - c3) + 2
      omega

end ConLecheX86.Prove.F1.PiObj
