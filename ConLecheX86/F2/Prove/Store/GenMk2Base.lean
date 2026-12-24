import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.GenMkTail2
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.GenView2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.HdrMask5
import ConLecheX86.F2.Prove.Store.GenFix0
import ConLecheX86.F2.Prove.Store.GenMkTail0

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenMk
open_if_ns ConLecheX86.Prove.Store.GenMk ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

variable [XHost]

/-- `st_mk_sort:` (6 instructions). -/
def sortCode : Program := ⸨prog|
st_mk_sort:
  movq %rdi, %rsi
  movl 0(%r15,%rdi,4), %edi
  andl $512, %edi
  orl $4099, %edi
  movl $6, %r8d
  jmp st_gen_fix0⸩

/-! ## Bit 11 of the makers' header words -/

omit [XHost] in
/-- Bit 11 of an AND whose mask has bit 11 clear is clear. -/
theorem tb11_and {x m : BitVec 32} (hm : m.toNat.testBit 11 = false) : (x &&& m).toNat.testBit 11 = false := by
  rw [BitVec.toNat_and, Nat.testBit_and, hm, Bool.and_false]

omit [XHost] in
/-- Bit 11 of an OR of two words with bit 11 clear is clear. -/
theorem tb11_or {z c : BitVec 32} (hz : z.toNat.testBit 11 = false) (hc : c.toNat.testBit 11 = false) :
    (z ||| c).toNat.testBit 11 = false := by
  rw [BitVec.toNat_or, Nat.testBit_or, hz, hc, Bool.or_false]

omit [XHost] in
/-- Bit 11 of a unit read as a header word is the unit's bit 11. -/
theorem bit11_word (u : BitVec 32) : decide (fld (BitVec.setWidth 64 u) 11 1 = 1) = u.toNat.testBit 11 := by
  rw [ConLecheX86.Hand.F2.HdrMask5.fld11_setWidth, Nat.testBit_eq_decide_div_mod_eq]

omit [XHost] in
/-- A header unit with bit 11 clear: the clause `FvrW` gives a node that is not a free variable, a literal or a node
with children (sort, const). -/
theorem fvr_of_tb {u : BitVec 32} (h : u.toNat.testBit 11 = false) :
    decide (fld (BitVec.setWidth 64 u) 11 1 = 1) = false := by
  rw [bit11_word, h]

omit [XHost] in
/-- The height class of a unit read as a header word is the unit's bits 12 to 15. -/
theorem cls_word (u : BitVec 32) : fld (BitVec.setWidth 64 u) 12 4 = (u.extractLsb' 12 4).toNat := by
  unfold fld
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le u.isLt (by decide)), BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

omit [XHost] in
/-- A header unit made by a mask without the bits 12 to 15 and a constant of class 1 has class 1. -/
theorem cls_and_or {x m c : BitVec 32} (hm : m.extractLsb' 12 4 = 0#4) (hc : c.extractLsb' 12 4 = 1#4) :
    fld (BitVec.setWidth 64 (x &&& m ||| c)) 12 4 = 1 := by
  rw [cls_word, BitVec.extractLsb'_or, BitVec.extractLsb'_and, hm, hc, BitVec.and_zero, BitVec.zero_or]; rfl

omit [XHost] in
/-- The same with one more constant of class 0. -/
theorem cls_and_or_or {x m c d : BitVec 32} (hm : m.extractLsb' 12 4 = 0#4) (hc : (c ||| d).extractLsb' 12 4 = 1#4) :
    fld (BitVec.setWidth 64 (x &&& m ||| c ||| d)) 12 4 = 1 := by
  rw [BitVec.or_assoc]; exact cls_and_or hm hc

/-- The header `sort u` gets, read from the child's header unit. -/
theorem hdr_sort2 {us : List (BitVec 32)} {h : Nat} {st : Store} {u : Nat} (hh : h = u)
    (hlp : (fld (hdrAt us u) 9 1 = 1) = ((st.hdrD u).lp = true)) :
    HdrOK (BitVec.setWidth 64 (us.getD h 0#32 &&& 512#32 ||| 4099#32)) (.e (.sort u))
      (hdrOf st (.e (.sort u))) (st.resOf (.e (.sort u))) := by
  subst hh
  have H := hdr_sort (w := hdrAt us h) hlp
  rwa [show BitVec.setWidth 32 (hdrAt us h) = us.getD h 0#32 from sw32 _] at H

/-! ## `st_mk_sort` -/

theorem r_sort {k : Nat} (hk : XInfixAt sortCode k)
    (hgf : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0"))
    (x : MkSort.Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts "st_mk_sort" MkSort.mkSortC x R ra t).Region (MkSort.mkSortC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hu, hdi⟩, hacc, hstk⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc.1
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨vu, hvu⟩ := live_of_decodeL hu
  obtain ⟨hul, hu32⟩ := live_facts hok hvu
  have hdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  rw [show MkSort.mkSortC.pre x t.noMem = (StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec x.img ∗
    GenCells t.noMem.regs.r14.toBitVec x.g) from rfl]
  delta StoreCells2 HotCellsApp2 HotCells; try dsimp only
  rw [← h14, ← h15]
  xrun hk
  refine exit_runs (fun m hm => ?_)
  refine fix_jump0 (C := MkSort.mkSortC) (x := x) (xf := ⟨x.st, x.img, x.g, .e (.sort x.u)⟩) (F := emp) hgf
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => trivial) (fun _ _ h => h) (fun _ h => Or.inl h)
  · exact hsp
  · exact hsaved
  · exact hdf
  · exact hkept
  · exact hal
  · simp only [GenFix0.genFix0C, StoreCells2, HotCellsApp2, HotCells, emp_sepConj, MachineData.noMem]; exact hm
  · refine ⟨hok, hg, hp, hu, rfl, rfl, hdr32 _, ?_, trivial, ?_, ?_, rfl, rfl, rfl⟩
    · exact hdr_sort2 hdi (live_hdr hok hvu).lp
    · refine ⟨?_, cls_and_or (by decide) (by decide)⟩
      show decide (fld _ 11 1 = 1) = false
      exact fvr_of_tb (tb11_or (tb11_and (by decide)) (by decide))
    · show s.regs.rdi.toBitVec = pack x.u 0
      exact pack0_of hdi hu32
  · exact hacc
  · exact hstk
  · intro u
    simp only [GenFix0.genFix0C, MkSort.mkSortC, sepConj_emp, MachineData.noMem, h14, h15]
    exact entails_refl _

/-- **`st_mk_sort` meets its contract** at every placement `k`, given `st_gen_fix`'s contract. -/
theorem sort_meets_code {k : Nat} (hk : XInfixAt sortCode k)
    (hgf : GenFix0.genFix0C.Meets 0 (Kraken.Labels.label! "st_gen_fix0")) :
    MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts "st_mk_sort" MkSort.mkSortC x R ra t).runs_label (fun | .entry => r_sort hk hgf x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-! ## `st_mk_const` -/

/-- The constant's header word, set branch: `4100 | F_LP`, read from the child's header unit. -/
theorem toNat_c4100' (us : List (BitVec 32)) (h : Nat) :
    (BitVec.setWidth 64 (us.getD h 0#32 &&& 512#32 ||| 4100#32)).toNat =
      4100 + 512 * fld (hdrAt us h) 9 1 + 1024 * 0 := by
  have H := toNat_c4100 (hdrAt us h)
  rw [show BitVec.setWidth 32 (hdrAt us h) = us.getD h 0#32 from sw32 _] at H
  omega

/-- The constant's header word, clear branch: `4100 | F_LP | F_NRES`. -/
theorem toNat_c5124' (us : List (BitVec 32)) (h : Nat) :
    (BitVec.setWidth 64 (us.getD h 0#32 &&& 512#32 ||| 1024#32 ||| 4100#32)).toNat =
      4100 + 512 * fld (hdrAt us h) 9 1 + 1024 * 1 := by
  have H := toNat_c5124 (hdrAt us h)
  rw [show BitVec.setWidth 32 (hdrAt us h) = us.getD h 0#32 from sw32 _] at H
  omega

omit [XHost] in
/-- The declaration unit is not zero: `n` is installed, the node resolves. -/
theorem decl_res_ne2 {st : Store} {us : List (BitVec 32)} {j n : Nat} (hj : j = n) (hdw : DeclWordOK2 st us)
    (hn : (st.decodeN n).isSome) (h : (us.getD (j + 4) 0#32 == 0#32) = false) :
    (0 = 1) = ((st.declOf n != 0) = false) := by
  subst hj
  have hz : (us.getD (j + 4) 0#32).toNat ≠ 0 := by
    intro h0
    have : us.getD (j + 4) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
    rw [this] at h
    exact absurd h (by decide)
  have hd : st.declOf j ≠ 0 := fun h0 => hz ((hdw.unit hn).2 h0)
  simp [hd]

omit [XHost] in
/-- The declaration unit is zero: `n` is not installed, the node does not resolve. -/
theorem decl_res_eq2 {st : Store} {us : List (BitVec 32)} {j n : Nat} (hj : j = n) (hdw : DeclWordOK2 st us)
    (hn : (st.decodeN n).isSome) (h : us.getD (j + 4) 0#32 = 0#32) :
    (1 = 1) = ((st.declOf n != 0) = false) := by
  subst hj
  have hz : (us.getD (j + 4) 0#32).toNat = 0 := by rw [h]; rfl
  have hd : st.declOf j = 0 := (hdw.unit hn).1 hz
  simp [hd]

theorem hdr_const2 {img : List (BitVec 32)} {h : Nat} {st : Store} {n us : Nat} {b10 : Nat} (hh : h = us)
    (hb10 : b10 < 2) (hlp : (fld (hdrAt img us) 9 1 = 1) = ((st.hdrD us).lp = true))
    (hres : (b10 = 1) = ((st.declOf n != 0) = false))
    {y : BitVec 64} (ey : y.toNat = 4100 + 512 * fld (hdrAt img h) 9 1 + 1024 * b10) :
    HdrOK y (.e (.const n us)) (hdrOf st (.e (.const n us))) (st.resOf (.e (.const n us))) := by
  subst hh
  exact hdr_const hb10 hlp hres ey

omit [XHost] in
theorem hdrOK_of11 {w : BitVec 64} {v : Node} {hd : Hdr} {res : Bool} {b8 b9 b10 b11 : Nat}
    (e : w.toNat = tagOf v + 4096 + 256 * b8 + 512 * b9 + 1024 * b10 + 2048 * b11) (htag : tagOf v < 256)
    (h8 : b8 < 2) (h9 : b9 < 2) (h10 : b10 < 2) (h11 : b11 < 2)
    (hf8 : (b8 = 1) = (hd.fv = true)) (hf9 : (b9 = 1) = (hd.lp = true)) (hf10 : (b10 = 1) = (res = false))
    (hl : hd.lbr = 0) : HdrOK w v hd res := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold fld <;> rw [e]
  · omega
  · rw [← hf8]; apply propext; omega
  · rw [← hf9]; apply propext; omega
  · rw [← hf10]; apply propext; omega
  · rw [hl]; omega

theorem toNat_c4354_fvr (us : List (BitVec 32)) (h : Nat) {b : Nat} (hb : b < 2) {C : BitVec 32}
    (hC : C.toNat = 2048 * b) :
    (BitVec.setWidth 64 (us.getD h 0#32 &&& 1536#32 ||| 4354#32 ||| C)).toNat =
      4354 + 512 * fld (hdrAt us h) 9 1 + 1024 * fld (hdrAt us h) 10 1 + 2048 * b := by
  have HA := toNat_c4354 (hdrAt us h)
  rw [show BitVec.setWidth 32 (hdrAt us h) = us.getD h 0#32 from sw32 _] at HA
  have hlt := (us.getD h 0#32 &&& 1536#32 ||| 4354#32).isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at HA
  have hlt2 := (us.getD h 0#32 &&& 1536#32 ||| 4354#32 ||| C).isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.toNat_or, hC, HA]
  have h9 : fld (hdrAt us h) 9 1 < 2 := Nat.mod_lt _ (by decide)
  have h10 : fld (hdrAt us h) 10 1 < 2 := Nat.mod_lt _ (by decide)
  generalize fld (hdrAt us h) 9 1 = p at h9 ⊢
  generalize fld (hdrAt us h) 10 1 = q at h10 ⊢
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide

theorem hdr_fvar5 {us : List (BitVec 32)} {h : Nat} {st : Store} {idx ty : Nat} (hh : h = ty)
    (hlp : (fld (hdrAt us ty) 9 1 = 1) = ((st.hdrD ty).lp = true))
    (hres : (fld (hdrAt us ty) 10 1 = 1) = (st.resBit ty = false)) {b : Nat} (hb : b < 2) {C : BitVec 32}
    (hC : C.toNat = 2048 * b) :
    HdrOK (BitVec.setWidth 64 (us.getD h 0#32 &&& 1536#32 ||| 4354#32 ||| C)) (.e (.fvar idx ty))
      (hdrOf st (.e (.fvar idx ty))) (st.resOf (.e (.fvar idx ty))) := by
  subst hh
  have h9 : fld (hdrAt us h) 9 1 < 2 := Nat.mod_lt _ (by decide)
  have h10 : fld (hdrAt us h) 10 1 < 2 := Nat.mod_lt _ (by decide)
  refine hdrOK_of11 (b8 := 1) (b9 := fld (hdrAt us h) 9 1) (b10 := fld (hdrAt us h) 10 1) (b11 := b) ?_
    (by show 2 < 256; decide) (by decide) h9 h10 hb ?_ hlp hres rfl
  · rw [toNat_c4354_fvr us h hb hC]
    show _ = 2 + 4096 + 256 * 1 + 512 * fld (hdrAt us h) 9 1 + 1024 * fld (hdrAt us h) 10 1 + 2048 * b
    omega
  · show (1 = 1) = (true = true); simp

theorem fvar_fvr {us : List (BitVec 32)} {h idx : Nat} {b : Nat} (hb : b < 2) (hbi : (b = 1) = (8 ≤ idx))
    {C : BitVec 32} (hC : C.toNat = 2048 * b) :
    decide (fld (BitVec.setWidth 64 (us.getD h 0#32 &&& 1536#32 ||| 4354#32 ||| C)) 11 1 = 1) = decide (8 ≤ idx) := by
  have e := toNat_c4354_fvr us h hb hC
  have h9 : fld (hdrAt us h) 9 1 < 2 := Nat.mod_lt _ (by decide)
  have h10 : fld (hdrAt us h) 10 1 < 2 := Nat.mod_lt _ (by decide)
  have hf : fld (BitVec.setWidth 64 (us.getD h 0#32 &&& 1536#32 ||| 4354#32 ||| C)) 11 1 = b := by
    unfold fld
    rw [e]
    omega
  rw [hf]
  exact decide_eq_decide.mpr (Iff.of_eq hbi)

/-- The `fvar` header word has height class 1, whatever its type's class is. -/
theorem fvar_cls {us : List (BitVec 32)} {h : Nat} {b : Nat} (hb : b < 2) {C : BitVec 32} (hC : C.toNat = 2048 * b) :
    fld (BitVec.setWidth 64 (us.getD h 0#32 &&& 1536#32 ||| 4354#32 ||| C)) 12 4 = 1 := by
  have e := toNat_c4354_fvr us h hb hC
  have h9 : fld (hdrAt us h) 9 1 < 2 := Nat.mod_lt _ (by decide)
  have h10 : fld (hdrAt us h) 10 1 < 2 := Nat.mod_lt _ (by decide)
  unfold fld at e h9 h10 ⊢
  rw [e]
  omega

omit [XHost] in
/-- The bit `cmpq $8, %rdi; cmovael %r9d, %r11d` leaves in `r11d` (`r9d` = 2048, `r11d` = 0 before): 2048 exactly when
`idx ≥ 8`. -/
theorem cmov_fvr {r : BitVec 64} {idx : Nat} (hr : r.toNat = idx) :
    (if r.ult 8#64 = false then 2048#32 else 0#32).toNat = 2048 * (if 8 ≤ idx then 1 else 0) := by
  have e : r.ult 8#64 = decide (idx < 8) := by
    rw [BitVec.ult_eq_decide, hr]
    try rfl
  rw [e]
  by_cases h : 8 ≤ idx
  · rw [if_pos h, if_pos (decide_eq_false (by omega))]
    try rfl
    try decide
  · rw [if_neg h, if_neg (by simp only [decide_eq_false_iff_not, Classical.not_not]; omega)]
    try rfl
    try decide

omit [XHost] in
theorem cmov_b_lt (idx : Nat) : (if 8 ≤ idx then 1 else 0) < 2 := by
  split <;> decide

omit [XHost] in
theorem cmov_b_eq (idx : Nat) : ((if 8 ≤ idx then 1 else 0) = 1) = (8 ≤ idx) := by
  by_cases h : 8 ≤ idx
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]

end ConLecheX86.F2.Prove.Store.GenMk
