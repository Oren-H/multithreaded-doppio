import ConLecheX86.F2.Prove.F9.PinListPass2Base
import ConLecheX86.Prove.F9.BasisHitAt
import ConLecheX86.Prove.F9.BlkMember
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinListPass2L

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl
open_if_ns ConLecheX86.F2.Prove.F9.PinsB

namespace ConLecheX86.F2.Prove.F9.PinList
open_if_ns ConLecheX86.Prove.F9.PinList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinList

/-! ## Small word facts -/

/-! ## The member walk of PASS 2 -/

/-- Member `i + 1` of a TYPE or CTOR member is four words on. -/
theorem l_memb_succ {x : LArgs} {i : Nat} (hi : i < ntcv x) : memb x (i + 1) = memb x i + 4 := by
  simp only [memb, memW, hi, ↓reduceIte, Nat.add_zero]

/-! ## `lps_eq`'s answer on the two slices is the equality of `lpsL` -/

variable [XHost]

/-- **What `Facts2`'s BLOCK view gives the member walk**: the block has `n` members, member `i` is at
`memb x i`, it decodes, and its four words are inside BLOCK. -/
theorem l_blk {x : LArgs} {t s : MachineData} (h : Facts2 x t s) :
    x.block.length = x.n ∧
      (∀ i, i ≤ x.n → memb x i = x.o + 1 + membersWords (x.block.take i)) ∧
      (∀ i (hi : i < x.block.length), MemberAt x.d.bw x.d.top (memb x i) x.block[i]) ∧
      (∀ i, i < x.n → memb x i + 4 ≤ x.d.top) := by
  obtain ⟨nT, nC, nR, hT16, hC16, hR16, hlen, hhdr, hkind, htop, hms⟩ := h.blockAt
  have eC : ntcv x = nT + nC := by
    simp only [ntcv, hw, cntT, cntC, hdrW]; rw [hhdr]; lia
  have eR : cntR (hw x) = nR := by
    simp only [cntR, hw, hdrW]; rw [hhdr]; lia
  have hcnt := h.cnt
  rw [eC, eR] at hcnt
  have hlen' : x.block.length = x.n := by lia
  have hmw : ∀ i, i ≤ x.block.length → memb x i = x.o + 1 + membersWords (x.block.take i) := by
    intro i hi
    simp only [memb, eC]
    exact memW_eq (by lia) hms (fun i hi => hkind i hi) i hi
  refine ⟨hlen', fun i hi => hmw i (by lia), fun i hi => ?_, fun i hi => ?_⟩
  · have hg := MembersAt.get hms i hi
    rw [← hmw i (Nat.le_of_lt hi)] at hg
    exact hg
  · have hib : i < x.block.length := by lia
    rw [hmw i (by lia)]
    have h1 := membersWords_take_succ hib
    have h2 := ConLecheX86.Prove.F9.PinList.l_mw_take_le x.block (i + 1)
    have h3 := ConLecheX86.Prove.F9.PinList.l_ciWords_ge x.block[i]
    lia

/-! ## A member's level-parameter list, inside BLOCK -/

/-- **Member `i`'s level-parameter list is inside BLOCK**, read as u32 cells of `halves`. -/
theorem l_lps_rd {x : LArgs} {t s : MachineData} (h : Facts2 x t s) {i : Nat} (hi : i < x.n) :
    2 * Lv x i + 1 + u32At x.d.bw (Lv x i) 0 ≤ 2 * x.d.bw.length := by
  obtain ⟨hlen, -, hmem, -⟩ := l_blk h
  have hib : i < x.block.length := by lia
  have hl := ConLecheX86.Prove.F9.PinList.l_lps_of_member (hmem i hib)
  obtain ⟨h1, h2, -⟩ := hl
  have htle := h.tle
  show 2 * hi32 x.d.bw (memb x i + 1) + 1 +
    u32At x.d.bw (hi32 x.d.bw (memb x i + 1)) 0 ≤ 2 * x.d.bw.length
  rw [h2]
  simp only [lpsWords] at h1
  lia

/-! ## The existentials of the cuts' memory, inside a `wpS` -/

theorem l_wpS3 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {x : LArgs} {R : SepProp} {ra : Int64} {t : MachineData} {rsp : BitVec 64}
    (h : ∀ j lp0 tt : BitVec 64, wpS p Q E s (SepProp.Satisfies (M2 x R ra t rsp j lp0 tt))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ j : BitVec 64, ∃∗ lp0 : BitVec 64, ∃∗ tt : BitVec 64,
      M2 x R ra t rsp j lp0 tt)) := by
  intro m hm
  obtain ⟨j, lp0, tt, hm'⟩ := m2_elim3 hm
  exact h j lp0 tt m hm'

theorem l_wpS2 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {x : LArgs} {R : SepProp} {ra : Int64} {t : MachineData} {rsp lp0 : BitVec 64}
    (h : ∀ j tt : BitVec 64, wpS p Q E s (SepProp.Satisfies (M2 x R ra t rsp j lp0 tt))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ j : BitVec 64, ∃∗ tt : BitVec 64,
      M2 x R ra t rsp j lp0 tt)) := by
  intro m hm
  obtain ⟨j, tt, hm'⟩ := m2_elim2 hm
  exact h j tt m hm'

/-! ## The frame may be read and written -/

theorem l_wrF {x : LArgs} {t s : MachineData} (h : Facts2 x t s) :
    X86WP.WrOK s.regs.rsp.toBitVec 128 := by
  refine (h.area.guard (slack := 128) h.stk).2.within ?_
  rw [h.rsp]
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem l_rdF {x : LArgs} {t s : MachineData} (h : Facts2 x t s) :
    X86WP.RdOK s.regs.rsp.toBitVec 128 := X86WP.RdOK.of_wr (l_wrF h)

theorem l_r14 {x : LArgs} {t s : MachineData} (h : Facts2 x t s) (hS : t.regs.r14.toBitVec = x.S) :
    s.regs.r14 = t.regs.r14 := UInt64.toBitVec_inj.mp (h.r14.trans hS.symm)

theorem l_r15 {x : LArgs} {t s : MachineData} (h : Facts2 x t s) (hS : t.regs.r15.toBitVec = x.B) :
    s.regs.r15 = t.regs.r15 := UInt64.toBitVec_inj.mp (h.r15.trans hS.symm)

/-- The facts travel to every state with the same frame pointer, `r14`, `r15`, flag and `Kept`. -/
theorem l_facts2 {x : LArgs} {t s s' : MachineData} (h : Facts2 x t s)
    (hsp : s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120#64)
    (h14 : s'.regs.r14.toBitVec = x.S) (h15 : s'.regs.r15.toBitVec = x.B)
    (hdf : s'.df = false) (hkept : Kept t s') : Facts2 x t s' :=
  { h with rsp := hsp, r14 := h14, r15 := h15, df := hdf, kept := hkept }

/-- **Member `i`'s four words are inside BLOCK's word list** (`l_blk` and `Facts2.tle`). -/
theorem l_memb_lt {x : LArgs} {t s : MachineData} (h : Facts2 x t s) {i : Nat} (hi : i < x.n) :
    memb x i + 4 ≤ x.d.bw.length := by
  have h4 := (l_blk h).2.2.2 i hi
  have := h.tle
  lia

/-- **The end of the function in the X form** (`pl_ret` through `l_outX`). -/
theorem l_pl_retX {x : LArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {j lp0 tt : BitVec 64}
    (hlo : x.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if pinListOk x.blk x.pins then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      Frame x (t.regs.rsp.toBitVec - 120#64) t j lp0 tt ∗ (LCells x (t.regs.rsp.toBitVec - 120#64) ∗ R)) :
    pinListX.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.Prove.F9.PinList.l_outX ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  simp only [pinListC, BitVec.sub_zero] at hm ⊢
  have hm' : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((Frame x (t.regs.rsp.toBitVec - 120#64) t j lp0 tt ∗ LCells x (t.regs.rsp.toBitVec - 120#64)) ∗ R) := by
    rw [memRegion_zero, emp_sepConj]
    refine Satisfies.mono ?_ hm
    xent
  refine Satisfies.mono ?_ hm'
  exact sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (entails_refl _) (sepConj_mono_left (lcells_close j lp0 tt hlo)))

/-! ## The region of the cut `pin_list_ok__l` (the member loop) -/

end ConLecheX86.F2.Prove.F9.PinList
