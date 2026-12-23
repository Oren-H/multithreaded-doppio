import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.Prove.F9.LpsEqRW
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinListPass2Base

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

variable [XHost]

/-! ## The model's answer -/

/-- `pass2M` as the disjunction the code tests (`n = 0`, or every member's links). -/
theorem pass2M_def (x : LArgs) : pass2M x.st x.d.bw x.o x.hs x.r0 x.n =
    (x.n == 0 || (List.range x.n).all (linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x))) := rfl

/-- **Under `Facts2` the contract's answer is `pass2M`**: PASS 1 held, and `pinListM = pass1M && pass2M` is
con-leche's `pinListOk` of the decoded block against the pinned records (`pinListM_eq`). -/
theorem pass2_answer {x : LArgs} {t s : MachineData} (h : Facts2 x t s) :
    pinListOk x.blk x.pins = pass2M x.st x.d.bw x.o x.hs x.r0 x.n := by
  have e := pinListM_eq h.blockAt h.pins h.wf h.recs h.dec
  rw [← e]
  have e2 : pinListM x.st x.d.bw x.o x.hs x.r0 x.n =
      (pass1M x.st x.d.bw x.o x.hs x.r0 x.n && pass2M x.st x.d.bw x.o x.hs x.r0 x.n) := rfl
  rw [e2, h.pass1, Bool.true_and]

/-- **One member's links fail**: PASS 2 is false. -/
theorem pass2_false {x : LArgs} {i : Nat} (hi : i < x.n)
    (hL : linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x) i = false) :
    pass2M x.st x.d.bw x.o x.hs x.r0 x.n = false := by
  rw [pass2M_def]
  have h0 : (x.n == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    omega
  cases hA : (List.range x.n).all (linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x)) with
  | false => rw [h0]; rfl
  | true =>
    rw [all_range_iff] at hA
    rw [hA i hi] at hL
    cases hL

/-- **Every member's links hold**: PASS 2 is true. -/
theorem pass2_true {x : LArgs} (hL : ∀ i, i < x.n → linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x) i = true) :
    pass2M x.st x.d.bw x.o x.hs x.r0 x.n = true := by
  rw [pass2M_def]
  have : (List.range x.n).all (linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x)) = true :=
    all_range_iff.mpr hL
  rw [this, Bool.or_true]

/-! ## `lps_eq` on two slices of ONE read-write u32 list (`pin_list_ok__lctor`) -/

/-! ## The existentials of the cuts' memory -/

/-- The memory of the cut `.links` (three scratch words unknown). -/
theorem m2_elim3 {x : LArgs} {R : SepProp} {ra : Int64} {t : MachineData} {rsp : BitVec 64}
    {m : DataMem}
    (h : SepProp.Satisfies (∃∗ j : BitVec 64, ∃∗ lp0 : BitVec 64, ∃∗ tt : BitVec 64,
      M2 x R ra t rsp j lp0 tt) m) :
    ∃ j lp0 tt, SepProp.Satisfies (M2 x R ra t rsp j lp0 tt) m := by
  obtain ⟨j, h⟩ := ConLecheX86.Prove.F9.PinList.sat_exists h
  obtain ⟨lp0, h⟩ := ConLecheX86.Prove.F9.PinList.sat_exists h
  obtain ⟨tt, h⟩ := ConLecheX86.Prove.F9.PinList.sat_exists h
  exact ⟨j, lp0, tt, h⟩

/-- The memory of the cut `.l` (the rule counter and the found index unknown). -/
theorem m2_elim2 {x : LArgs} {R : SepProp} {ra : Int64} {t : MachineData} {rsp lp0 : BitVec 64}
    {m : DataMem}
    (h : SepProp.Satisfies (∃∗ j : BitVec 64, ∃∗ tt : BitVec 64, M2 x R ra t rsp j lp0 tt) m) :
    ∃ j tt, SepProp.Satisfies (M2 x R ra t rsp j lp0 tt) m := by
  obtain ⟨j, h⟩ := ConLecheX86.Prove.F9.PinList.sat_exists h
  obtain ⟨tt, h⟩ := ConLecheX86.Prove.F9.PinList.sat_exists h
  exact ⟨j, tt, h⟩

/-- Into the memory of the cut `.l`. -/
theorem m2_intro2 {x : LArgs} {R : SepProp} {ra : Int64} {t : MachineData} {rsp j lp0 tt : BitVec 64}
    {m : DataMem} (h : SepProp.Satisfies (M2 x R ra t rsp j lp0 tt) m) :
    SepProp.Satisfies (∃∗ j : BitVec 64, ∃∗ tt : BitVec 64, M2 x R ra t rsp j lp0 tt) m :=
  Satisfies.mono (Entails.sepExists_intro j) (Satisfies.mono (Entails.sepExists_intro tt) h)

/-- Into the memory of the cuts `.lr j` and `.lt j`. -/
theorem m2_intro1 {x : LArgs} {R : SepProp} {ra : Int64} {t : MachineData} {rsp j lp0 tt : BitVec 64}
    {m : DataMem} (h : SepProp.Satisfies (M2 x R ra t rsp j lp0 tt) m) :
    SepProp.Satisfies (∃∗ tt : BitVec 64, M2 x R ra t rsp j lp0 tt) m :=
  Satisfies.mono (Entails.sepExists_intro tt) h

/-! ## The return -/

/-- The contract's cells at the entry's `rsp`, from the cells at the frame's `rsp` and the frame itself. -/
theorem lcells_close {x : LArgs} {t : MachineData} (j lp0 tt : BitVec 64)
    (hlo : x.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat) :
    Frame x (t.regs.rsp.toBitVec - 120#64) t j lp0 tt ∗ LCells x (t.regs.rsp.toBitVec - 120#64) ⊢
      LCells x t.regs.rsp.toBitVec := by
  refine entails_trans
    (show Frame x (t.regs.rsp.toBitVec - 120#64) t j lp0 tt ∗ LCells x (t.regs.rsp.toBitVec - 120#64) ⊢
      (Frame x (t.regs.rsp.toBitVec - 120#64) t j lp0 tt ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 120#64).toNat - x.lo.toNat)) ∗
      (StoreCells2 x.B x.S x.img ∗ DeclCells x.S x.d ∗ LimitCell x.S x.lim ∗ HCells x.S x.hs)
      from by simp only [LCells]; xent) ?_
  refine entails_trans (sepConj_mono_left (frame_close (x := x) (t := t) t.regs.rsp.toBitVec hlo j lp0 tt)) ?_
  simp only [LCells]
  xent

end ConLecheX86.F2.Prove.F9.PinList
