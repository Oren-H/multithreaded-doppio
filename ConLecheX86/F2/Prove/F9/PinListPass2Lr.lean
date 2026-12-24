import ConLecheX86.F2.Prove.F9.PinListPass2Base
import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.Prove.F9.BasisHitAt
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinListPass2Lr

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

/-! ## Opening the ghost value of a cut's memory under a `wpS` -/

/-! ## The slots of a pinned recursor record are inside the H area -/

/-- **Under `Facts2`, the pin record of member `i ≥ nT + nC` is a recursor record**, so the rule count slot and
every rule's first slot are inside the H area. -/
theorem lr_slots {x : LArgs} {t s : MachineData} (h : Facts2 x t s) {i : Nat} (hi : i < x.n)
    (hntc : ntcv x ≤ i) :
    recBase (x.r0 + i) + 9 < x.hs.length ∧
      ∀ q, q < nRv x i → recBase (x.r0 + i) + 10 + 8 * q < x.hs.length := by
  have hlp : x.pins.length = x.n := recsG_length h.recs
  have hip : i < x.pins.length := by omega
  have hg : recG gH (recBase (x.r0 + i)) = some x.pins[i] :=
    recsG_get h.recs (List.getElem?_eq_getElem hip)
  have hpi : PinAt x.st x.hs (recBase (x.r0 + i)) x.pins[i] := pinAt_of h.pins hg
  have e1 : pass1M x.st x.d.bw x.o x.hs x.r0 x.n =
      (ntcv x + cntR (hw x) == x.n && (List.range x.n).all fun q =>
        memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) q) (memb x q) (recBase (x.r0 + q))) := rfl
  have h1 := h.pass1
  rw [e1] at h1
  simp only [Bool.and_eq_true, beq_iff_eq, all_range_iff] at h1
  have hTle : nTv x ≤ ntcv x := by simp only [nTv, ntcv]; omega
  have hcls : clsOf (nTv x) (ntcv x) i = 3 := by
    simp only [clsOf, show ¬ i < nTv x by omega, show ¬ i < ntcv x by omega, ↓reduceIte]
  have hk3 : kindCode x.pins[i] = 3 := by
    rw [← hpi.kind, ← (memberOkM_true (h1.2 i hi)).1]; exact hcls
  have hhs : x.hs.length = cBIH := h.pins.1
  obtain ⟨cv, mI, rP, isK, rules, hpc⟩ :
      ∃ cv mI rP isK rules, x.pins[i] = .recInfo cv mI rP isK rules := by
    cases hcc : x.pins[i] with
    | recInfo cv mI rP isK rules => exact ⟨cv, mI, rP, isK, rules, rfl⟩
    | _ => rw [hcc] at hk3; simp [kindCode] at hk3
  rw [hpc] at hpi hg
  obtain ⟨-, -, -, -, -, hf⟩ := hpi
  obtain ⟨-, -, -, h9, -⟩ := hf
  obtain ⟨hgr, hru⟩ := ConLecheX86.Prove.F9.PinList.lr_recG_rec hg
  refine ⟨by rw [hhs]; exact ConLecheX86.Prove.F9.PinList.lr_gR_lt hgr, fun q hq => ?_⟩
  rw [hhs]
  have hnr : nRv x i = rules.length := h9
  exact ConLecheX86.Prove.F9.PinList.lr_ruleG_lt (hru q (by omega))

/-- **Member `i`'s four words are inside BLOCK** (the block view's `top`, which is inside the word list). -/
theorem lr_memb_lt {x : LArgs} {t s : MachineData} (h : Facts2 x t s) {i : Nat} (hi : i < x.n) :
    memb x i + 4 ≤ x.d.bw.length := by
  obtain ⟨nT, nC, nR, hT, hC, hR, hlen, hhdr, hkind, htop, hms⟩ := h.blockAt
  have eTC : ntcv x = nT + nC := by
    show cntT (hdrW x.d.bw x.o) + cntC (hdrW x.d.bw x.o) = nT + nC
    unfold cntT cntC hdrW; rw [hhdr]; omega
  have eR : cntR (hw x) = nR := by
    show cntR (hdrW x.d.bw x.o) = nR
    unfold cntR hdrW; rw [hhdr]; omega
  have hcnt := h.cnt
  have hil : i < x.block.length := by omega
  have hmw : memb x i = x.o + 1 + membersWords (x.block.take i) := by
    show memW x.d.bw x.o (ntcv x) i = _
    rw [eTC]
    exact memW_eq (by omega) hms (fun q hq => hkind q hq) i (by omega)
  have h1 := membersWords_take_succ (ms := x.block) (i := i) hil
  have h2 := BlkMember.membersWords_take_le x.block (i + 1)
  have h3 := BlkMember.ciWords_ge x.block[i]
  have h4 := h.tle
  omega

/-! ## The addresses -/

/-! ## The reads, with the rest of the assertion left to the cancellation -/

/-- `Facts2` reads only `rsp`, `r14`, `r15`, the direction flag and the `Kept` fields of the state. -/
theorem lr_facts2 {x : LArgs} {t s s' : MachineData} (h : Facts2 x t s)
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hkept : Kept t s') :
    Facts2 x t s' :=
  ⟨by rw [hrsp]; exact h.rsp, by rw [h14]; exact h.r14, by rw [h15]; exact h.r15,
   by rw [hdf]; exact h.df, hkept,
   h.cnt, h.pass1, h.blockAt, h.dec, h.recs, h.wf, h.pins, h.tle, h.blen, h.n16, h.stk, h.slack,
   h.area, h.al, h.t14, h.t15, h.accB, h.accBB, h.accBlk, h.accH, h.accLim⟩

/-! ## The region -/

end ConLecheX86.F2.Prove.F9.PinList
