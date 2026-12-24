import ConLecheX86.F2.Prove.F11.Iota.ListEqForms
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)

namespace ConLecheX86.F2.Prove.F11.Iota
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

/-! ## `ib_list_ann_eq` with list A an owned W_IB list -/

/-- The registers and the lists: list A (`as`) the u32 cells at `pa`, list B (`bs`) in the segment. -/
def LL.regsR (σ : RState) (x : LL) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.pa ∧ t.regs.rsi.toBitVec.toNat = x.as.length ∧
    t.regs.rdx.toBitVec.toNat = x.pb ∧ t.regs.rcx.toBitVec.toNat = x.bs.length ∧
    (x.as.length < 2 ^ 32 ∧ ∀ h ∈ x.as, h < 2 ^ 32) ∧ SegList x.base x.ws x.pb x.bs ∧
    (∀ h ∈ x.as, LiveE σ.store h) ∧ ∀ h ∈ x.bs, LiveE σ.store h

section Forms

variable [XHost]

def sigLLR (nd : Nat) : ISig LL Bool where
  regs σ x t := LL.regsR σ x t ∧ x.base.toNat % 8 = 0 ∧ 8 * x.ws.length ≤ 2 ^ 64
  res := resB
  xcells x := IbList (BitVec.ofNat 64 x.pa) (G0.cells32 x.as) ∗ (x.base ↦₆₄* x.ws)
  xacc x := RdOK (BitVec.ofNat 64 x.pa) (4 * x.as.length) ∧ RdOK x.base (8 * x.ws.length)
  out _ _ _ rt rt' := ⌜rt' = rt⌝
  need := 48 + nd

variable (T : TierI)

/-- **`ib_list_ann_eq`** with list A an owned W_IB list (proposed form 4): M4b `listAnnEq fe as bs`. -/
def listAnnEqCR (nd : Nat) : Contract (IArgs T LL) :=
  ibKW T (sigLLR nd) (fun x fe => @listAnnEqF2 RState T.I fe x.as x.bs) (fun _ => True)

end Forms

/-! ## `ib_iota_parts_rel` -/

section Forms2

variable [XHost]

def sigPRA (nd : Nat) : ISig PR Bool where
  regs := PR.regsA
  res := resB
  xcells x := (x.base ↦₆₄* x.ws) ∗ (x.pbase ↦₆₄* x.pws)
  xacc x := RdOK x.base (8 * x.ws.length) ∧ RdOK x.pbase (8 * x.pws.length)
  out _ _ _ rt rt' := memRegion rt (rt'.toNat - rt.toNat)
  need := 48 + nd

variable (T : TierI)

/-- **`ib_iota_parts_rel`** (proposed form 3): `iotaPartsRelC` with `PR.regsA`. -/
def iotaPartsRelCA (L : EnvLink T.V) (nd : Nat) : Contract (IArgs T PR) :=
  ibKW T (sigPRA nd) (fun x fe => @iotaPartsRelF2 RState T.I fe x.cnP x.ci.cv x.rl x.p' x.p x.pd)
    (fun a => ∃ rb i, RuleSlot (L.img a.x.env) a.a.r rb a.a.ci i a.a.rl a.a.rla)

end Forms2

/-! ## A 32-bit load inside an owned W_IB list (`X86WP.Heap.pointsToWords32`) -/

private theorem addr_idx4' {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 4 = 0) :
    ea = a + BitVec.ofNat 64 (4 * (off / 4)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; lia

@[xside] theorem MemRd.of_ibl_in {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {off : Nat}
    (h : P ⊢ IbList a vs ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0) (hoff : off / 4 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD (off / 4) 0#32) := by
  rw [addr_idx4' hk hal]
  rw [IbList, WordList.words32_cell a vs _ hoff, sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-- The handle a load of cell `i` of `cells32 as` gives. -/
theorem cells_val {as : List Handle} {i : Nat} (hi : i < as.length) (hlt : ∀ h ∈ as, h < 2 ^ 32) :
    (BitVec.setWidth 64 ((G0.cells32 as).getD (4 * i / 4) 0#32)).toNat = as[i] := by
  have e : 4 * i / 4 = i := by lia
  have hl : i < (G0.cells32 as).length := by simp only [G0.cells32, List.length_map]; exact hi
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  simp only [G0.cells32, List.getElem_map, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := hlt _ (List.getElem_mem hi)
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (Nat.lt_trans this (by decide))]

/-- The byte offset of cell `i` of a list at `a` (`r` its address, `j` the index register). -/
theorem cell_off {a : Nat} {r j : BitVec 64} {i : Nat} (hr : r.toNat = a) (hj : j.toNat = i) (hi : i < 2 ^ 32) :
    (r + j * 4#64 - BitVec.ofNat 64 a).toNat = 4 * i := by
  have er : BitVec.ofNat 64 a = r := by rw [← hr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e : r + j * 4#64 - r = j * 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [er, e]
  simp only [BitVec.toNat_mul, hj, BitVec.toNat_ofNat]
  lia

end ConLecheX86.F2.Prove.F11.Iota
