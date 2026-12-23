import ConLecheX86.F2.Prove.Head.AreaC
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Models.Head.ForceLink
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop)

namespace ConLecheX86.F2.Prove.Head

/-- The arguments of `wm_inst` and `wm_inst_l`: the term, the slot index of its environment's top, the constant whose levels are to come. -/
structure InA where
  t : Handle
  e : Nat
  L : Handle

variable (Gd : Nat → Expr → Prop)

/-- The slot stands for something; every environment in it lies at or above `lo`. -/
def foWf (Lv : Store → Handle → Expr → Expr → Prop) (i : Nat) (lo : Nat) (A : Area) (σ : RState) : Prop := ∃ bt hi X, SlotR Gd Lv σ.store A lo bt hi i X

/-- The term with its levels stands for something under its environment. -/
def inWf (Lv : Store → Handle → Expr → Expr → Prop) (x : InA) (lo : Nat) (A : Area) (σ : RState) : Prop :=
  ∃ bt hi T T' V, σ.store.decodeE x.t = some T ∧ σ.store.lbr x.t < satLbr ∧ Lv σ.store x.L T T' ∧ EnvR Gd Lv σ.store A lo bt hi x.e V ∧ Gd V.length T'

variable (Lv : EnvV → Store → Handle → Expr → Expr → Prop) (lr : EnvV → Handle → Handle → Array Handle → RM Handle)
variable [XHost] (V : KView) (wm : WMem V)

def forceC (n : Nat) : Contract (KArgs V (ArA Nat)) :=
  arC V wm { regs := fun _ i t => t.regs.rdi.toBitVec = t.regs.rbp.toBitVec + BitVec.ofNat 64 (Area.off i),
             res := fun v _ s => (s.regs.rax.toBitVec.setWidth 32).toNat = v }
    (fun i A fe => wmForceHF2 (lr fe) A i) (fun i lo A fe σ => foWf Gd (Lv fe) i lo A σ) n

/-- `wm_inst(rdi = t, rsi = the top of its environment)`; a term without a variable is given back whatever `rsi` is. -/
def instC (n : Nat) : Contract (KArgs V (ArA InA)) :=
  arC V wm { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.t ∧ x.L = 0 ∧
               (σ.store.lbr x.t = 0 ∨ t.regs.rsi.toBitVec = t.regs.rbp.toBitVec + BitVec.ofNat 64 (Area.off x.e)),
             res := fun v _ s => s.regs.rax.toBitVec.toNat = v }
    (fun x A fe => wmInstHF2 (lr fe) A x.t x.e) (fun x lo A fe σ => inWf Gd (Lv fe) x lo A σ) n

/-- `wm_inst_l(rdi = t, rsi = the top, rdx = L)`. -/
def instLC (n : Nat) : Contract (KArgs V (ArA InA)) :=
  arC V wm { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.t ∧ t.regs.rdx.toBitVec.toNat = x.L ∧ x.L ≠ 0 ∧
               (σ.store.lbr x.t = 0 ∨ t.regs.rsi.toBitVec = t.regs.rbp.toBitVec + BitVec.ofNat 64 (Area.off x.e)),
             res := fun v _ s => s.regs.rax.toBitVec.toNat = v }
    (fun x A fe => wmInstLHF2 (lr fe) A x.t x.e x.L) (fun x lo A fe σ => inWf Gd (Lv fe) x lo A σ) n

/-! ## The area's words as the code reads them -/

omit [XHost] in
/-- The slots' words from the slot `i` on, at the slot's address. -/
theorem hp_split (b : BitVec 64) {A : Area} (hA : A.Wf) {i : Nat} (hi : i < Area.nSlots) :
    X86WP.Heap.pointsToWords32 (b + 128#64) A.hp =
      X86WP.Heap.pointsToWords32 (b + 128#64) (A.hp.take i) ∗ X86WP.Heap.pointsToWords32 (b + BitVec.ofNat 64 (Area.off i)) (A.hp.drop i) := by
  have h := ConLecheX86.Prove.F7.WhnfCore.p32_take_drop (b + 128#64) A.hp i
  simp only [← ConLecheX86.Prove.F7.p32_eq] at h
  have hl : (A.hp.take i).length = i := by rw [List.length_take, hA.hp]; simp only [Area.nSlots] at hi; omega
  rw [h, hl, show b + 128#64 + BitVec.ofNat 64 (4 * i) = b + BitVec.ofNat 64 (Area.off i) by
    simp only [Area.off]; rw [BitVec.add_assoc, show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, BitVec.ofNat_add_ofNat]]

omit [XHost] in
theorem rc_split (b : BitVec 64) {A : Area} (hA : A.Wf) {o : Nat} (ho : A.Made o) :
    X86WP.Heap.pointsToWords32 (b + 8320#64) A.rc =
      X86WP.Heap.pointsToWords32 (b + 8320#64) (A.rc.take ((o - Area.recLo) / 4)) ∗
        X86WP.Heap.pointsToWords32 (b + BitVec.ofNat 64 o) (A.rc.drop ((o - Area.recLo) / 4)) := by
  have h := ConLecheX86.Prove.F7.WhnfCore.p32_take_drop (b + 8320#64) A.rc ((o - Area.recLo) / 4)
  simp only [← ConLecheX86.Prove.F7.p32_eq] at h
  have h1 := ho.lo; have h2 := ho.hi; have h3 := ho.al; have h4 := hA.hi
  simp only [Area.recLo, Area.recHi] at h1 h4 ⊢
  have hl : (A.rc.take ((o - 8320) / 4)).length = (o - 8320) / 4 := by rw [List.length_take, hA.rc]; omega
  simp only [Area.recLo] at h
  rw [h, hl, show b + 8320#64 + BitVec.ofNat 64 (4 * ((o - 8320) / 4)) = b + BitVec.ofNat 64 o by
    rw [BitVec.add_assoc, show (8320#64 : BitVec 64) = BitVec.ofNat 64 8320 from rfl, BitVec.ofNat_add_ofNat]; congr 2; omega]

omit [XHost] in
theorem getD_drop (l : List (BitVec 32)) (i j : Nat) : (l.drop i).getD j 0#32 = l.getD (i + j) 0#32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

omit [XHost] in
/-- A write behind the split is a write of the whole list. -/
theorem set_drop (l : List (BitVec 32)) (i j : Nat) (v : BitVec 32) : (l.set (i + j) v).take i = l.take i ∧ (l.set (i + j) v).drop i = (l.drop i).set j v := by
  constructor
  · rw [List.take_set_of_le (by omega)]
  · rw [List.drop_set]; simp only [Nat.add_sub_cancel_left]; rw [ite_eq_right (by omega)]

end ConLecheX86.F2.Prove.Head
