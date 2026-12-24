import ConLecheX86.F2.Prove.Walk.WnRest
import ConLecheX86.F2.Prove.Walk.WnGDefs
import ConLecheX86.F2.Prove.Walk.LrAsm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-! ## The place -/

def slotW (k : BitVec 64) : Nat := (BitVec.setWidth 32 ((k * 18446744072069020081#64) >>> 29)).toNat / 2 % 2 ^ 17

theorem slotW_lt (k : BitVec 64) : slotW k < wnSlots := Nat.mod_lt _ (by decide)

theorem slotW_reg (k : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 ((k * 18446744072069020081#64) >>> 29) &&& 262142#32) = BitVec.ofNat 64 (2 * slotW k) := by
  unfold slotW
  generalize BitVec.setWidth 32 ((k * 18446744072069020081#64) >>> 29) = y
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (262142#32).toNat = (2 ^ 17 - 1) <<< 1 by decide, ConLecheX86.Prove.Store.and_mask, BitVec.toNat_ofNat]
  have := y.isLt
  lia

/-! ## The hit -/

section Hit

variable {q : Rest} {args : Array Handle} {n B : Nat} {st : Store} {N : Nat} {wn : List (BitVec 64)}

theorem NInvQ.hit_at (h : NInvQ q args n B st N wn) {j : Nat} (hj : j < wnSlots) {e d : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) (hk : nKey wn j = keyN e d N) {E : Expr}
    (hE : st.decodeE e = some E) (hq : q.other E = false) : StableAt args n n e d st (nRes wn j).toNat := by
  obtain ⟨E', hE', hs⟩ := h j hj e d hk he hd
  obtain rfl := Option.some.inj (hE.symm.trans hE')
  rw [hq, ite_eq_right (by decide)] at hs
  exact hs.2.2.2

theorem NInvQ.hitO_at (h : NInvQ q args n B st N wn) {j : Nat} (hj : j < wnSlots) {e d : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) (hk : nKey wn j = keyN e d N) {E : Expr}
    (hE : st.decodeE e = some E) (hq : q.other E = true) : q.slot st e d n (nRes wn j) := by
  obtain ⟨E', hE', hs⟩ := h j hj e d hk he hd
  obtain rfl := Option.some.inj (hE.symm.trans hE')
  rw [hq, ite_eq_left rfl] at hs
  exact hs

end Hit

end ConLecheX86.F2.Prove.Walk.Wn

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn (NInvQ nKey nRes keyN wnSlots)

theorem num_hit_at {ks us : List Handle} {args : Array Handle} {n B : Nat} {st : Store} {N : Nat} {wn : List (BitVec 64)} (h : NInvQ (lrRest ks us args n) args n B st N wn)
    {j : Nat} (hj : j < wnSlots) {e d : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) (hk : nKey wn j = keyN e d N) {E : Expr} (hE : st.decodeE e = some E) (hlp : E.hasLevelParam = true) :
    Fix (go ks us args n n e d) st (nRes wn j).toNat ∧ (st.decodeE (nRes wn j).toNat).isSome :=
  h.hitO_at hj he hd hk hE (other_lp hlp)

theorem meets_at [XHost] {V : Tables2} {Λ : LvSide} {dd : Nat} {C : Contract (LrArgs V Λ)} {e : Int64} (pl : LrArgs V Λ → MachineData → Wn.Place) (hpre : ∀ x p t, C.pre { x with pl := p } t = C.pre x t)
    (hargs : ∀ x p t, C.args x t → C.args { x with pl := p } t) (hacc : ∀ x p t, C.acc x t → C.acc { x with pl := p } t)
    (hpost : ∀ x p t s, C.post { x with pl := p } t s ⊢ C.post x t s) (hres : ∀ x p t s, C.res { x with pl := p } t s → C.res x t s)
    (hends : ∀ x p t a s, C.ends { x with pl := p } t a s → C.ends x t a s) (hpl : ∀ x p t, pl { x with pl := p } t = pl x t)
    (h : Contract.Meets { C with args := fun x t => C.args x t ∧ x.pl = pl x t } dd e) : C.Meets dd e := by
  refine Contract.Meets.refine h fun x t m R ha hc _ => ?_
  refine ⟨{ x with pl := pl x t.noMem }, SepProp.emp, ?_, ⟨hargs _ _ _ ha, (hpl _ _ _).symm⟩, hacc _ _ _ hc, fun s => ?_, fun _ h => hres _ _ _ _ h, fun _ _ he => hends _ _ _ _ _ he⟩
  · rw [sepConj_emp]; exact Entails.of_eq (hpre _ _ _).symm
  · rw [sepConj_emp]; exact hpost _ _ _ _

end ConLecheX86.F2.Prove.Walk.Lr

namespace ConLecheX86.F2.Prove.Walk.GoN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn (Place)

theorem meets_at [XHost] {V : Tables2} {dd : Nat} {C : Contract (GoMArgs V)} {e : Int64} (pl : GoMArgs V → MachineData → Place) (hpre : ∀ x p t, C.pre { x with pl := p } t = C.pre x t)
    (hargs : ∀ x p t, C.args x t → C.args { x with pl := p } t) (hacc : ∀ x p t, C.acc x t → C.acc { x with pl := p } t)
    (hpost : ∀ x p t s, C.post { x with pl := p } t s = C.post x t s) (hres : ∀ x p t s, C.res { x with pl := p } t s → C.res x t s)
    (hends : ∀ x p t a s, C.ends { x with pl := p } t a s → C.ends x t a s) (hpl : ∀ x p t, pl { x with pl := p } t = pl x t)
    (h : Contract.Meets { C with args := fun x t => C.args x t ∧ x.pl = pl x t } dd e) : C.Meets dd e := by
  refine Contract.Meets.refine h fun x t m R ha hc _ => ?_
  refine ⟨{ x with pl := pl x t.noMem }, SepProp.emp, ?_, ⟨hargs _ _ _ ha, (hpl _ _ _).symm⟩, hacc _ _ _ hc, fun s => ?_, fun _ h => hres _ _ _ _ h, fun _ _ he => hends _ _ _ _ _ he⟩
  · rw [sepConj_emp]; exact Entails.of_eq (hpre _ _ _).symm
  · rw [sepConj_emp]; exact Entails.of_eq (hpost _ _ _ _)

end ConLecheX86.F2.Prove.Walk.GoN
