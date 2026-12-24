import ConLecheX86.F2.Prove.Walk.WnShare
import ConLecheX86.Hand.Kept.WkTab

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

def MFresh (C : Nat → BitVec 64 → Prop) (N : Nat) (l : List (BitVec 64)) : Prop := ∀ p, IsSlot l p → C p (aW l p) → KeyLe N (kW l p)

section
variable {C : Nat → BitVec 64 → Prop} {q : Rest} {As : Array Expr} {args : Array Handle} {n B : Nat} {st st' : Store} {N : Nat} {l : List (BitVec 64)}

theorem Says.ext (hn : n ≤ args.size) {e d : Nat} {r : BitVec 32} (h : Says q args n B st e d r) (hwf : st.WF2) (ha : ArgsDec st args As) (hwf' : st'.WF2)
    (hx : Ext st st') : Says q args n B st' e d r := by
  obtain ⟨E, hE, hs⟩ := h
  refine ⟨E, decodeE_ext hx hE, ?_⟩
  by_cases hq : q.other E = true
  · rw [ite_eq_left hq] at hs ⊢
    exact q.ext hs ⟨E, hE⟩ hwf hwf' hx
  · rw [ite_eq_right hq] at hs ⊢
    exact ⟨hs.1, hs.2.1, by rw [lbrCut_ext hx hE]; exact hs.2.2.1,
      ConLecheX86.F2.Prove.Walk.StableAt.ext hn (Nat.le_refl _) hwf.toWF ha hE hs.2.2.2 hwf'.toWF hx⟩

theorem Says.stable {e d : Nat} {r : BitVec 32} (h : Says q args n B st e d r) {E : Expr} (hE : st.decodeE e = some E) (hq : q.other E = false) :
    StableAt args n n e d st r.toNat := by
  obtain ⟨E', hE', hs⟩ := h
  obtain rfl := Option.some.inj (hE.symm.trans hE')
  rw [hq, ite_eq_right (by decide)] at hs
  exact hs.2.2.2

theorem Says.slot {e d : Nat} {r : BitVec 32} (h : Says q args n B st e d r) {E : Expr} (hE : st.decodeE e = some E) (hq : q.other E = true) : q.slot st e d n r := by
  obtain ⟨E', hE', hs⟩ := h
  obtain rfl := Option.some.inj (hE.symm.trans hE')
  rw [ite_eq_left hq] at hs
  exact hs

theorem Says.of_run {st0 : Store} (hn : n ≤ args.size) {e d : Nat} (hdl : d ≤ satLbr) (hcut : lbrCut st0 e d = false) (hwf0 : st0.WF) (ha0 : ArgsDec st0 args As) {E : Expr}
    (hdE : st0.decodeE e = some E) (hb : Bnd q (d + B) E) {r : Nat} {res : BitVec 32} (hres : res.toNat = r)
    (hrun : instRevGoF2 memoNever args n n e d { st := st0 } = some (r, { st := st' })) (hwf' : st'.WF) (hx : Ext st0 st') : Says q args n B st' e d res := by
  refine ⟨E, decodeE_ext hx hdE, ?_⟩
  rw [hb.mine, ite_eq_right (by decide), hres]
  exact ⟨hdl, hb, by rw [lbrCut_ext hx hdE]; exact hcut, ConLecheX86.F2.Prove.Walk.StableAt.of_run hn (Nat.le_refl _) hwf0 ha0 hdE hrun hwf'⟩

theorem Says.other {e d : Nat} {E : Expr} (hdE : st.decodeE e = some E) (hq : q.other E = true) {res : BitVec 32} (hs : q.slot st e d n res) :
    Says q args n B st e d res := ⟨E, hdE, by rw [ite_eq_left hq]; exact hs⟩

/-- **The memo at a larger store.** -/
theorem MInv.ext (hn : n ≤ args.size) (h : MInv C q args n B st N l) (hwf : st.WF2) (ha : ArgsDec st args As) (hwf' : st'.WF2) (hx : Ext st st') :
    MInv C q args n B st' N l := fun p hp e d hk he hd hc => (h p hp e d hk he hd hc).ext hn hwf ha hwf' hx

theorem MInv.put (h : MInv C q args n B st N l) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) {p : Nat} (hp : IsSlot l p) {e d : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) {a : BitVec 64}
    (hs : C p a → Says q args n B st e d (aRes a)) : MInv C q args n B st N (putKA l p (keyN e d N) a) := by
  intro i hi e' d' hk he' hd' hc
  rw [isSlot_putKA] at hi
  by_cases h1 : i = p
  · subst h1
    rw [kW_put_self hp] at hk
    rw [aW_put_self hp] at hc ⊢
    obtain ⟨rfl, rfl, -⟩ := keyN_inj he hd hN1 hN he' hd' hN1 hN hk
    exact hs hc
  · rw [kW_put_ne h1] at hk
    rw [aW_put_ne h1] at hc ⊢
    exact h i hi e' d' hk he' hd' hc

theorem MFresh.put (h : MFresh C N l) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) {p : Nat} (hp : IsSlot l p) {e d : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) (a : BitVec 64) :
    MFresh C N (putKA l p (keyN e d N) a) := by
  intro i hi hc
  rw [isSlot_putKA] at hi
  by_cases h1 : i = p
  · subst h1
    rw [kW_put_self hp]; exact keyLe_keyN he hd hN1 hN
  · rw [kW_put_ne h1]
    rw [aW_put_ne h1] at hc
    exact h i hi hc

end

section
variable {q : Rest} {As : Array Expr} {args : Array Handle} {n B : Nat} {st st' : Store} {N : Nat} {w : WkSt}

theorem WkInv.hint (h : WkInv q args n B st N w) (a b c : BitVec 32) (ns : List (BitVec 64)) (mk ac tk : BitVec 64) (kp : BitVec 32) :
    WkInv q args n B st N ⟨a, w.turn, b, c, w.tab, ns, mk, ac, tk, kp⟩ := h

theorem WkInv.ext (hn : n ≤ args.size) (h : WkInv q args n B st N w) (hwf : st.WF2) (ha : ArgsDec st args As) (hwf' : st'.WF2) (hx : Ext st st') :
    WkInv q args n B st' N w := MInv.ext hn h hwf ha hwf' hx

theorem WkInv.ext_none (hn : n ≤ args.size) (h : WkInv Rest.none args n B st N w) (hwf : st.WF) (ha : ArgsDec st args As) (hwf' : st'.WF) (hx : Ext st st') :
    WkInv Rest.none args n B st' N w := by
  intro p hp e d hk he hd hc
  obtain ⟨E, hE, hs⟩ := h p hp e d hk he hd hc
  have hq : Rest.none.other E = false := rfl
  refine ⟨E, decodeE_ext hx hE, ?_⟩
  rw [hq, ite_eq_right (by decide)] at hs ⊢
  exact ⟨hs.1, hs.2.1, by rw [lbrCut_ext hx hE]; exact hs.2.2.1, ConLecheX86.F2.Prove.Walk.StableAt.ext hn (Nat.le_refl _) hwf ha hE hs.2.2.2 hwf' hx⟩

theorem aMark_ansW (a : BitVec 64) (res : BitVec 32) : aMark (ansW a res) = aMark a := by
  unfold aMark ansW
  have h := ConLecheX86.Prove.Walk.hi_putW0 a res
  exact h

def takenW (turn : BitVec 32) : BitVec 64 := turn.setWidth 64 <<< 32

theorem aMark_takenW (turn : BitVec 32) : aMark (takenW turn) = turn := by unfold aMark takenW; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem aRes_takenW (turn : BitVec 32) : aRes (takenW turn) = 0#32 := by unfold aRes takenW; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem WkInv.put (h : WkInv q args n B st N w) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) {p : Nat} (hp : IsSlot w.tab p) {e d : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) {res : BitVec 32}
    (hs : Says q args n B st e d res) : WkInv q args n B st N { w with tab := putKA w.tab p (keyN e d N) (ansW (aW w.tab p) res) } :=
  MInv.put (C := fun _ => w.cnt) h hN1 hN hp he hd (fun _ => by rw [aRes_ansW]; exact hs)

theorem WkOK.put (h : WkOK N w) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) {p : Nat} (hp : IsSlot w.tab p) {e d : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) (res : BitVec 32) :
    WkOK N { w with tab := putKA w.tab p (keyN e d N) (ansW (aW w.tab p) res) } := by
  refine ⟨(length_putKA _ _ _ _).trans h.len, h.nlen, fun i hi => ?_, MFresh.put (C := fun _ => w.cnt) h.fresh hN1 hN hp he hd _⟩
  have hi' : IsSlot w.tab i := isSlot_putKA.mp hi
  show (aMark (aW (putKA w.tab p _ _) i)).toNat ≤ w.turn.toNat
  by_cases h1 : i = p
  · subst h1; rw [aW_put_self hp, aMark_ansW]; exact h.turns _ hp
  · rw [aW_put_ne h1]; exact h.turns i hi'

end

end ConLecheX86.F2.Prove.Walk.Wn
