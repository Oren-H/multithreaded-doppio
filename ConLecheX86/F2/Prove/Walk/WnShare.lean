import ConLecheX86.F2.Prove.Walk.WnMemo
import ConLecheX86.F2.Prove.Walk.WnCount
import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.GoM (Kid kid_noLP)
open ConLecheX86.F2.Prove.Walk.GoN (KidS kid_bound kid_boundS)

/-- Without another walk it is the bound alone. -/
theorem Bnd.none {m : Nat} {E : Expr} : Bnd Rest.none m E ↔ E.looseBVarsBounded m = true := ⟨And.left, fun h => ⟨h, fun h => absurd h (by decide)⟩⟩

theorem Bnd.mono {q : Rest} {m m' : Nat} {E : Expr} (hm : m ≤ m') (h : Bnd q m E) : Bnd q m' E := ⟨Expr.looseBVarsBounded_mono hm h.1, h.2⟩

/-- The node's slots are this walk's. -/
theorem Bnd.mine {q : Rest} {m : Nat} {E : Expr} (h : Bnd q m E) : q.other E = false :=
  Rest.other_of h.2

theorem Bnd.kid {q : Rest} {st : Store} {h c : Nat} {v : NodeE} {E Ec : Expr} (hd : st.decodeE h = some E) (hv : st.viewE? h = some v) (hk : Kid v c)
    (hc : st.decodeE c = some Ec) {m : Nat} (hE : Bnd q m E) : Bnd q (m + 1) Ec :=
  ⟨kid_bound hd hv hk hc hE.1, fun hq => kid_noLP hd hv hk hc (hE.2 hq)⟩

theorem KidS.kid {v : NodeE} {c : Nat} (h : KidS v c) : Kid v c := by
  cases v with
  | app f a => exact h
  | lam ty b => exact h.elim .inl False.elim
  | forallE ty b => exact h.elim .inl False.elim
  | letE ty x b => exact h.elim .inl fun h => h.elim (fun h => .inr (.inl h)) False.elim
  | proj sn i e => exact h
  | _ => exact h.elim

/-- A child at its parent's own depth. -/
theorem Bnd.kidS {q : Rest} {st : Store} {h c : Nat} {v : NodeE} {E Ec : Expr} (hd : st.decodeE h = some E) (hv : st.viewE? h = some v) (hk : KidS v c)
    (hc : st.decodeE c = some Ec) {m : Nat} (hE : Bnd q m E) : Bnd q m Ec :=
  ⟨kid_boundS hd hv hk hc hE.1, fun hq => kid_noLP hd hv (KidS.kid hk) hc (hE.2 hq)⟩

/-- **A visit that fits is the visit over every value in sight.** -/
theorem FitsQ.whole {q : Rest} {As : Array Expr} {args : Array Handle} {n k b B e d : Nat} (hn : n ≤ args.size) (hk : k ≤ n) {st : Store} (hwf : st.WF)
    (ha : ArgsDec st args As) {E : Expr} (hd : st.decodeE e = some E) (hf : FitsQ q n k b B d E) :
    instRevGoF2 memoNever args n k e d { st := st } = instRevGoF2 memoNever args n n e d { st := st } := by
  exact ConLecheX86.F2.Prove.Walk.revGo_count_eq hn hk (Nat.le_refl _) hwf ha hd (Expr.looseBVarsBounded_mono (Nat.add_le_add_left hf.2.2 _) hf.1.1)

/-! ## The memo -/

/-- Without another walk it is `NInv`. -/
theorem NInvQ_none {args : Array Handle} {n B : Nat} {st : Store} {N : Nat} {wn : List (BitVec 64)} : NInvQ Rest.none args n B st N wn ↔ NInv args n B st N wn := by
  constructor
  · intro h j hj e d hk he hd
    obtain ⟨E, hE, hs⟩ := h j hj e d hk he hd
    rw [Rest.other_none, ite_eq_right (by decide)] at hs
    exact ⟨hs.1, ⟨E, hE, Bnd.none.mp hs.2.1⟩, hs.2.2⟩
  · intro h j hj e d hk he hd
    obtain ⟨h1, ⟨E, hE, h2⟩, h3⟩ := h j hj e d hk he hd
    refine ⟨E, hE, ?_⟩
    rw [Rest.other_none, ite_eq_right (by decide)]
    exact ⟨h1, Bnd.none.mpr h2, h3⟩

/-- **A walk begins**: nothing in the table carries a new number. -/
theorem NFresh.startQ {q : Rest} {args : Array Handle} {n B : Nat} {st : Store} {N : Nat} {wn : List (BitVec 64)} (h : NFresh N wn) (hN : N + 1 < 2 ^ 16) :
    NInvQ q args n B st (N + 1) wn := by
  intro j hj e d hk he hd
  have := h j hj
  rw [hk, keyN, BitVec.toNat_ofNat] at this
  omega

section Memo

variable {q : Rest} {As : Array Expr} {args : Array Handle} {n B : Nat} {st st0 st' : Store} {N : Nat} {wn : List (BitVec 64)}

/-- **A hit is the visit's answer**, which stands. -/
theorem NInvQ.hit (h : NInvQ q args n B st N wn) {e d : Nat} (he : e < 2 ^ 32) (hd : d < 2 ^ 16) (hk : nKey wn (slotN (keyN e d N)) = keyN e d N) {E : Expr}
    (hE : st.decodeE e = some E) (hq : q.other E = false) : StableAt args n n e d st (nRes wn (slotN (keyN e d N))).toNat := by
  obtain ⟨E', hE', hs⟩ := h _ (slotN_lt _) e d hk he hd
  obtain rfl := Option.some.inj (hE.symm.trans hE')
  rw [hq, ite_eq_right (by decide)] at hs
  exact hs.2.2.2

/-- A hit at a node of the other walk: what that one says. -/
theorem NInvQ.hitO (h : NInvQ q args n B st N wn) {e d : Nat} (he : e < 2 ^ 32) (hd : d < 2 ^ 16) (hk : nKey wn (slotN (keyN e d N)) = keyN e d N) {E : Expr}
    (hE : st.decodeE e = some E) (hq : q.other E = true) : q.slot st e d n (nRes wn (slotN (keyN e d N))) := by
  obtain ⟨E', hE', hs⟩ := h _ (slotN_lt _) e d hk he hd
  obtain rfl := Option.some.inj (hE.symm.trans hE')
  rw [hq, ite_eq_left rfl] at hs
  exact hs

/-- **The memo at a larger store.** -/
theorem NInvQ.ext (hn : n ≤ args.size) (h : NInvQ q args n B st N wn) (hwf : st.WF2) (ha : ArgsDec st args As) (hwf' : st'.WF2) (hx : Ext st st') :
    NInvQ q args n B st' N wn := by
  intro j hj e d hk he hd
  obtain ⟨E, hE, hs⟩ := h j hj e d hk he hd
  refine ⟨E, decodeE_ext hx hE, ?_⟩
  by_cases hq : q.other E = true
  · rw [ite_eq_left hq] at hs ⊢
    exact q.ext hs ⟨E, hE⟩ hwf hwf' hx
  · rw [ite_eq_right hq] at hs ⊢
    exact ⟨hs.1, hs.2.1, by rw [lbrCut_ext hx hE]; exact hs.2.2.1,
      ConLecheX86.F2.Prove.Walk.StableAt.ext hn (Nat.le_refl _) hwf.toWF ha hE hs.2.2.2 hwf'.toWF hx⟩

/-- **A put**: the place of the visit `(e, d)` holds an answer of which the memo's clause is true. -/
theorem NInvQ.putAt (h : NInvQ q args n B st' N wn) (hl : wn.length = wnWords) (hN : N < 2 ^ 16) {e d : Nat} (he : e < 2 ^ 32) (hd16 : d < 2 ^ 16) {res : BitVec 32}
    (hs : ∃ E, st'.decodeE e = some E ∧ if q.other E = true then q.slot st' e d n res
      else d ≤ satLbr ∧ Bnd q (d + B) E ∧ lbrCut st' e d = false ∧ StableAt args n n e d st' res.toNat) :
    NInvQ q args n B st' N (nPut wn (slotN (keyN e d N)) (keyN e d N) res) := by
  intro j hj e' d' hk' he' hd'
  rw [nKey_put hl (slotN_lt _)] at hk'
  by_cases hjs : j = slotN (keyN e d N)
  · subst hjs
    rw [ite_eq_left rfl] at hk'
    obtain ⟨rfl, rfl, -⟩ := keyN_inj he hd16 hN he' hd' hN hk'
    rw [nRes_put_self hl hj]
    exact hs
  · rw [ite_eq_right hjs] at hk'
    rw [nRes_put_ne hjs]
    exact h j hj e' d' hk' he' hd'

/-- **The put of a finished visit** of `inst_rev_go_n`: the visit `(e, d)` ran from `st0` to `st'` with the answer `r`. -/
theorem NInvQ.put (hn : n ≤ args.size) (h : NInvQ q args n B st' N wn) (hl : wn.length = wnWords) (hN : N < 2 ^ 16) {e d : Nat} (he : e < 2 ^ 32) (hdl : d ≤ satLbr)
    (hcut : lbrCut st0 e d = false) (hwf0 : st0.WF) (ha0 : ArgsDec st0 args As) {E : Expr} (hdE : st0.decodeE e = some E) (hb : Bnd q (d + B) E) {r : Nat} {res : BitVec 32}
    (hres : res.toNat = r) (hrun : instRevGoF2 memoNever args n n e d { st := st0 } = some (r, { st := st' })) (hwf' : st'.WF) (hx : Ext st0 st') :
    NInvQ q args n B st' N (nPut wn (slotN (keyN e d N)) (keyN e d N) res) := by
  have hd16 : d < 2 ^ 16 := by have : satLbr = 65535 := rfl; omega
  refine h.putAt hl hN he hd16 ⟨E, decodeE_ext hx hdE, ?_⟩
  rw [hb.mine, ite_eq_right (by decide), hres]
  exact ⟨hdl, hb, by rw [lbrCut_ext hx hdE]; exact hcut, ConLecheX86.F2.Prove.Walk.StableAt.of_run hn (Nat.le_refl _) hwf0 ha0 hdE hrun hwf'⟩

/-- The put of a finished visit of the other walk. -/
theorem NInvQ.putO (h : NInvQ q args n B st' N wn) (hl : wn.length = wnWords) (hN : N < 2 ^ 16) {e d : Nat} (he : e < 2 ^ 32) (hd16 : d < 2 ^ 16) {E : Expr}
    (hdE : st'.decodeE e = some E) (hq : q.other E = true) {res : BitVec 32} (hs : q.slot st' e d n res) :
    NInvQ q args n B st' N (nPut wn (slotN (keyN e d N)) (keyN e d N) res) :=
  h.putAt hl hN he hd16 ⟨E, hdE, by rw [ite_eq_left hq]; exact hs⟩

end Memo

end ConLecheX86.F2.Prove.Walk.Wn
