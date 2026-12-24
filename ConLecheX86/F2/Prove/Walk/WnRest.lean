import ConLecheX86.F2.Prove.Walk.WnGDefs
import ConLecheX86.F2.Prove.Walk.LrModel

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

/-! ## The walk that puts in levels and values -/

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn (NInvQ nPut nKey nRes slotN keyN wnWords)

/-- What a live slot holds for a node with level names: an answer of the walk that stands, and the answer decodes. -/
def lrRest (ks us : List Handle) (args : Array Handle) (n : Nat) : Rest where
  on := true
  slot := fun st e d k r => Fix (go ks us args n k e d) st r.toNat ∧ (st.decodeE r.toNat).isSome
  ext := fun h _ hwf hwf' hx => ⟨h.1.grow ⟨hwf, hwf', hx⟩, isSome_decodeE_ext hx h.2⟩

variable {ks us : List Handle} {args : Array Handle} {n B : Nat} {st : Store} {N : Nat} {wn : List (BitVec 64)}

theorem other_lp {ks us : List Handle} {args : Array Handle} {n : Nat} {E : Expr} (h : E.hasLevelParam = true) : (lrRest ks us args n).other E = true := by
  show (true && E.hasLevelParam) = true
  rw [h]; rfl

/-- **A hit of `inst_lr_go`** is the walk's answer, which stands and decodes. -/
theorem num_hit (h : NInvQ (lrRest ks us args n) args n B st N wn) {e d : Nat} (he : e < 2 ^ 32) (hd : d < 2 ^ 16) (hk : nKey wn (slotN (keyN e d N)) = keyN e d N)
    {E : Expr} (hE : st.decodeE e = some E) (hlp : E.hasLevelParam = true) :
    Fix (go ks us args n n e d) st (nRes wn (slotN (keyN e d N))).toNat ∧ (st.decodeE (nRes wn (slotN (keyN e d N))).toNat).isSome :=
  h.hitO he hd hk hE (other_lp hlp)

/-- **A put of `inst_lr_go`**: an answer of the walk that stands. -/
theorem num_put (h : NInvQ (lrRest ks us args n) args n B st N wn) (hl : wn.length = wnWords) (hN : N < 2 ^ 16) {e d : Nat} (he : e < 2 ^ 32) (hd : d < 2 ^ 16) {E : Expr}
    (hE : st.decodeE e = some E) (hlp : E.hasLevelParam = true) {res : BitVec 32} (hf : Fix (go ks us args n n e d) st res.toNat) (hr : (st.decodeE res.toNat).isSome) :
    NInvQ (lrRest ks us args n) args n B st N (nPut wn (slotN (keyN e d N)) (keyN e d N) res) :=
  h.putO hl hN he hd hE (other_lp hlp) ⟨hf, hr⟩

end ConLecheX86.F2.Prove.Walk.Lr
