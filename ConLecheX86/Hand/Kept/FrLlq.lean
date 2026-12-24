import ConLecheX86.Hand.Kept.FlushKeep
import ConLecheX86.M3k.Model
import ConLecheX86.M4a.Env
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.Cap16.ZeroSide.Defs
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Hand.LlqReplay

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.Kept.MemoTable (FlushKeep)
open ConLecheX86.Prove.F0.Layout (zeroAreas at' words64_zero)
open ConLecheX86.Hand.Prove.F0.CellsLayout
open ConLecheX86.Hand.LlqReplay (LlqOK LvInv LvAbove NodesLe nodesLe_restrict)

namespace ConLecheX86.Hand.Kept.FrLlq

/-- The tenant's image: the table's words. -/
structure Img where
  ws : List (BitVec 64)
  deriving Inhabited

/-- The table's cells at the state block `S`. -/
def cells (S : BitVec 64) (f : Img) : SepProp := at' S W_LLQ ↦₆₄* f.ws

theorem cells_noro (S : BitVec 64) (f : Img) : (cells S f).NoRO := NoRO.pointsToWords64 _ _

/-- **What the table holds at `σ`**: every word zero, or the table is true at a state `s` that satisfies the
start condition and that `σ` is above. -/
def Hold (σ : RState) (q : List (BitVec 64)) : Prop :=
  q = List.replicate q.length 0#64 ∨ ∃ s, LvInv s ∧ LvAbove s σ ∧ LlqOK s q

/-- **The table is true at `σ`** when `σ`'s store is well formed. -/
theorem Hold.ok {σ : RState} {q : List (BitVec 64)} (h : Hold σ q) (hwf : σ.store.WF) : LlqOK σ q := by
  rcases h with h | ⟨s, hinv, hab, hs⟩
  · rw [h]; exact ConLecheX86.Hand.LlqReplay.LlqOK.zero σ _
  · exact ConLecheX86.Hand.LlqReplay.LlqOK.up hs hinv hwf hab

/-- A state above keeps it. -/
theorem Hold.up {σ σ' : RState} {q : List (BitVec 64)} (h : Hold σ q) (hab : LvAbove σ σ') : Hold σ' q := by
  rcases h with h | ⟨s, hinv, has, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, hinv, has.trans hab, hs⟩

/-- A table true at a state that satisfies the start condition holds there. -/
theorem Hold.of_ok {σ : RState} {q : List (BitVec 64)} (hinv : LvInv σ) (h : LlqOK σ q) : Hold σ q :=
  Or.inr ⟨σ, hinv, ConLecheX86.Hand.LlqReplay.LvAbove.refl σ, h⟩

/-- Every word zero holds. -/
theorem Hold.zero (σ : RState) (n : Nat) : Hold σ (List.replicate n 0#64) := Or.inl (by simp)

/-- What a knot call keeps: the table's length. -/
def Same (a b : Img) : Prop := a.ws.length = b.ws.length

/-- The clause: the table has its `2^21` words and holds at the state. -/
def OK (_fe : EnvV) (σ : RState) (f : Img) : Prop := f.ws.length = LLQ_WORDS ∧ Hold σ f.ws

/-- The image the flush's zero side leaves: every word zero. -/
def zero (f : Img) : Img := ⟨List.replicate f.ws.length 0#64⟩

/-- The image at the entry: `2^21` zero words. -/
def entry : Img := ⟨List.replicate LLQ_WORDS 0#64⟩

/-- **The entry's zero area of the table is the entry image's cells.** -/
theorem cells_entry (S : BitVec 64) : zeroAreas S [(W_LLQ, C_LLQ_BYTES)] ⊢ cells S FrLlq.entry ∗ anyHeap := by
  rw [zeroAreas, zeroAreas, sepConj_emp, llq_bytes, ← words64_zero]
  show _ ⊢ (at' S W_LLQ ↦₆₄* List.replicate LLQ_WORDS 0#64) ∗ anyHeap
  refine entails_trans (Entails.of_eq (sepConj_emp _).symm) ?_
  exact sepConj_mono_right (entails_anyHeap _)

theorem Same.refl (f : Img) : Same f f := rfl

theorem Same.trans {a b c : Img} (h1 : Same a b) (h2 : Same b c) : Same a c := Eq.trans h1 h2

theorem Same.zero (f : Img) : Same f (FrLlq.zero f) := by simp [Same, FrLlq.zero]

/-- A store step of the knot keeps the clause: the new state is above. -/
theorem OK.ext {fe : EnvV} {σ : RState} {st' : Store} {f : Img} (h : OK fe σ f) (_hwf : σ.store.WF)
    (hx : Ext σ.store st') (_hd : st'.decl = σ.store.decl) : OK fe { σ with store := st' } f :=
  ⟨h.1, h.2.up ⟨fun g e he => hx.nodes g e he, fun _ _ hu => hu⟩⟩

/-- An install of one constant keeps the clause: the name word's write extends the store. -/
theorem OK.install {fe : EnvV} {σ : RState} {f : Img} {c : CInfoH} (h : OK fe σ f)
    (_hn : σ.store.declOf c.cv.name = 0) :
    OK { fe with base := (EnvT.pushConst σ.store fe.base c).2 }
      { σ with store := (EnvT.pushConst σ.store fe.base c).1 } f :=
  ⟨h.1, h.2.up ⟨fun g e he => (ConLecheX86.Link.setDecl_ext σ.store c.cv.name _).1.nodes g e he, fun _ _ hu => hu⟩⟩

/-- A change of the overlay keeps the clause: the clause reads no env view. -/
theorem OK.view {fe fe' : EnvV} {σ : RState} {f : Img} (_hb : fe'.base = fe.base) (h : OK fe σ f) :
    OK fe' σ f := h

/-- An append of projection tables to the base keeps the clause. -/
theorem OK.tables {fe : EnvV} {σ : RState} {f : Img} (_Q : List ProjTableH) (h : OK fe σ f) :
    OK { fe with base := { fe.base with tables := fe.base.tables ++ _Q.toArray } } σ f := h

/-- A bump of the local generation keeps the clause. -/
theorem OK.bumpLgen {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) :
    OK fe { σ with lgen := σ.lgen + 1 } f :=
  ⟨h.1, h.2.up ⟨NodesLe.refl _, fun _ _ hu => hu⟩⟩

/-- A state above the state of a store step keeps the clause: the store is the same and `lsimp` only grows. -/
theorem OK.lsUp {fe : EnvV} {σ σ' : RState} {f : Img} (h : OK fe { σ with store := σ'.store } f)
    (hls : ∀ u v, σ.lsimp.get? u = some v → σ'.lsimp.get? u = some v) : OK fe σ' f :=
  ⟨h.1, h.2.up ⟨NodesLe.refl _, hls⟩⟩

/-- A retop keeps the clause: every node lies below the top, so the restricted store keeps it. -/
theorem OK.retop {fe : EnvV} {σ : RState} {f : Img} (t c : Nat) (hwf : σ.store.WF) (h : OK fe σ f) :
    OK fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c } f := by
  refine ⟨h.1, h.2.up ⟨nodesLe_restrict (fun g ent he => ?_) t c, fun _ _ hu => hu⟩⟩
  simp only [decide_eq_true_eq]
  exact hwf.lt_top he

/-- The clause says nothing of what is open now. -/
theorem OK.withCtx {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) (G : List Handle) :
    OK fe { σ with store := σ.store.withCtx G } f :=
  ⟨h.1, h.2.up ⟨fun _ _ he => he, fun _ _ hu => hu⟩⟩

/-- The flush: the zero image holds the clause at the new state. -/
theorem OK.flush {fe fe' : EnvV} {σ σ' : RState} {f : Img} {P Z : Nat} (h : OK fe σ f)
    (_hk : FlushKeep σ.store σ'.store P Z) : OK fe' σ' (FrLlq.zero f) :=
  ⟨by simp [FrLlq.zero, h.1], Hold.zero _ _⟩

/-- The entry's image holds the clause. -/
theorem OK.entry (fe : EnvV) (σ : RState) : OK fe σ FrLlq.entry :=
  ⟨by simp [FrLlq.entry], Hold.zero _ _⟩

open ConLecheX86.Prove.Cap16.ZeroSide (Area) in
def tblArea (S : BitVec 64) (f : Img) : Area := ⟨at' S W_LLQ, f.ws⟩

theorem tblArea_n (S : BitVec 64) {f : Img} (hw : f.ws.length = LLQ_WORDS) : (tblArea S f).n = 16777216 := by
  simp [tblArea, ConLecheX86.Prove.Cap16.ZeroSide.Area.n, hw, LLQ_WORDS]

/-- What `cap_zero_words` needs of the table (`Area.OK`), from an 8-aligned state block whose table does not
wrap. -/
theorem tblArea_OK {S : BitVec 64} {f : Img} (hw : f.ws.length = LLQ_WORDS) (hS : S.toNat % 8 = 0)
    (hb : S.toNat + W_LLQ + 8 * LLQ_WORDS ≤ 2 ^ 64) : (tblArea S f).OK := by
  have hp : (tblArea S f).p.toNat = S.toNat + W_LLQ := by
    show (S + BitVec.ofNat 64 W_LLQ).toNat = S.toNat + W_LLQ
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold W_LLQ LLQ_WORDS at hb
    unfold W_LLQ
    omega
  have hn : (tblArea S f).n = 8 * LLQ_WORDS := by
    show 8 * f.ws.length = 8 * LLQ_WORDS
    rw [hw]
  refine ⟨?_, ⟨262144, by decide, ?_⟩, ?_⟩
  · rw [hp]; unfold W_LLQ; omega
  · show f.ws.length = 8 * 262144
    rw [hw]; rfl
  · rw [hp, hn]; exact hb

/-! ## Access facts -/

variable [XHost]

/-- The tenant's access facts at `S`: the table is writable, does not wrap past `2 ^ 64`, and `S` is 8-aligned. -/
def Acc (S : BitVec 64) (f : Img) : Prop :=
  WrOK (at' S W_LLQ) (8 * f.ws.length) ∧ S.toNat + W_LLQ + 8 * LLQ_WORDS ≤ 2 ^ 64 ∧ S.toNat % 8 = 0

theorem Acc.tbl {S : BitVec 64} {f : Img} (h : Acc S f) : WrOK (tblArea S f).p (tblArea S f).n := h.1

theorem Acc.tblOK {fe : EnvV} {σ : RState} {S : BitVec 64} {f : Img} (h : Acc S f) (hok : OK fe σ f) :
    (tblArea S f).OK :=
  tblArea_OK hok.1 h.2.2 h.2.1

theorem Acc.same {S : BitVec 64} {a b : Img} (hs : Same a b) (h : Acc S a) : Acc S b :=
  ⟨by rw [← hs]; exact h.1, h.2.1, h.2.2⟩

/-- The entry's access facts, from the work region's: the table lies in `[S, S + W_LLQ + C_LLQ_BYTES)`, which
does not wrap, and `S` is 8-aligned. -/
theorem Acc.entry {S : BitVec 64} (hw : WrOK S (W_LLQ + C_LLQ_BYTES))
    (hb : S.toNat + (W_LLQ + C_LLQ_BYTES) ≤ 2 ^ 64) (hal : S.toNat % 8 = 0) : Acc S FrLlq.entry := by
  refine ⟨?_, ?_, hal⟩
  · have := WrOK.sub hw W_LLQ C_LLQ_BYTES (by omega)
    simpa [FrLlq.entry, at', llq_bytes] using this
  · rw [← llq_bytes]; omega

end ConLecheX86.Hand.Kept.FrLlq
