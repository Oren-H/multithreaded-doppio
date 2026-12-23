import ConLecheX86.Hand.Kept.FlushKeep
import ConLecheX86.M3k.Model
import ConLecheX86.M4a.Env
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.Cap16.ZeroSide.Defs
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.F2.Model.Layout
import ConLecheX86.Hand.WscTab

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.Kept.MemoTable (FlushKeep)
open ConLecheX86.Prove.F0.Layout (zeroAreas at' words64_zero)
open ConLecheX86.Hand.Prove.F0.CellsLayout
open ConLecheX86.Hand.WscTab (WscOK)

namespace ConLecheX86.Hand.Kept.FrWsc

/-- The tenant's image: the table's words. -/
structure Img where
  ws : List (BitVec 64)
  deriving Inhabited

/-- The table's cells at the state block `S`. -/
def cells (S : BitVec 64) (f : Img) : SepProp := at' S W_WSC ↦₆₄* f.ws

theorem cells_noro (S : BitVec 64) (f : Img) : (cells S f).NoRO := NoRO.pointsToWords64 _ _

/-- What a knot call keeps: the table's length. -/
def Same (a b : Img) : Prop := a.ws.length = b.ws.length

/-- The clause: the table has its `2^21` words and every word is true at the state's store. -/
def OK (_fe : EnvV) (σ : RState) (f : Img) : Prop := f.ws.length = WSC_WORDS ∧ WscOK σ.store f.ws

/-- The image the flush's zero side leaves: every word zero. -/
def zero (f : Img) : Img := ⟨List.replicate f.ws.length 0#64⟩

/-- The image at the entry: `2^21` zero words. -/
def entry : Img := ⟨List.replicate WSC_WORDS 0#64⟩

/-- **The entry's zero area of the table is the entry image's cells.** -/
theorem cells_entry (S : BitVec 64) : zeroAreas S [(W_WSC, C_WSC_BYTES)] ⊢ cells S FrWsc.entry ∗ anyHeap := by
  rw [zeroAreas, zeroAreas, sepConj_emp, wsc_bytes, ← words64_zero]
  show _ ⊢ (at' S W_WSC ↦₆₄* List.replicate WSC_WORDS 0#64) ∗ anyHeap
  refine entails_trans (Entails.of_eq (sepConj_emp _).symm) ?_
  exact sepConj_mono_right (entails_anyHeap _)

theorem Same.refl (f : Img) : Same f f := rfl

theorem Same.trans {a b c : Img} (h1 : Same a b) (h2 : Same b c) : Same a c := Eq.trans h1 h2

theorem Same.zero (f : Img) : Same f (FrWsc.zero f) := by simp [Same, FrWsc.zero]

/-- A store step of the knot keeps the clause: every word's decode extends. -/
theorem OK.ext {fe : EnvV} {σ : RState} {st' : Store} {f : Img} (h : OK fe σ f) (_hwf : σ.store.WF)
    (hx : Ext σ.store st') (_hd : st'.decl = σ.store.decl) : OK fe { σ with store := st' } f :=
  ⟨h.1, ConLecheX86.Hand.WscTab.WscOK.ext hx h.2⟩

/-- An install of one constant keeps the clause: the name word's write extends the store. -/
theorem OK.install {fe : EnvV} {σ : RState} {f : Img} {c : CInfoH} (h : OK fe σ f)
    (_hn : σ.store.declOf c.cv.name = 0) :
    OK { fe with base := (EnvT.pushConst σ.store fe.base c).2 }
      { σ with store := (EnvT.pushConst σ.store fe.base c).1 } f :=
  ⟨h.1, ConLecheX86.Hand.WscTab.WscOK.ext (ConLecheX86.Link.setDecl_ext σ.store c.cv.name _).1 h.2⟩

/-- A change of the overlay keeps the clause: the clause reads the store only. -/
theorem OK.view {fe fe' : EnvV} {σ : RState} {f : Img} (_hb : fe'.base = fe.base) (h : OK fe σ f) :
    OK fe' σ f := h

/-- An append of projection tables to the base keeps the clause. -/
theorem OK.tables {fe : EnvV} {σ : RState} {f : Img} (_Q : List ProjTableH) (h : OK fe σ f) :
    OK { fe with base := { fe.base with tables := fe.base.tables ++ _Q.toArray } } σ f := h

/-- A bump of the local generation keeps the clause. -/
theorem OK.bumpLgen {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) :
    OK fe { σ with lgen := σ.lgen + 1 } f := h

/-- A retop keeps the clause: a handle that decodes lies below the top, where the restricted store decodes as the
old one. -/
theorem OK.retop {fe : EnvV} {σ : RState} {f : Img} (t c : Nat) (hwf : σ.store.WF) (h : OK fe σ f) :
    OK fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c } f := by
  refine ⟨h.1, fun w hw h0 => ?_⟩
  obtain ⟨E, hd, hb⟩ := h.2 w hw h0
  refine ⟨E, ?_, hb⟩
  have hK : decide (ConLecheX86.Prove.Lvl.LvlC.lo32 w < σ.store.top) = true := by
    have hs : (σ.store.nodes[ConLecheX86.Prove.Lvl.LvlC.lo32 w]?).isSome = true :=
      ConLecheX86.Link.isSome_nodes_of_decodeE (by rw [hd]; rfl)
    obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hs
    simp only [decide_eq_true_eq]
    exact hwf.lt_top he
  show (σ.store.restrict (fun g => decide (g < σ.store.top)) t c).decodeE _ = some E
  rw [ConLecheX86.Link.restrict_decodeE hwf (ConLecheX86.Link.childClosed_lt hwf _) hK]
  exact hd

/-- The zero side at the old state: the clause for `zero f`. -/
theorem OK.zero {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : OK fe σ (FrWsc.zero f) :=
  ⟨by simp [FrWsc.zero, h.1], WscOK.zero _ _⟩

/-- The flush: the zero image holds the clause at the new state. -/
theorem OK.flush {fe fe' : EnvV} {σ σ' : RState} {f : Img} {P Z : Nat} (h : OK fe σ f)
    (_hk : FlushKeep σ.store σ'.store P Z) : OK fe' σ' (FrWsc.zero f) :=
  ⟨by simp [FrWsc.zero, h.1], WscOK.zero _ _⟩

/-- The entry's image holds the clause. -/
theorem OK.entry (fe : EnvV) (σ : RState) : OK fe σ FrWsc.entry :=
  ⟨by simp [FrWsc.entry], WscOK.zero _ _⟩

open ConLecheX86.Prove.Cap16.ZeroSide (Area) in
def tblArea (S : BitVec 64) (f : Img) : Area := ⟨at' S W_WSC, f.ws⟩

theorem tblArea_n (S : BitVec 64) {f : Img} (hw : f.ws.length = WSC_WORDS) : (tblArea S f).n = 16777216 := by
  simp [tblArea, ConLecheX86.Prove.Cap16.ZeroSide.Area.n, hw, WSC_WORDS]

/-- What `cap_zero_words` needs of the table (`Area.OK`), from an 8-aligned state block whose table does not
wrap. -/
theorem tblArea_OK {S : BitVec 64} {f : Img} (hw : f.ws.length = WSC_WORDS) (hS : S.toNat % 8 = 0)
    (hb : S.toNat + W_WSC + 8 * WSC_WORDS ≤ 2 ^ 64) : (tblArea S f).OK := by
  have hp : (tblArea S f).p.toNat = S.toNat + W_WSC := by
    show (S + BitVec.ofNat 64 W_WSC).toNat = S.toNat + W_WSC
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold W_WSC WSC_WORDS at hb
    unfold W_WSC
    omega
  have hn : (tblArea S f).n = 8 * WSC_WORDS := by
    show 8 * f.ws.length = 8 * WSC_WORDS
    rw [hw]
  refine ⟨?_, ⟨262144, by decide, ?_⟩, ?_⟩
  · rw [hp]; unfold W_WSC; omega
  · show f.ws.length = 8 * 262144
    rw [hw]; rfl
  · rw [hp, hn]; exact hb

/-! ## Access facts -/

variable [XHost]

/-- The tenant's access facts at `S`: the table is writable, does not wrap past `2 ^ 64`, and `S` is 8-aligned. -/
def Acc (S : BitVec 64) (f : Img) : Prop :=
  WrOK (at' S W_WSC) (8 * f.ws.length) ∧ S.toNat + W_WSC + 8 * WSC_WORDS ≤ 2 ^ 64 ∧ S.toNat % 8 = 0

theorem Acc.tbl {S : BitVec 64} {f : Img} (h : Acc S f) : WrOK (tblArea S f).p (tblArea S f).n := h.1

theorem Acc.tblOK {fe : EnvV} {σ : RState} {S : BitVec 64} {f : Img} (h : Acc S f) (hok : OK fe σ f) :
    (tblArea S f).OK :=
  tblArea_OK hok.1 h.2.2 h.2.1

theorem Acc.same {S : BitVec 64} {a b : Img} (hs : Same a b) (h : Acc S a) : Acc S b :=
  ⟨by rw [← hs]; exact h.1, h.2.1, h.2.2⟩

/-- The entry's access facts, from the work region's: the table lies in `[S, S + W_WSC + C_WSC_BYTES)`, which
does not wrap, and `S` is 8-aligned. -/
theorem Acc.entry {S : BitVec 64} (hw : WrOK S (W_WSC + C_WSC_BYTES))
    (hb : S.toNat + (W_WSC + C_WSC_BYTES) ≤ 2 ^ 64) (hal : S.toNat % 8 = 0) : Acc S FrWsc.entry := by
  refine ⟨?_, ?_, hal⟩
  · have := WrOK.sub hw W_WSC C_WSC_BYTES (by omega)
    simpa [FrWsc.entry, at', wsc_bytes] using this
  · rw [← wsc_bytes]; omega

end ConLecheX86.Hand.Kept.FrWsc
