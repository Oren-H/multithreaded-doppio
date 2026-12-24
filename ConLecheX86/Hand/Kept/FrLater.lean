import ConLecheX86.Hand.Kept.FrLpu
import ConLecheX86.Hand.WscTab
import ConLecheX86.Hand.Lx.Sim

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.Kept.MemoTable (FlushKeep)

namespace ConLecheX86.Hand.Kept.FrLater

/-- The entries' room. -/
@[irreducible] def CAP : Nat := 2097136

theorem CAP_eq : CAP = 2097136 := by unfold CAP; rfl

structure Img where
  /-- the number of the entries -/
  n : BitVec 64
  /-- the account: any number -/
  sum : BitVec 64
  /-- how far the stretches have been counted: any number -/
  cnt : BitVec 64
  /-- the entries' words -/
  ws : List (BitVec 32)
  deriving Inhabited

/-- Its cells at the state block `S`. -/
def cells (S : BitVec 64) (f : Img) : SepProp :=
  ((S + 58265664#64) ↦₆₄ f.n) ∗ ((S + 58265672#64) ↦₆₄ f.sum) ∗ ((S + 58265680#64) ↦₆₄ f.cnt) ∗ ((S + 58720320#64) ↦₃₂* f.ws)

theorem cells_noro (S : BitVec 64) (f : Img) : (cells S f).NoRO :=
  NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (FrLpu.words32_noro _ _)))

/-- What a knot call keeps: the room. -/
def Same (a b : Img) : Prop := b.ws.length = a.ws.length

theorem Same.refl (f : Img) : Same f f := rfl

theorem Same.trans {a b c : Img} (h1 : Same a b) (h2 : Same b c) : Same a c := Eq.trans h2 h1

/-- **What is said of an entry**: an expression of the store with a level name in it. -/
def Asked (st : Store) (h : Handle) : Prop := (st.decodeE h).isSome ∧ st.hasLP h = true

theorem Asked.ext {st st' : Store} {h : Handle} (ha : Asked st h) (hx : Ext st st') : Asked st' h := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp ha.1
  exact ⟨by rw [ConLecheX86.Link.decodeE_ext hx hE]; rfl, ConLecheX86.Hand.Lx.hasLP_extX hx ha.2⟩

/-- **The clause**, over the store alone. -/
def Holds (st : Store) (f : Img) : Prop :=
  f.ws.length = CAP ∧ f.n.toNat ≤ CAP ∧ ∀ i, i < f.n.toNat → Asked st (f.ws.getD i 0#32).toNat

section
variable {st st' : Store} {f : Img}

theorem Holds.mono (h : Holds st f) (hs : ∀ x, Asked st x → Asked st' x) : Holds st' f := ⟨h.1, h.2.1, fun i hi => hs _ (h.2.2 i hi)⟩

/-- A grown store keeps it. -/
theorem Holds.ext (h : Holds st f) (hx : Ext st st') : Holds st' f := h.mono fun _ ha => ha.ext hx

/-- **No entry**: it holds at any store. -/
theorem Holds.none (hl : f.ws.length = CAP) (hn : f.n = 0#64) : Holds st f :=
  ⟨hl, by rw [hn]; exact Nat.zero_le _, fun i hi => absurd hi (by rw [hn]; exact Nat.not_lt_zero i)⟩

/-- **An entry read.** -/
theorem Holds.get (h : Holds st f) {i : Nat} (hi : i < f.n.toNat) : Asked st (f.ws.getD i 0#32).toNat := h.2.2 i hi

/-- **An entry written** behind the last one. -/
theorem Holds.put {v : BitVec 32} (h : Holds st f) (hn : f.n.toNat < CAP) (hv : Asked st v.toNat) : Holds st { f with n := f.n + 1#64, ws := f.ws.set f.n.toNat v } := by
  have hC := CAP_eq
  have e : (f.n + 1#64).toNat = f.n.toNat + 1 := by rw [BitVec.toNat_add]; show (f.n.toNat + 1) % 2 ^ 64 = _; omega
  refine ⟨List.length_set.trans h.1, by show (f.n + 1#64).toNat ≤ CAP; omega, fun i hi => ?_⟩
  replace hi : i < (f.n + 1#64).toNat := hi
  show Asked st ((f.ws.set f.n.toNat v).getD i 0#32).toNat
  by_cases hc : i = f.n.toNat
  · subst hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [h.1]; exact hn)]
    exact hv
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hc), ← List.getD_eq_getElem?_getD]
    exact h.2.2 i (by omega)

/-- The entries given up: every one was asked. -/
theorem Holds.clear (h : Holds st f) : Holds st { f with n := 0#64 } := Holds.none h.1 rfl

/-- Another account. -/
theorem Holds.setSum (h : Holds st f) (v : BitVec 64) : Holds st { f with sum := v } := h

end

/-- The tenant's clause at a state. -/
def OK (_fe : EnvV) (σ : RState) (f : Img) : Prop := Holds σ.store f

variable {fe fe' : EnvV} {σ σ' : RState} {f : Img}

/-- The image behind a flush: no entry. -/
def zero (f : Img) : Img := ⟨0#64, 0#64, f.cnt, f.ws⟩

/-- The entry's image: every word 0. -/
def entry : Img := ⟨0#64, 0#64, 0#64, List.replicate CAP 0#32⟩

theorem Same.zero (f : Img) : Same f (FrLater.zero f) := rfl

theorem OK.zero (h : OK fe σ f) : OK fe' σ' (FrLater.zero f) := Holds.none h.1 rfl

theorem OK.entry (fe : EnvV) (σ : RState) : OK fe σ FrLater.entry := Holds.none List.length_replicate rfl

/-- A grown store keeps the clause. -/
theorem OK.ext {st' : Store} (h : OK fe σ f) (hx : Ext σ.store st') : OK fe { σ with store := st' } f := Holds.ext h hx

/-- An install of one constant keeps the clause. -/
theorem OK.install {c : CInfoH} (h : OK fe σ f) :
    OK { fe with base := (EnvT.pushConst σ.store fe.base c).2 } { σ with store := (EnvT.pushConst σ.store fe.base c).1 } f :=
  Holds.mono h fun _ ha => ha.ext (ConLecheX86.Link.setDecl_ext σ.store c.cv.name _).1

/-- A retop keeps the clause: every node lies below the top. -/
theorem OK.retop (t c : Nat) (hwf : σ.store.WF) (h : OK fe σ f) :
    OK fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c } f := by
  refine Holds.mono h fun v ha => ?_
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.Walk.view_of_isSome ha.1
  obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.mp (ConLecheX86.Link.node?_of_viewE hw)
  have hlt : decide (v < σ.store.top) = true := by simpa using hwf.lt_top he
  refine ⟨?_, ?_⟩
  · show ((σ.store.restrict (fun g => decide (g < σ.store.top)) t c).decodeE v).isSome
    rw [ConLecheX86.Link.restrict_decodeE (K := fun g => decide (g < σ.store.top)) hwf (ConLecheX86.Link.childClosed_lt hwf _) hlt]
    exact ha.1
  · show (σ.store.restrict (fun g => decide (g < σ.store.top)) t c).hasLP v = true
    unfold Store.hasLP
    rw [ConLecheX86.Link.restrict_hdrD σ.store (fun g => decide (g < σ.store.top)) t c hlt]
    exact ha.2

/-- The clause says nothing of what is open now. -/
theorem OK.withCtx (h : OK fe σ f) (G : List Handle) : OK fe { σ with store := σ.store.withCtx G } f :=
  Holds.mono h fun _ ha => ⟨ConLecheX86.Hand.WscTab.decodeE_isSome_withCtx G _ ha.1, ha.2⟩

/-! ## The entry -/

/-- Zero words from `a` on: the number, the account, the place counted to, and from the ninth on the entries. -/
theorem zero_words (a : BitVec 64) (k : Nat) :
    (a ↦₆₄* List.replicate (8 + k) 0#64) ⊢ ((a ↦₆₄ 0#64) ∗ ((a + 8#64) ↦₆₄ 0#64) ∗ ((a + 16#64) ↦₆₄ 0#64) ∗ ((a + 64#64) ↦₃₂* List.replicate (2 * k) 0#32)) ∗ anyHeap := by
  have e : (a ↦₆₄* List.replicate (8 + k) 0#64) = (a ↦₆₄ 0#64) ∗ ((a + 8#64) ↦₆₄ 0#64) ∗ ((a + 16#64) ↦₆₄ 0#64) ∗ (((a + 16#64 + 8#64) ↦₆₄* List.replicate 5 0#64) ∗ ((a + 64#64) ↦₃₂* List.replicate (2 * k) 0#32)) := by
    rw [show List.replicate (8 + k) 0#64 = 0#64 :: 0#64 :: 0#64 :: (List.replicate 5 0#64 ++ List.replicate k 0#64) by rw [List.replicate_append_replicate, show 8 + k = 5 + k + 1 + 1 + 1 by omega]; rfl,
      pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, show a + 8#64 + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl, WordList.words_append, List.length_replicate, FrLpu.words64_zero_halves _ k,
      show a + 16#64 + 8#64 + BitVec.ofNat 64 (8 * 5) = a + 64#64 by simp only [BitVec.add_assoc]; rfl]
  rw [e]
  refine entails_trans (Entails.of_eq (show _ = ((a ↦₆₄ 0#64) ∗ ((a + 8#64) ↦₆₄ 0#64) ∗ ((a + 16#64) ↦₆₄ 0#64) ∗ ((a + 64#64) ↦₃₂* List.replicate (2 * k) 0#32)) ∗ ((a + 16#64 + 8#64) ↦₆₄* List.replicate 5 0#64) by ac_rfl)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

/-- The area's 64-bit words. -/
@[irreducible] def WORDS : Nat := 8 + 1048568

theorem WORDS_eq : WORDS = 8 + 1048568 := by unfold WORDS; rfl

theorem two_words : 2 * 1048568 = CAP := by rw [CAP_eq]

/-- The zero words that the entry gives: the head's 64 bytes, and the entries' area, which begins 64 bytes before them. -/
def entryZ (S : BitVec 64) : SepProp := ((S + 58265664#64) ↦₆₄* List.replicate 8 0#64) ∗ ((S + 58720256#64) ↦₆₄* List.replicate WORDS 0#64)

/-- **The two areas' zero words are the entry's image.** -/
theorem cells_entry (S : BitVec 64) : entryZ S ⊢ cells S entry ∗ anyHeap := by
  have h1 := zero_words (S + 58265664#64) 0
  have h2 := zero_words (S + 58720256#64) 1048568
  rw [show S + 58265664#64 + 8#64 = S + 58265672#64 by rw [BitVec.add_assoc]; rfl, show S + 58265664#64 + 16#64 = S + 58265680#64 by rw [BitVec.add_assoc]; rfl] at h1
  rw [two_words, ← WORDS_eq, show S + 58720256#64 + 64#64 = S + 58720320#64 by rw [BitVec.add_assoc]; rfl] at h2
  unfold entryZ
  refine entails_trans (sepConj_mono h1 h2) ?_
  refine entails_trans (Entails.of_eq ((fun A B C D E F G H K L : SepProp => by ac_rfl : ∀ A B C D E F G H K L : SepProp,
    ((A ∗ B ∗ C ∗ D) ∗ E) ∗ ((F ∗ G ∗ H ∗ K) ∗ L) = (A ∗ B ∗ C ∗ K) ∗ (D ∗ E ∗ F ∗ G ∗ H ∗ L)) _ _ _ _ _ _ _ _ _ _)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

variable [XHost]

/-- Its access facts: the three words, the entries; the area does not wrap. -/
def Acc (S : BitVec 64) (f : Img) : Prop := WrOK (S + 58265664#64) 24 ∧ WrOK (S + 58720320#64) (4 * f.ws.length) ∧ S.toNat + 67108864 ≤ 2 ^ 64

theorem Acc.same {S : BitVec 64} {a b : Img} (hs : Same a b) (h : Acc S a) : Acc S b := ⟨h.1, by rw [hs]; exact h.2.1, h.2.2⟩

theorem Acc.entry {S : BitVec 64} (hw : WrOK S 67108864) (hb : S.toNat + 67108864 ≤ 2 ^ 64) : Acc S FrLater.entry := by
  have h := WrOK.sub hw 58720320 (4 * CAP) (by rw [CAP_eq]; decide)
  have e : FrLater.entry.ws.length = CAP := List.length_replicate
  exact ⟨WrOK.sub hw 58265664 24 (by decide), by rw [e]; exact h, hb⟩

end ConLecheX86.Hand.Kept.FrLater
