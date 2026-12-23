import ConLecheX86.Hand.Prove.Lvl.LeqLlq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel
open ConLecheX86.Hand.Prove.Lvl.LeqLlq

namespace ConLecheX86.Hand.Prove.Lvl.LlqT

/-- **Every slot's promise**: each of the `2^19` slots of the words `q` keeps `SlotTrue` at the store `st` and the
image `img`. -/
def LlqI (st : Store) (img : StoreImg2) (q : List (BitVec 64)) : Prop :=
  ∀ i, i < 2 ^ 19 → SlotTrue st img (q.getD (4 * i) 0#64) (q.getD (4 * i + 1) 0#64) (q.getD (4 * i + 2) 0#64)

/-- **Some model state stands at the store `st` and the image `img`**: its store is `st` and the image's lsimp cells
are its lsimp. -/
def LsAt (st : Store) (img : StoreImg2) : Prop := ∃ σ : RState, σ.store = st ∧ LsRel σ img.us

def ReplayLaw : Prop :=
  ∀ {f l r : Nat} {d : Int} {σ0 σ1 σ : RState} {v : Option Bool} {us0 : List (BitVec 32)} {img : StoreImg2},
    leqCoreLHF2 f l r d σ0 = .ok (v, σ1) → σ0.store.WF → LsRel σ0 us0 → StoreImgOK2 σ1.store img → LsRel σ1 img.us →
    σ.store = σ1.store → LsRel σ img.us → leqCoreLHF2 f l r d σ = .ok (v, σ)

variable [XHost]

/-- **The tables `V` with the answer table** at `S + 520093696`. -/
def llqT (V : Tables2) : Tables2 where
  Img := V.Img × List (BitVec 64)
  cells S p := V.cells S p.1 ∗ (llqBase S ↦₆₄* p.2)
  ok st img p := V.ok st img p.1 ∧ p.2.length = 2 ^ 21 ∧ LlqI st img p.2 ∧ LsAt st img
  acc S p := V.acc S p.1 ∧ WrOK (llqBase S) 16777216
  noro S p := SepProp.NoRO.sepConj (V.noro S p.1) (SepProp.NoRO.pointsToWords64 _ _)

/-- `llqT V` has the answer table, given the replay law. -/
def hasLlq (V : Tables2) (hr : ReplayLaw) : HasLlq (llqT V) where
  q p := p.2
  setq p q' := (p.1, q')
  rest S p := V.cells S p.1
  cells _ _ := rfl
  cells_set _ _ _ := rfl
  len h := h.2.1
  rd h := RdOK.of_wr h.2
  wr h := h.2
  acc_set h := h
  hit h hi := h.2.2.1 _ hi
  write {st img vi i q'} h hi hlen heq hs := by
    refine ⟨h.1, by rw [hlen]; exact h.2.1, fun j hj => ?_, h.2.2.2⟩
    by_cases e : j = i
    · subst e; exact hs
    · have e0 : (4 * j) / 4 ≠ i := by omega
      have e1 : (4 * j + 1) / 4 ≠ i := by omega
      have e2 : (4 * j + 2) / 4 ≠ i := by omega
      show SlotTrue st img (q'.getD (4 * j) 0#64) (q'.getD (4 * j + 1) 0#64) (q'.getD (4 * j + 2) 0#64)
      rw [heq _ e0, heq _ e1, heq _ e2]
      exact h.2.2.1 j hj
  replay := hr

end ConLecheX86.Hand.Prove.Lvl.LlqT
