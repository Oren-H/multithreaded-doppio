import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.View.LitBasisDef
import ConLecheX86.Prove.F7.LitFlags

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7.LitOk

namespace ConLecheX86.Prove.View

/-! ## The basis over the well-known names -/

/-- A list of well-known names as H slots with their names. -/
def wkSlots (ks : List WkN) : List (Nat × ConLeche.Name) := ks.map fun k => (k.idx, k.name)

theorem slotsOf_one_wk : slotsOf 1 = wkSlots natWk := rfl

theorem slotsOf_four_wk : slotsOf 4 = wkSlots (natWk ++ byteWk) := rfl

theorem slotsOf_two_wk : slotsOf 2 = wkSlots (natWk ++ byteWk ++ strWk) := rfl

/-! ## From the H area's meaning -/

/-- Slot `k.idx` of the H area holds `fe.wk.get k`. -/
theorem slotH_wk {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (h : HOKW fe st hs) (k : WkN) :
    slotH hs k.idx = fe.wk.get k :=
  (h.wk k).2

/-- `foundBase` at the H area is `foundBaseWk`. -/
theorem foundBase_wk {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (h : HOKW fe st hs) (ks : List WkN) :
    foundBase st fe hs (wkSlots ks) = foundBaseWk st fe ks := by
  unfold foundBase foundBaseWk wkSlots
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons, List.all_cons, slotH_wk h k] at ih ⊢; rw [ih]

/-- **The basis at a call**: the kept invariant's form and the H area's meaning give `lit_ok`'s `LitBasis`. -/
theorem litBasis_of_wk {fe : EnvV} {st : Store} {hs : List (BitVec 32)} {lr : BitVec 64} (h : HOKW fe st hs)
    (hb : LitBasisWk st fe lr) : LitBasis st fe lr hs := by
  unfold LitBasis
  rw [slotsOf_one_wk, slotsOf_two_wk, slotsOf_four_wk, foundBase_wk h, foundBase_wk h, foundBase_wk h]
  exact hb

/-- **The name slots hold their names**: every slot of the fifteen names decodes to its name (`HOKW.wkOK`). -/
theorem namesAt_of_hOKW {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (h : HOKW fe st hs) :
    NamesAt st hs (slotsOf 2) := by
  intro p hp
  rw [slotsOf_two_wk, wkSlots] at hp
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
  show st.decodeN (slotH hs k.idx) = some k.name
  rw [slotH_wk h k]
  exact h.wkOK k

/-- The slots of every mask. -/
theorem namesAt_slotsOf_of_hOKW {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (h : HOKW fe st hs)
    (mask : Nat) : NamesAt st hs (slotsOf mask) := by
  intro p hp
  refine namesAt_of_hOKW h p ?_
  unfold slotsOf at hp
  split at hp
  · exact List.mem_append_left _ (List.mem_append_left _ hp)
  · split at hp
    · exact List.mem_append_left _ hp
    · exact hp

/-! ## Kept by a store step -/

/-- The table's lookup reads only the name words. -/
theorem foundBaseWk_of_decl {st st' : Store} (hd : st'.decl = st.decl) (fe : EnvV) (ks : List WkN) :
    foundBaseWk st' fe ks = foundBaseWk st fe ks := by
  unfold foundBaseWk EnvT.findH Store.declOf
  rw [hd]

/-- **The basis is kept by every step that keeps the name words.** -/
theorem LitBasisWk.of_decl {st st' : Store} {fe : EnvV} {lr : BitVec 64} (hd : st'.decl = st.decl)
    (hb : LitBasisWk st fe lr) : LitBasisWk st' fe lr := by
  unfold LitBasisWk at hb ⊢
  rw [foundBaseWk_of_decl hd, foundBaseWk_of_decl hd, foundBaseWk_of_decl hd]
  exact hb

/-- **The basis is kept by a knot store step** (F7's `StoreStep` keeps `decl`). -/
theorem LitBasisWk.of_step {st st' : Store} {img img' : StoreImg} {fe : EnvV} {lr : BitVec 64}
    (hs : ConLecheX86.Prove.F7.StoreStep st st' img img') (hb : LitBasisWk st fe lr) : LitBasisWk st' fe lr :=
  LitBasisWk.of_decl hs.decl' hb

/-- **`LitResOK` is kept by every step that keeps the literal flags.** -/
theorem LitResOK.of_flags {st st' : Store} {lr : BitVec 64} (hn : st'.natRes = st.natRes)
    (hs : st'.strRes = st.strRes) (h : LitResOK st lr) : LitResOK st' lr := by
  unfold LitResOK at h ⊢
  rw [hn, hs]
  exact h

end ConLecheX86.Prove.View
