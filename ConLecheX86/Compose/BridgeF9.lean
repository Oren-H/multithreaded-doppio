import X86WP.Mech.Conseq
import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Prove.Env.FactsOk
import ConLecheX86.Compose.Views

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Kept
open ConLecheX86.Prove.Store (StoreCells StoreAcc StoreImg StoreImgOK)
open ConLecheX86.Prove.Env (EnvImg EnvRep EnvCells EnvAcc EnvGeom tableOfK)
open ConLecheX86.Prove.View
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F1.Decl (DeclCells DeclAcc)
open ConLecheX86.Model.Layout (W_END W_ARENA)

namespace ConLecheX86.Compose.BridgeF9

theorem words32_eq (a : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, ih]

/-- A pure fact at the head of an entry's memory. -/
theorem sat_pure_of {φ : Prop} {P R : SepProp} {m : Mem 64} (h : m ⊨ (⌜φ⌝ ∗ P) ∗ R) : φ := by
  obtain ⟨hh, hp, -⟩ := h
  rw [sepConj_assoc, pure_sepConj] at hp
  exact (show φ ∧ _ from hp).1

section
variable [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB)

end

theorem pfx_get {α : Type} {l1 l2 : List α} (h : l1 <+: l2) {k : Nat} (hk : k < l1.length) :
    l2[k]? = l1[k]? := by
  obtain ⟨t, rfl⟩ := h
  exact List.getElem?_append_left hk

theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    have ha : f a = g a := h a (by simp)
    have hl := filterMap_congr' (l := l) (fun x hx => h x (by simp [hx]))
    rw [List.filterMap_cons, List.filterMap_cons, ha, hl]

/-- A table read from words that agree with `ws` on the table's words is the same table. -/
theorem tableAt_congr {ws ws' : List (BitVec 64)} {p : Nat} {c : CInfoH}
    (h : ∀ j, j < p + ConLecheX86.Prove.Env.tableWords (ConLecheX86.Prove.Store.fld (ws.getD p 0) 32 32) →
      ws'.getD j 0 = ws.getD j 0) :
    ConLecheX86.Prove.Env.tableAt ws' p c = ConLecheX86.Prove.Env.tableAt ws p c := by
  have hp : ws'.getD p 0 = ws.getD p 0 := h p (by unfold ConLecheX86.Prove.Env.tableWords; omega)
  have hp1 : ws'.getD (p + 1) 0 = ws.getD (p + 1) 0 := h (p + 1) (by unfold ConLecheX86.Prove.Env.tableWords; omega)
  unfold ConLecheX86.Prove.Env.tableAt
  rw [hp, hp1]
  congr 1
  apply Array.ext_iff.mpr
  refine ⟨by simp, fun i h1 _ => ?_⟩
  simp only [Array.getElem_ofFn]
  unfold ConLecheX86.Prove.Env.u32At
  have h1' : i < ConLecheX86.Prove.Store.fld (ws.getD p 0) 32 32 := by rwa [Array.size_ofFn] at h1
  rw [h _ (by unfold ConLecheX86.Prove.Env.tableWords; omega)]

section
variable [XHost] (O : Outer)

end

end ConLecheX86.Compose.BridgeF9
