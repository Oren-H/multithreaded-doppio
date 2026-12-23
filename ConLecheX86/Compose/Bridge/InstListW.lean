import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.FreshT
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.Inst1
import ConLecheX86.Prove.Walk.InstRevStable
import X86WP.Heap.Extra
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11 ConLecheX86.Prove.View ConLecheX86.Prove.Kept

namespace ConLecheX86.Compose.Bridge

section Family

variable {ι : Type} {α : ι → Type}

/-- **A family of contracts with the stack area in its memory**: the ghost names the member `i` (met with the
reservation `dd i`), its ghost and the area's lowest byte. -/
def withAreaS [XHost] (c : (i : ι) → Contract (α i)) (dd : ι → Nat) : Contract (Σ i, α i × BitVec 64) where
  pre p t := (c p.1).pre p.2.1 t ∗ memRegion p.2.2 (t.regs.rsp.toBitVec.toNat - p.2.2.toNat)
  args p t := (c p.1).args p.2.1 t ∧ p.2.2.toNat + dd p.1 ≤ t.regs.rsp.toBitVec.toNat
  post p t s := (c p.1).post p.2.1 t s ∗ memRegion p.2.2 (t.regs.rsp.toBitVec.toNat - p.2.2.toNat)
  res p t s := (c p.1).res p.2.1 t s
  ends p t a s := (c p.1).ends p.2.1 t a s
  acc p t := (c p.1).acc p.2.1 t ∧ StackArea p.2.2 t.regs.rsp.toBitVec

/-- **Every member met at its reservation gives the family at reservation 0**. -/
theorem meets_areaS [XHost] {c : (i : ι) → Contract (α i)} {dd : ι → Nat} {e : Int64}
    (h : ∀ i, (c i).Meets (dd i) e) : (withAreaS c dd).Meets 0 e := by
  rintro ⟨i, x, lo⟩ R ra t hcall hargs hacc hstk
  exact meets_area (h i) (x, lo) R ra t hcall hargs hacc hstk

end Family

/-! ## Small facts -/

/-- The heap layer's u32 cells are the store family's. -/
theorem heap_words32_eq (a : BitVec 64) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, ConLecheX86.Prove.Store.pointsToWords32_nil]
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, ih]

/-- The decoded arguments of handles that decode. -/
def argsOf (st : Store) (vs : List (BitVec 32)) : Array Expr :=
  (vs.map fun v => (st.decodeE v.toNat).getD default).toArray

theorem argsDec_of {st : Store} {vs : List (BitVec 32)} (h : ∀ v ∈ vs, (st.decodeE v.toNat).isSome) :
    ArgsDec st (vs.map fun v => v.toNat).toArray (argsOf st vs) := by
  refine ⟨by simp [argsOf], fun i h1 h2 => ?_⟩
  simp only [List.getElem_toArray, List.getElem_map, argsOf]
  have hm : vs[i]'(by simpa using h1) ∈ vs := List.getElem_mem _
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (h _ hm)
  rw [hE]
  rfl

variable [XHost]

end ConLecheX86.Compose.Bridge
