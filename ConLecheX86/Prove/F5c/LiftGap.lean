import ConLecheX86.Prove.F5c.LiftFacts
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.DeclT

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F5c.CtAt
open ConLecheX86.Prove.Kept.Fresh (NameOK)
open ConLecheX86.Prove.View (WholeLaws wholeKView wT)

namespace ConLecheX86.Prove.F5c.Lift.Facts

variable [XHost]

/-- **A family of contracts as one contract** (over the sum of their ghosts). -/
def sigmaC {ι : Type} {β : ι → Type} (c : ∀ i, Contract (β i)) : Contract ((i : ι) × β i) where
  pre p t := (c p.1).pre p.2 t
  args p t := (c p.1).args p.2 t
  post p t s := (c p.1).post p.2 t s
  res p t s := (c p.1).res p.2 t s
  ends p t a s := (c p.1).ends p.2 t a s
  acc p t := (c p.1).acc p.2 t

/-- Every member met gives the family met. -/
theorem sigmaC_meets {ι : Type} {β : ι → Type} {c : ∀ i, Contract (β i)} {d : Nat} {entry : Int64}
    (h : ∀ i, (c i).Meets d entry) : (sigmaC c).Meets d entry := by
  rintro ⟨i, x⟩ R ra t hcall hargs hacc hstk
  exact h i x R ra t hcall hargs hacc hstk

/-! ## `NameOK` at a boundary view -/

omit [XHost] in
theorem node_of_decodeN {st : Store} {n : Handle} (hd : (st.decodeN n).isSome) :
    ∃ nv, st.node? n = some (.n nv) := by
  cases hv : st.viewN? n with
  | none =>
    rw [Store.decodeN.eq_def, hv] at hd
    simp at hd
  | some nv =>
    refine ⟨nv, ?_⟩
    unfold Store.viewN? at hv
    cases hn : st.node? n with
    | none => rw [hn] at hv; cases hv
    | some w =>
      rw [hn] at hv
      cases w with
      | n x => simp only [Option.some.injEq] at hv; rw [hv]
      | e x => cases hv
      | l x => cases hv
      | ls x => cases hv
      | s x => cases hv
      | bs x => cases hv

omit [XHost] in
/-- Level-parameter names each of which decodes decode as a list. -/
theorem namesDec_of_mem {st : Store} : ∀ {ks : List Handle}, (∀ p ∈ ks, (st.decodeN p).isSome = true) →
    ∃ Ks, ConLecheX86.Link.NamesDec st ks Ks
  | [], _ => ⟨[], .nil⟩
  | k :: ks, h => by
    obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp (h k (by simp))
    obtain ⟨Ks, hKs⟩ := namesDec_of_mem (ks := ks) (fun p hp => h p (by simp [hp]))
    exact ⟨K :: Ks, .cons hK hKs⟩

/-! ## The memory -/

end ConLecheX86.Prove.F5c.Lift.Facts
