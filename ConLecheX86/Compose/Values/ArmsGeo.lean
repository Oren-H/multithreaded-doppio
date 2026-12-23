import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Prove.F9.PinsC.Bridge

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.PinsC
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.View (wTGeom)

namespace ConLecheX86.Compose.Values.ArmsGeo

/-! ## A contract's value from contracts over another ghost type -/

/-- From a family of contracts `c' i` over ghost types `α' i`, with the same memory, outcomes and access facts as
`c` along maps `f i`, and one member's argument facts at every entry of `c`. -/
theorem meets_of_family [XHost] {ι : Type} {α : Type} {α' : ι → Type} {c : Contract α}
    (c' : ∀ i, Contract (α' i)) (f : ∀ i, α → α' i) {d : Nat} {e : Int64}
    (hpre : ∀ i x t, (c' i).pre (f i x) t = c.pre x t)
    (hout : ∀ i x R ra t st, (c' i).Outcome d (f i x) R ra t st → c.Outcome d x R ra t st)
    (hargs : ∀ x t, c.args x t → ∃ i, (c' i).args (f i x) t)
    (hacc : ∀ i x t, c.acc x t → (c' i).acc (f i x) t)
    (h : ∀ i, (c' i).Meets d e) : c.Meets d e := by
  intro x R ra t hcall ha hac hstk
  obtain ⟨i, hi⟩ := hargs x _ ha
  have hcall' : Kraken.X64.SysV.Call d (Satisfies ((c' i).pre (f i x) t.noMem ∗ R)) ra t := by
    rw [hpre]; exact hcall
  exact eventually_weaken _ _ _ _ (fun st hs => hout i x R ra t st hs)
    (h i (f i x) R ra t hcall' hi (hacc i x _ hac) hstk)

/-- One contract `c'` over another ghost type, along a map `f`. -/
theorem meets_of_map [XHost] {α α' : Type} {c : Contract α} {c' : Contract α'} (f : α → α') {d : Nat} {e : Int64}
    (hpre : ∀ x t, c'.pre (f x) t = c.pre x t)
    (hout : ∀ x R ra t st, c'.Outcome d (f x) R ra t st → c.Outcome d x R ra t st)
    (hargs : ∀ x t, c.args x t → c'.args (f x) t)
    (hacc : ∀ x t, c.acc x t → c'.acc (f x) t)
    (h : c'.Meets d e) : c.Meets d e :=
  meets_of_family (ι := Unit) (fun _ => c') (fun _ => f) (fun _ => hpre) (fun _ => hout)
    (fun x t hx => ⟨(), hargs x t hx⟩) (fun _ => hacc) (fun _ => h)

variable [XHost]

/-! ## A restricted arms view, generically (the arms view `A` stays a variable: no model is unfolded) -/

section Restrict

variable (A : ArmsI)

variable {ι : Type} (Gk : ι → A.G → Prop) (hk : ∀ i σ g σ' g', A.Grows σ g σ' g' → Gk i g → Gk i g')
  (hall : ∀ g, ∃ i, Gk i g)

end Restrict

/-! ## The geometry of the store's other tables -/

section Geo

variable (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB)

open ConLecheX86.Prove.F9.Arms.Whole

end Geo

end ConLecheX86.Compose.Values.ArmsGeo
