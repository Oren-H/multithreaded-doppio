import ConLecheX86.F2.Compose.Values.ArmsGeo
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms (ArmsIR AArgsR RecK reducePinCR)
open ConLecheX86.F2.Prove.F9.PinsC (natOpXCR divModXCR defeqDCR inferDCR)
open ConLecheX86.Compose.Values.ArmsGeo (meets_of_family meets_of_map)

namespace ConLecheX86.F2.Compose.Values.ArmsGeo

variable [XHost]

/-! ## A restricted arms view, generically (the arms view `A` stays a variable: no model is unfolded) -/

/-- `A` with `LoOK g lo := A.LoOK g lo ∧ Gk g`, for a `Gk` that `A.Grows` keeps (the marking arms view). -/
def restrictLoR (A : ArmsIR) (Gk : A.G → Prop)
    (hk : ∀ σ g σ' g', A.Grows σ g σ' g' → Gk g → Gk g') : ArmsIR :=
  { A with
    LoOK := fun g lo => A.LoOK g lo ∧ Gk g
    lo_grows := fun σ g σ' g' lo hg h => ⟨A.lo_grows σ g σ' g' lo hg h.1, hk σ g σ' g' hg h.2⟩ }

section Restrict

variable (A : ArmsIR)

/-- A ghost value at `A` read at a restriction (the same fields). -/
def toRR {α : Type} (Gk : A.G → Prop) (hk : ∀ σ g σ' g', A.Grows σ g σ' g' → Gk g → Gk g')
    (x : AArgsR A α) : AArgsR (restrictLoR A Gk hk) α :=
  ⟨x.S, x.B, x.d, x.σ, x.g, x.lo, x.a⟩

/-- A ghost value at a restriction read at `A`. -/
def ofRR {α : Type} (Gk : A.G → Prop) (hk : ∀ σ g σ' g', A.Grows σ g σ' g' → Gk g → Gk g')
    (x : AArgsR (restrictLoR A Gk hk) α) : AArgsR A α :=
  ⟨x.S, x.B, x.d, x.σ, x.g, x.lo, x.a⟩

variable {ι : Type} (Gk : ι → A.G → Prop) (hk : ∀ i σ g σ' g', A.Grows σ g σ' g' → Gk i g → Gk i g')
  (hall : ∀ g, ∃ i, Gk i g)

include hall in
/-- **`reduce_pin` at `A`** from its values at every restriction (`reducePinCR`). -/
theorem reducePin_restrictR {d : Nat} {e : Int64}
    (h : ∀ i, (reducePinCR (restrictLoR A (Gk i) (hk i))).Meets d e) : (reducePinCR A).Meets d e :=
  meets_of_family (fun i => reducePinCR (restrictLoR A (Gk i) (hk i))) (fun i => toRR A (Gk i) (hk i))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ hs => hs)
    (fun x t hx => by
      obtain ⟨i, hi⟩ := hall x.g
      exact ⟨i, hx.1, hx.2.1, hx.2.2.1, ⟨hx.2.2.2.1, hi⟩, hx.2.2.2.2⟩)
    (fun _ _ _ hs => hs) h

include hall in
/-- **`nat_op_certify` at `A`** from its values at every restriction (`natOpXCR`). -/
theorem natOp_restrictR {d : Nat} {e : Int64} (h : ∀ i, (natOpXCR (restrictLoR A (Gk i) (hk i))).Meets d e) :
    (natOpXCR A).Meets d e :=
  meets_of_family (fun i => natOpXCR (restrictLoR A (Gk i) (hk i))) (fun i => toRR A (Gk i) (hk i))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ hs => hs)
    (fun x t hx => by
      obtain ⟨i, hi⟩ := hall x.g
      exact ⟨i, hx.1, hx.2.1, hx.2.2.1, ⟨hx.2.2.2.1, hi⟩, hx.2.2.2.2⟩)
    (fun _ _ _ hs => hs) h

include hall in
/-- **`div_mod_pin` at `A`** from its values at every restriction (`divModXCR`). -/
theorem divMod_restrictR {d : Nat} {e : Int64} (h : ∀ i, (divModXCR (restrictLoR A (Gk i) (hk i))).Meets d e) :
    (divModXCR A).Meets d e :=
  meets_of_family (fun i => divModXCR (restrictLoR A (Gk i) (hk i))) (fun i => toRR A (Gk i) (hk i))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ hs => hs)
    (fun x t hx => by
      obtain ⟨i, hi⟩ := hall x.g
      exact ⟨i, hx.1, hx.2.1, hx.2.2.1, ⟨hx.2.2.2.1, hi⟩, hx.2.2.2.2⟩)
    (fun _ _ _ hs => hs) h

/-- **`defeq` at a restriction** from its value at `A` (the restriction's conjunct dropped; `defeqDCR`). -/
theorem defeqDC_restrictR (G1 : A.G → Prop) (h1 : ∀ σ g σ' g', A.Grows σ g σ' g' → G1 g → G1 g') {d : Nat}
    {e : Int64} (h : (defeqDCR A).Meets d e) : (defeqDCR (restrictLoR A G1 h1)).Meets d e :=
  meets_of_map (c := defeqDCR (restrictLoR A G1 h1)) (c' := defeqDCR A) (ofRR A G1 h1) (fun _ _ => rfl)
    (fun _ _ _ _ _ hs => hs)
    (fun _ _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1.1, hx.2.2.2.2⟩) (fun _ _ hs => hs) h

/-- **`infer` at a restriction** from its value at `A` (`inferDCR`). -/
theorem inferDC_restrictR (G1 : A.G → Prop) (h1 : ∀ σ g σ' g', A.Grows σ g σ' g' → G1 g → G1 g') {d : Nat}
    {e : Int64} (h : (inferDCR A).Meets d e) : (inferDCR (restrictLoR A G1 h1)).Meets d e :=
  meets_of_map (c := inferDCR (restrictLoR A G1 h1)) (c' := inferDCR A) (ofRR A G1 h1) (fun _ _ => rfl)
    (fun _ _ _ _ _ hs => hs)
    (fun _ _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1.1, hx.2.2.2.2⟩) (fun _ _ hs => hs) h

end Restrict

end ConLecheX86.F2.Compose.Values.ArmsGeo
