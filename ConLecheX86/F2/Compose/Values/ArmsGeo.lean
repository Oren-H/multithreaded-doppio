import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Compose.Values.ArmsGeo

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms (ArmsI AArgs RecK reducePinC)
open ConLecheX86.F2.Prove.F9.PinsC (natOpXC divModXC defeqDC inferDC)
open ConLecheX86.F2.Prove.View (wTGeom)
open ConLecheX86.Compose.Values.ArmsGeo (meets_of_family meets_of_map)

namespace ConLecheX86.F2.Compose.Values.ArmsGeo

variable [XHost]

/-! ## A restricted arms view, generically (the arms view `A` stays a variable: no model is unfolded) -/

/-- `A` with `LoOK g lo := A.LoOK g lo ∧ Gk g`, for a `Gk` that `A.Grows` keeps. -/
def restrictLo (A : ArmsI) (Gk : A.G → Prop)
    (hk : ∀ σ g σ' g', A.Grows σ g σ' g' → Gk g → Gk g') : ArmsI :=
  { A with
    LoOK := fun g lo => A.LoOK g lo ∧ Gk g
    lo_grows := fun σ g σ' g' lo hg h => ⟨A.lo_grows σ g σ' g' lo hg h.1, hk σ g σ' g' hg h.2⟩ }

section Restrict

variable (A : ArmsI)

/-- A ghost value at `A` read at a restriction (the same fields). -/
def toR {α : Type} (Gk : A.G → Prop) (hk : ∀ σ g σ' g', A.Grows σ g σ' g' → Gk g → Gk g')
    (x : AArgs A α) : AArgs (restrictLo A Gk hk) α :=
  ⟨x.S, x.B, x.d, x.σ, x.g, x.lo, x.a⟩

/-- A ghost value at a restriction read at `A`. -/
def ofR {α : Type} (Gk : A.G → Prop) (hk : ∀ σ g σ' g', A.Grows σ g σ' g' → Gk g → Gk g')
    (x : AArgs (restrictLo A Gk hk) α) : AArgs A α :=
  ⟨x.S, x.B, x.d, x.σ, x.g, x.lo, x.a⟩

variable {ι : Type} (Gk : ι → A.G → Prop) (hk : ∀ i σ g σ' g', A.Grows σ g σ' g' → Gk i g → Gk i g')
  (hall : ∀ g, ∃ i, Gk i g)

include hall in
/-- **`reduce_pin` at `A`** from its values at every restriction. -/
theorem reducePin_restrict {d : Nat} {e : Int64}
    (h : ∀ i, (reducePinC (restrictLo A (Gk i) (hk i))).Meets d e) : (reducePinC A).Meets d e :=
  meets_of_family (fun i => reducePinC (restrictLo A (Gk i) (hk i))) (fun i => toR A (Gk i) (hk i))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ hs => hs)
    (fun x t hx => by
      obtain ⟨i, hi⟩ := hall x.g
      exact ⟨i, hx.1, hx.2.1, hx.2.2.1, ⟨hx.2.2.2.1, hi⟩, hx.2.2.2.2⟩)
    (fun _ _ _ hs => hs) h

include hall in
/-- **`nat_op_certify` at `A`** from its values at every restriction. -/
theorem natOp_restrict {d : Nat} {e : Int64} (h : ∀ i, (natOpXC (restrictLo A (Gk i) (hk i))).Meets d e) :
    (natOpXC A).Meets d e :=
  meets_of_family (fun i => natOpXC (restrictLo A (Gk i) (hk i))) (fun i => toR A (Gk i) (hk i))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ hs => hs)
    (fun x t hx => by
      obtain ⟨i, hi⟩ := hall x.g
      exact ⟨i, hx.1, hx.2.1, hx.2.2.1, ⟨hx.2.2.2.1, hi⟩, hx.2.2.2.2⟩)
    (fun _ _ _ hs => hs) h

include hall in
/-- **`div_mod_pin` at `A`** from its values at every restriction. -/
theorem divMod_restrict {d : Nat} {e : Int64} (h : ∀ i, (divModXC (restrictLo A (Gk i) (hk i))).Meets d e) :
    (divModXC A).Meets d e :=
  meets_of_family (fun i => divModXC (restrictLo A (Gk i) (hk i))) (fun i => toR A (Gk i) (hk i))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ hs => hs)
    (fun x t hx => by
      obtain ⟨i, hi⟩ := hall x.g
      exact ⟨i, hx.1, hx.2.1, hx.2.2.1, ⟨hx.2.2.2.1, hi⟩, hx.2.2.2.2⟩)
    (fun _ _ _ hs => hs) h

theorem defeqDC_restrict (G1 : A.G → Prop) (h1 : ∀ σ g σ' g', A.Grows σ g σ' g' → G1 g → G1 g') {d : Nat}
    {e : Int64} (h : (defeqDC A).Meets d e) : (defeqDC (restrictLo A G1 h1)).Meets d e :=
  meets_of_map (c := defeqDC (restrictLo A G1 h1)) (c' := defeqDC A) (ofR A G1 h1) (fun _ _ => rfl)
    (fun _ _ _ _ _ hs => hs)
    (fun _ _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1.1, hx.2.2.2.2⟩) (fun _ _ hs => hs) h

/-- **`infer` at a restriction** from its value at `A`. -/
theorem inferDC_restrict (G1 : A.G → Prop) (h1 : ∀ σ g σ' g', A.Grows σ g σ' g' → G1 g → G1 g') {d : Nat}
    {e : Int64} (h : (inferDC A).Meets d e) : (inferDC (restrictLo A G1 h1)).Meets d e :=
  meets_of_map (c := inferDC (restrictLo A G1 h1)) (c' := inferDC A) (ofR A G1 h1) (fun _ _ => rfl)
    (fun _ _ _ _ _ hs => hs)
    (fun _ _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1.1, hx.2.2.2.2⟩) (fun _ _ hs => hs) h

end Restrict

/-! ## The geometry of the store's other tables -/

theorem wTGeom_trans {a b c : StoreTImg} (h1 : wTGeom a b) (h2 : wTGeom b c) : wTGeom a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem wTGeom_refl (a : StoreTImg) : wTGeom a a := ⟨rfl, rfl, rfl⟩

end ConLecheX86.F2.Compose.Values.ArmsGeo
