import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Compose.Values.ArmsGeo

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms (ArmsI AArgs RecK reducePinC)
open ConLecheX86.F2.Prove.F9.PinsC (defeqDC)
open ConLecheX86.F2.Prove.View (wTGeom)
open ConLecheX86.Compose.Values.ArmsGeo (meets_of_family meets_of_map)

namespace ConLecheX86.F2.Compose.Values.ArmsGeo

variable [XHost]

/-! ## A restricted arms view, generically (the arms view `A` stays a variable: no model is unfolded) -/

section Restrict

variable (A : ArmsI)

variable {ι : Type} (Gk : ι → A.G → Prop) (hk : ∀ i σ g σ' g', A.Grows σ g σ' g' → Gk i g → Gk i g')
  (hall : ∀ g, ∃ i, Gk i g)

end Restrict

/-! ## The geometry of the store's other tables -/

theorem wTGeom_trans {a b c : StoreTImg} (h1 : wTGeom a b) (h2 : wTGeom b c) : wTGeom a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem wTGeom_refl (a : StoreTImg) : wTGeom a a := ⟨rfl, rfl, rfl⟩

end ConLecheX86.F2.Compose.Values.ArmsGeo
