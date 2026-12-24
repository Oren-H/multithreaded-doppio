import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.CodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11.G0.StripModel

namespace ConLecheX86.F2.Prove.F11.G0.Strip

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open StripCode (code)
variable [XHost]

/-- **`ib_strip_pis_body` meets `stripPisBodyC σ`** (reservation 0): the code the reader reads from the pinned text
`ib_strip_pis.s`, placed anywhere in any host program, for every model state `σ`, every
input, every caller's frame and return address. -/
theorem ib_strip_pis_body_meets (σ : Type) [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) :
    (stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body") :=
  body_meets σ (ConLecheX86.F2.Prove.F11.G0.StripCode.code_eq_text ▸ hk) stripPis 7 (fun _ hwf n h hh => stripPis_ok hwf n h hh) _
    (Or.inl ⟨rfl, rfl⟩)

/-- **`ib_strip_lams_body` meets `stripLamsBodyC σ`** (reservation 0), as `ib_strip_pis_body_meets`. -/
theorem ib_strip_lams_body_meets (σ : Type) [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) :
    (stripLamsBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_lams_body") :=
  body_meets σ (ConLecheX86.F2.Prove.F11.G0.StripCode.code_eq_text ▸ hk) stripLams 6 (fun _ hwf n h hh => stripLams_ok hwf n h hh) _
    (Or.inr ⟨rfl, rfl⟩)

open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc IbList round8)

/-- **`ib_strip_pis` meets `stripPisC σ`** (reservation 0): the code the reader reads from the pinned text
`ib_strip_pis.s`, placed anywhere in any host program, for every model state `σ`, every
input, every caller's frame and return address. -/
theorem ib_strip_pis_meets (σ : Type) [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) :
    (stripPisC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis") :=
  list_meets σ (ConLecheX86.F2.Prove.F11.G0.StripCode.code_eq_text ▸ hk) stripPis 7 (fun _ hwf n h hh => stripPis_ok hwf n h hh) _
    (Or.inl ⟨rfl, rfl⟩)

/-- **`ib_strip_lams` meets `stripLamsC σ`** (reservation 0), as `ib_strip_pis_meets`. -/
theorem ib_strip_lams_meets (σ : Type) [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) :
    (stripLamsC σ).Meets 0 (Kraken.Labels.label! "ib_strip_lams") :=
  list_meets σ (ConLecheX86.F2.Prove.F11.G0.StripCode.code_eq_text ▸ hk) stripLams 6 (fun _ hwf n h hh => stripLams_ok hwf n h hh) _
    (Or.inr ⟨rfl, rfl⟩)

end ConLecheX86.F2.Prove.F11.G0.Strip
