import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Prove.PinsC16.Compose.Values.PinsVIGeo
import ConLecheX86.F2.Compose.Values.ArmsGeo

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St)

namespace ConLecheX86.F2.Compose.Supply.CapKeepStep

/-- **The cap words' part at a map is kept across every step that keeps the store's capacity.** -/
theorem capOuterM_keep_of [XHost] {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : Nat)
    {R : St L2 → St L2 → Prop} (hR : ∀ σ σ', R σ σ' → σ'.rs.store.cap = σ.rs.store.cap) :
    ConLecheX86.F2.Compose.OuterAll.KeepAcross (ConLecheX86.F2.Compose.OuterCap.capOuterM M Lw) R :=
  fun _ _ σ σ' o hr => ⟨o, rfl, ConLecheX86.F2.Compose.OuterCap.capOuterM_cells_ext (hR σ σ' hr)⟩

/-- **Across `pn_variant`'s step**, the capped hand's `PinStepR`. -/
theorem capOuterM_keep_pinStepC16 [XHost] {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : Nat) :
    ConLecheX86.F2.Compose.OuterAll.KeepAcross (ConLecheX86.F2.Compose.OuterCap.capOuterM (L2 := L2) M Lw)
      ConLecheX86.F2.Compose.Values.PinsVIGeo.C16.PinStepR :=
  capOuterM_keep_of M Lw fun _ _ hr => hr.1.cap

/-- **Across `PinsSame`**, through the same lemma. -/
theorem capOuterM_keep_same [XHost] {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : Nat) :
    ConLecheX86.F2.Compose.OuterAll.KeepAcross (ConLecheX86.F2.Compose.OuterCap.capOuterM (L2 := L2) M Lw)
      ConLecheX86.F2.Compose.OuterAll.PinsSame :=
  capOuterM_keep_of M Lw fun _ _ hr => hr.1.cap

end ConLecheX86.F2.Compose.Supply.CapKeepStep
