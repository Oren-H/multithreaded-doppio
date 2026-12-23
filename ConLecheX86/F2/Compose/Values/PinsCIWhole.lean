import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms (ArmsI ArmsIR stO stOR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLaws IfaceWholeLawsR)

namespace ConLecheX86.F2.Compose.Values.PinsCIWhole

variable [XHost]

open ConLecheX86.F2.Prove.F9.Arms.Whole in
/-- `PinsCI.live_mp` at `armsWhole O L`. -/
theorem live_mp_whole {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) :
    ∀ (σ : DS (armsWhole O L).C) (h : Handle), (armsWhole O L).LiveH σ h →
      ∃ ent, (stOR (armsWhole O L) σ).nodes[h]? = some ent := by
  intro σ h hl
  obtain ⟨hs, -⟩ := hl
  change ((σ.core.store.nodes[h]?).map Entry.node).isSome = true at hs
  change ∃ ent, σ.core.store.nodes[h]? = some ent
  cases hn : σ.core.store.nodes[h]? with
  | none => rw [hn] at hs; simp at hs
  | some ent => exact ⟨ent, rfl⟩

open ConLecheX86.F2.Prove.F9.Arms.Whole in
/-- `PinsCI.live_mpr` at `armsWhole O L`. -/
theorem live_mpr_whole {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) :
    ∀ (σ : DS (armsWhole O L).C) (h : Handle), (stOR (armsWhole O L) σ).WF2 →
      (∃ ent, (stOR (armsWhole O L) σ).nodes[h]? = some ent) → (armsWhole O L).LiveH σ h := by
  intro σ h hwf hex
  obtain ⟨ent, he⟩ := hex
  have hsp := (hwf.span h ent he).2
  have htl := hwf.top_le
  have hcl := hwf.cap_le
  have hw := Node.units_pos ent.node
  change ((σ.core.store.nodes[h]?).map Entry.node).isSome = true ∧ h < 2 ^ 32
  change σ.core.store.nodes[h]? = some ent at he
  refine ⟨by rw [he]; rfl, ?_⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hw) hsp) (Nat.le_trans htl hcl)

end ConLecheX86.F2.Compose.Values.PinsCIWhole
