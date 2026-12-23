import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import X86WP.Heap.Extra

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open X86WP (XHost)

namespace ConLecheX86.F2.Prove.Cap16.LList120

/-- `Cap16.LList120.internLs_decl` at `internLsC2`. -/
theorem internLs_declC2 [XHost] {stn st' : Store} {us : List Handle} {h' : Handle}
    (hi : stn.internLsC2 us = some (h', st')) : st'.decl = stn.decl := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · rfl
  · rfl
  · rfl

/-- `Cap16.LList120.internLs_ext` at `internLsC2`. -/
theorem internLs_extC2 [XHost] {stn st' : Store} {us : List Handle} {h' : Handle} (hwf : stn.WF)
    (hi : stn.internLsC2 us = some (h', st')) : Store.Ext stn st' := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact hitSt_ext _ _
  · exact addNode2_ext hwf _

/-- `Cap16.LList120.internLs_no_name` at `internLsC2`. -/
theorem internLs_no_nameC2 [XHost] {stn st' : Store} {us : List Handle} {h' : Handle}
    (hi : stn.internLsC2 us = some (h', st')) {h : Handle} {v : NodeN} (hn : st'.node? h = some (.n v))
    (hnone : stn.node? h = none) : False := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · rw [hn] at hnone; cases hnone
  · rw [hitSt_node?] at hn; rw [hn] at hnone; cases hnone
  · rw [addNode2_node?] at hn
    split at hn
    · cases hn
    · rw [hn] at hnone; cases hnone

end ConLecheX86.F2.Prove.Cap16.LList120
