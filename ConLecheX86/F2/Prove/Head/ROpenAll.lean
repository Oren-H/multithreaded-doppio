import ConLecheX86.F2.Prove.Head.RProjOpen
import ConLecheX86.F2.Models.Head.Keeps

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- The law of the levels' walk, from the machine's functions. -/
theorem lvOK_of {P : WmP} (hF : FnsOK P) : POpen.LvOK P.fe P.C.lv := by
  intro t L σ σ' r T T' hr hwf hT h1 hs hL h2
  obtain ⟨w', -, -, hv⟩ := hF.lv hr hwf hT h1 hs hL h2
  have hg : GdS (σ.store.lbr t) T' := (gdS_lv h2).mpr ((gdS_iff hwf h1 hs).mpr (Nat.le_refl _))
  exact ⟨hv, (noSat_iff w' hv).mpr hg.2⟩

end ConLecheX86.F2.Prove.Head
