import ConLecheX86.F2.Prove.Lvl.FormC
import ConLecheX86.F2.Prove.Lvl.FlatTop
import ConLecheX86.F2.Prove.Lvl.Nf.Top
import ConLecheX86.F2.Prove.Lvl.Nf.TopText

open Kraken.X64

open X86WP X86WP.Mech

namespace ConLecheX86.F2.Prove.Lvl.FormC

/-- **`lvl_flat` and `lvl_nf` meet their contract**, as one fact for their two callers. -/
theorem lvlFormC_of_text [XHost] {kf kn : Nat} (hf : XInfixAt ConLecheX86.Text.Version30.fn.lvl_flat kf) (hn : XInfixAt ConLecheX86.Text.Version30.fn.lvl_nf kn) : LvlFormC :=
  ⟨Flat.lvl_flat_meets hf, Nf.lvl_nf_meets hn⟩

end ConLecheX86.F2.Prove.Lvl.FormC
