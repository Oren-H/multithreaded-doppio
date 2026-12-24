import ConLecheX86.F2.Prove.F7.RecEtaTele
import ConLecheX86Text.Version26

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.RecEtaTele

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.rec_eta_tele := by rfl

end ConLecheX86.F2.Prove.F7.RecEtaTele
