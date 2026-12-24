import ConLecheX86.F2.Prove.F7.StuckIrrel
import ConLecheX86Text.Version29

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.StuckIrrel
open_if_ns ConLecheX86.Prove

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxRecDepth 8192 in
omit [XHost] in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text_rec : code = ConLecheX86.Text.Version29.fn.stuck_irrel := by rfl

/-- **`stuck_irrel` meets its contract.** The code the reader reads from the pinned text of `stuck_irrel`, placed anywhere in any host program, meets `armC (VE W) K stuckIrrelHF2 n`
(the knot form at rank `n`, over any knot `K` and any view with the environment) whenever the code at `rec_eta_cert`, `struct_eta_cert`, `struct_unit_cert` and `proof_irrel` meets theirs at the
same rank: for every model state the bytes stand for (`KRep`) and every pair of live expression handles `a`, `b` in `rdi`, `rsi` and depth `d` in `rdx`, the call returns `rax` = the value of
`stuckIrrelHF2 eager (K fe n eager) fe d a b` with the new state's image in memory, or ends at a give-up. -/
theorem stuck_irrel_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.stuck_irrel k) (n : Nat)
    (hrec : (armC (VE W) K M3c.recEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "rec_eta_cert"))
    (hse : (armC (VE W) K M3c.structEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_eta_cert"))
    (hsu : (armC (VE W) K M3c.structUnitCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_unit_cert"))
    (hpi : (armC (VE W) K proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel")) :
    (armC (VE W) K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel") :=
  stuckIrrel_meets_code W K (code_eq_text_rec ▸ hk) n hrec hse hsu hpi

end ConLecheX86.F2.Prove.F7.StuckIrrel
