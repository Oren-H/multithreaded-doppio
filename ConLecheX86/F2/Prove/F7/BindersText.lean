import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.BindersInner

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Binders
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.Binders

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The blocks are the text's (the kernel compares the two terms). -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.defeq_binders := by rfl

/-- **`defeq_binders` meets its contract** `bindersC` (the model
copy's `bindersM`, that is `defeqBindersH` on the two binder nodes of one kind), relative to
`inst_rev_range_m` and `st_mk_fvar` and the knot's `defeq` and `infer` at rank `n` (`Callees`): the seven regions
composed. -/
theorem defeq_binders_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.defeq_binders k) {n : Nat}
    (hc : Callees V K n) : (bindersC V K n).Meets 0 (Kraken.Labels.label! "defeq_binders") :=
  defeq_binders_meets_of V K (r_inner V K) (r_out V K) code_eq_text hk hc

end ConLecheX86.F2.Prove.F7.Binders
