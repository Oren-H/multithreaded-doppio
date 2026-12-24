import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F7.Infer.Text
import ConLecheX86.F2.Prove.F7.Infer.Darg

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Darg
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-- `darg_meets_code` at the pinned text: a placement of the pinned text's whole `infer.s` places `infer_darg`'s blocks (`hk_darg`). -/
theorem darg_meets_f2 [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.infer k) (V : KView)
    (K : EnvV → Nat → Bool → KnotH)
    (hH : ∀ fe x σ, KRep V fe x σ → InferH fe σ.store x.hs)
    (hL : ∀ fe x σ, KRep V fe x σ → 46 ≤ x.hs.length) (n : Nat) (hKM : KnotMeets V K n) :
    (dargC V K n).Meets 0 (Kraken.Labels.label! "infer_darg") :=
  darg_meets_code (ConLecheX86.F2.Prove.F7.Infer.Text.hk_darg hk) V K hH hL n hKM

end ConLecheX86.F2.Prove.F7.Infer.Darg
