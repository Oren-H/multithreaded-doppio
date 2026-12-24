import ConLecheX86.F2.Prove.F11.CrestKeepNest
import ConLecheX86.F2.Prove.F11.CrestCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Crest

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Crest
open ConLecheX86.F2.Prove.F11.Nest (nccKC ncrKC)

open Kraken.Labels in
theorem ib_nest_crest_meets_keep [XHost] (T : TierI) (nd : Nat) {k : Nat} {ndc ndf : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_crest k)
    (hcc : (ConLecheX86.F2.Prove.F11.Nest.nccKC T ndc).Meets 0 (label! "ib_nest_canon_crest"))
    (hrf : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceFVarsK T ndf).Meets 0 (label! "ib_replace_fvars"))
    (hnd : ndc + 16 ≤ nd ∧ ndf + 16 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.Nest.ncrKC T nd).Meets 0 (label! "ib_nest_crest") :=
  NestCr.ncr_meets_codeK T (ConLecheX86.F2.Prove.F11.CrestCode.code_eq_text ▸ hk) nd hcc hrf hnd

end ConLecheX86.F2.Prove.F11.Crest
