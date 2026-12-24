import ConLecheX86.Prove.F1.PaIndBuild
import ConLecheX86.Prove.F1.PaIndBuildFactsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (Bnd Look lpCv lpTy lpCt lpRc end_mem wn Rsv namesR exprsR rawR TysAt CtsAt RcsAt TyAt CtAt RcAt ListAt CountsOK
  OptBoolAt flagsMask)

namespace ConLecheX86.Prove.F1.PaIndBuild

open ConLecheX86.Prove.F1.Apply
variable [XHost]

/-- **`pa_ind_build`, the pinned text.** The code the reader reads from the pinned text of `pa_ind_build`, placed anywhere in any host program, meets `buildC`, given `pa_lps` and `pa_push`. -/
theorem pa_ind_build_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Pa1.fn.pa_ind_build k)
    (hlps : PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps"))
    (hpush : PaPush.pushC.Meets 0 (Kraken.Labels.label! "pa_push")) :
    buildC.Meets 48 (Kraken.Labels.label! "pa_ind_build") :=
  pa_ind_build_meets_code (code_eq_text ▸ hk) hlps hpush

end ConLecheX86.Prove.F1.PaIndBuild
