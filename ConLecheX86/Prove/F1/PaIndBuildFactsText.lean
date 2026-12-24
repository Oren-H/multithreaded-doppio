import ConLecheX86.Prove.F1.PaIndBuildFacts
import ConLecheX86Text.Pa1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (Bnd Look lpCv lpTy lpCt lpRc end_mem wn Rsv namesR exprsR rawR TysAt CtsAt RcsAt TyAt CtAt RcAt ListAt CountsOK
  OptBoolAt flagsMask)

namespace ConLecheX86.Prove.F1.PaIndBuild

open ConLecheX86.Prove.F1.Apply

/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Pa1.fn.pa_ind_build := by rfl

end ConLecheX86.Prove.F1.PaIndBuild
