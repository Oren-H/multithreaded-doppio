import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.GenMakersVC
import ConLecheX86.Prove.Store.MkApp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack)

namespace ConLecheX86.Prove.F5c

variable [XHost]

/-- **What the walk calls**, as hypotheses (each discharged where the callee is proved). -/
structure Callees (V : Tables) (dm : Nat) : Prop where
  app : MkApp.mkAppC.Meets 0 (Kraken.Labels.label! "st_mk_app")
  lam : mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")
  pi : mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi")
  keep : TablesKeep V
  sort : (mkSortVC V).Meets dm (Kraken.Labels.label! "st_mk_sort")
  const : (mkConstVC V).Meets dm (Kraken.Labels.label! "st_mk_const")
  fvar : (mkFVarVC V).Meets dm (Kraken.Labels.label! "st_mk_fvar")
  letE : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let")
  proj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj")
  llist : ∀ hs, (mkLListVC V hs).Meets dm (Kraken.Labels.label! "st_mk_llist")
  subst : (lvlSubstC V).Meets 0 (Kraken.Labels.label! "lvl_subst")
  wrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")
  decl : ∀ st img vi, V.ok st img vi → DeclWordOK st img.ws
  dm_le : dm + 128 ≤ cStackSlack

end ConLecheX86.Prove.F5c
