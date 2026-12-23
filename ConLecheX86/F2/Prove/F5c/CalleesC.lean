import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2C

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack)

namespace ConLecheX86.F2.Prove.F5c

variable [XHost]

/-- **What the walk calls**, as hypotheses (each discharged where the callee is proved). -/
structure Callees (V : Tables2) (dm : Nat) : Prop where
  app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")
  swk : ConLecheX86.F2.Prove.Store.MkApp.mkAppSwkC2.Meets 0 (Kraken.Labels.label! "st_mk_app_swk")
  new : ConLecheX86.F2.Prove.Store.MkApp.mkAppNewC2.Meets 0 (Kraken.Labels.label! "st_mk_app_new")
  lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")
  pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi")
  keep : TablesKeep2 V
  sort : (ConLecheX86.F2.Prove.Store.mkSortVC V).Meets dm (Kraken.Labels.label! "st_mk_sort")
  const : (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets dm (Kraken.Labels.label! "st_mk_const")
  fvar : (ConLecheX86.F2.Prove.Store.mkFVarVC V).Meets dm (Kraken.Labels.label! "st_mk_fvar")
  letE : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let")
  proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj")
  llist : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dm (Kraken.Labels.label! "st_mk_llist")
  subst : (lvlSubstC V).Meets 0 (Kraken.Labels.label! "lvl_subst")
  wrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")
  decl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us
  dm_le : dm + 128 ≤ cStackSlack

end ConLecheX86.F2.Prove.F5c
