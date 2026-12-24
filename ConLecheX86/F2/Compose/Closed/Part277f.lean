import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Bridge.RfvKCallees
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Prove.F11.RfvRow
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappRow
import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.RfvC
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F11.RappC
import ConLecheX86.Prove.F11.RappsCode
import ConLecheX86.Prove.F11.RappGoREntry
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.Prove.Store.MkLListLemmas
import AsmRead
import ConLecheX86.Prove.F5c.CtAtC
import ConLecheX86.Prove.Kept.XPutFind
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PutLemmas
import ConLecheX86.Prove.Kept.Fresh
import ConLecheX86.Prove.Kept.LmPutC
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.CtPut
import ConLecheX86.Prove.Kept.T12View
import ConLecheX86.Prove.Kept.View
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import ConLecheX86.Prove.Kept.FreshMeets
import ConLecheX86.Prove.Kept.FreshStep
import ConLecheX86.Prove.Kept.TypeGet
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.F5.MkAppN2Text
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text
import ConLecheX86.F2.Prove.F10.Mk0Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Closed.Part277f

variable [XHost]

/-! ## The `ib_replace_fvars` cycle: four functions from thirteen placements -/

/-- **The cycle's callee bundle from placements alone**. -/
theorem rfv_cycle_callees_placed [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    {k_app k_lam k_pi k_let k_proj k_sort k_const k_fvar k_lzero k_gf k_appn k_wrap : Nat}
    (p_st_mk_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (p_st_mk_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (p_st_mk_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (p_st_mk_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (p_st_mk_proj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj)
    (p_st_mk_sort : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k_sort)
    (p_st_mk_const : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k_const)
    (p_st_mk_fvar : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_fvar)
    (p_st_mk_lzero : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_lzero)
    (p_st_gen_fix : XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix k_gf)
    (p_mk_app_n : XInfixAt ConLecheX86.Text.Version37.fn.mk_app_n k_appn)
    (p_walk_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : Store) (dg : Nat)
    (hdg64 : dg + 32 < 2 ^ 64) (hdg32 : dg + 32 < 2 ^ 32) :
    ConLecheX86.F2.Prove.F11.Rfv.RfvCallees (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) (dg + 32) := by
  have hgf := ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 p_st_gen_fix
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 p_st_gen_fix
  have happ := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_st_mk_app
  exact ConLecheX86.F2.Compose.Bridge.RfvK.rfvCallees_knot (V := ConLecheX86.F2.Compose.Bridge.wTg i0) st0
    happ (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets p_st_mk_lam)
    (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets p_st_mk_pi)
    (ConLecheX86.F2.Compose.Bridge.wTg_keep i0)
    (ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0)
      (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 p_st_mk_let))
    (ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0)
      (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 p_st_mk_proj))
    (ConLecheX86.F2.Compose.Bridge.B11.mkSortVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0)
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_f2 p_st_mk_sort hgf0))
    (ConLecheX86.F2.Compose.Bridge.B11.mkConstVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0)
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 p_st_mk_const hgf0))
    (ConLecheX86.F2.Compose.Bridge.B11.mkFVarVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0)
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 p_st_mk_fvar hgf0))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0)
      (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets p_st_mk_lzero hgf0))
    (ConLecheX86.F2.Prove.F5.MkAppN.mk_app_n_meets p_mk_app_n (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0)
      (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV_keep i0 st0) (dg := dg) hdg64
      (happ.mono_room (Nat.zero_le dg) (Nat.lt_of_le_of_lt (Nat.le_add_right dg 32) hdg64)))
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 p_walk_wrap) hdg32

/-- **`ib_replace_fvars` (the cycle's top, at `dd + 32`) closed from placements alone**. -/
theorem ib_replace_fvars_closed_placed [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_fvars k)
    {k_app k_lam k_pi k_let k_proj k_sort k_const k_fvar k_lzero k_gf k_appn k_wrap : Nat}
    (p_st_mk_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (p_st_mk_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (p_st_mk_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (p_st_mk_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (p_st_mk_proj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj)
    (p_st_mk_sort : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k_sort)
    (p_st_mk_const : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k_const)
    (p_st_mk_fvar : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_fvar)
    (p_st_mk_lzero : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_lzero)
    (p_st_gen_fix : XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix k_gf)
    (p_mk_app_n : XInfixAt ConLecheX86.Text.Version37.fn.mk_app_n k_appn)
    (p_walk_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : Store) (dg : Nat)
    (hdg64 : dg + 32 < 2 ^ 64) (hdg32 : dg + 32 < 2 ^ 32) (dd : Nat) :
    ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) (dg + 32) dd :=
  ConLecheX86.F2.Compose.Bridge.RfvTwo.rfvDoor_of hk (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0)
    (dg + 32)
    (rfv_cycle_callees_placed p_st_mk_app p_st_mk_lam p_st_mk_pi p_st_mk_let p_st_mk_proj p_st_mk_sort
      p_st_mk_const p_st_mk_fvar p_st_mk_lzero p_st_gen_fix p_mk_app_n p_walk_wrap i0 st0 dg hdg64 hdg32) dd

/-! ## The `ib_replace_apps` cycle: both functions from eleven placements -/

end ConLecheX86.F2.Compose.Closed.Part277f
