import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.CrestKeepCanon
import ConLecheX86.F2.Prove.F11.CrestKeepNest
import ConLecheX86.F2.Prove.F11.CrestIpwOwnKeep
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappRow
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.Bridge.PartCrest
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Compose.Bridge.RappK
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.Prove.F11.Blk.CrecMakeAny
import ConLecheX86.Prove.F11.Blk.CrecMakeAnyForms
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Tbl.Code
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.Prove.F11.Tbl.RecFireLev
import ConLecheX86.Prove.F11.Tbl.CheckTables151
import ConLecheX86.Prove.F11.Tbl.SpbLemmas
import ConLecheX86.Prove.Lvl.EquivC
import ConLecheX86.Prove.Lvl.EquivModel
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.View.Laws.KeptStep
import ConLecheX86.Compose.LinkF8.LeqvRelB
import ConLecheX86.Prove.F5.Spine
import AsmRead
import ConLecheX86.Prove.F5c.CtAtC
import ConLecheX86.Prove.F5c.CalleesC
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F7.Infer.GuardSig
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import Kraken.X64.Parser
import ConLecheX86.Prove.F7.G7aEtaSpec
import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86.Compose.Bridge.LeafAbsA
import ConLecheX86.Compose.Bridge.AbsKnot
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Walk.AbsGoMeets
import ConLecheX86.Prove.Store.MkProjHdr
import ConLecheX86Text.Checker2
import ConLecheX86.Prove.F5c.LPLend
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeStated
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.NestCrestK

def StmtRappCycleCallees : Prop :=
  ∀ [XHost] {k_app k_lam k_pi k_let k_proj k_sort k_fvar k_lzero k_wrap k_gf : Nat}
    (_p_st_mk_app : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app k_app)
    (_p_st_mk_lam : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam k_lam)
    (_p_st_mk_pi : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi k_pi)
    (_p_st_mk_let : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let k_let)
    (_p_st_mk_proj : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj k_proj)
    (_p_st_mk_sort : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_sort k_sort)
    (_p_st_mk_fvar : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_fvar k_fvar)
    (_p_st_mk_lzero : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lzero k_lzero)
    (_p_walk_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (_p_st_gen_fix : XInfixAt ConLecheX86.Text.Version14.fn.st_gen_fix k_gf)
    (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) {dm : Nat} (_hdm : dm < 2 ^ 32),
    ConLecheX86.F2.Prove.F11.Rapp.RappCallees (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) dm

def StmtRfvClosedPlaced : Prop :=
  ∀ [XHost] {k : Nat} (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_replace_fvars k)
    {k_app k_lam k_pi k_let k_proj k_sort k_const k_fvar k_lzero k_gf k_appn k_wrap : Nat}
    (_p_st_mk_app : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app k_app)
    (_p_st_mk_lam : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam k_lam)
    (_p_st_mk_pi : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi k_pi)
    (_p_st_mk_let : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let k_let)
    (_p_st_mk_proj : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj k_proj)
    (_p_st_mk_sort : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_sort k_sort)
    (_p_st_mk_const : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_const k_const)
    (_p_st_mk_fvar : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_fvar k_fvar)
    (_p_st_mk_lzero : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lzero k_lzero)
    (_p_st_gen_fix : XInfixAt ConLecheX86.Text.Version14.fn.st_gen_fix k_gf)
    (_p_mk_app_n : XInfixAt ConLecheX86.Text.Version14.fn.mk_app_n k_appn)
    (_p_walk_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) (dg : Nat)
    (_hdg64 : dg + 32 < 2 ^ 64) (_hdg32 : dg + 32 < 2 ^ 32) (dd : Nat),
    (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) (dg + 32) dd).Meets
      (dd + 32) (Kraken.Labels.label! "ib_replace_fvars")

/-! ## The three theorems -/

end ConLecheX86.F2.Compose.Closed.NestCrestK
