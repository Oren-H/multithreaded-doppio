import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Prove.Walk.GoMeets
import ConLecheX86.F2.Prove.Walk.GoText
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Compose.Supply.Part117
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Compose.Bridge.OpenPisI
import ConLecheX86.F2.Compose.Bridge.DropVars
import ConLecheX86.F2.Compose.Bridge.WkGen
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.Wk
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G0.OpenCallees
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.InstListModel
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.F2.Prove.Kept.CtTyPut
import ConLecheX86.F2.Prove.Kept.CtValPut
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.FreshStep
import ConLecheX86.F2.Prove.Kept.FreshUse
import ConLecheX86.F2.Prove.Kept.LeqvGet
import ConLecheX86.F2.Prove.Kept.LeqvPut
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.PmPutWrite
import ConLecheX86.F2.Prove.Kept.PutClosed
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.ResWalkLemmas
import ConLecheX86.F2.Prove.Kept.ResWalkMeets
import ConLecheX86.F2.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.TypePutC
import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.TypePutJ
import ConLecheX86.F2.Prove.Kept.WcoreGet
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BinLemmas
import ConLecheX86.F2.Prove.Store.BinRet
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenChunkMk2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.GenFixCode2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.GenVar2
import ConLecheX86.F2.Prove.Store.GenVarCode2
import ConLecheX86.F2.Prove.Store.GenVarLemmas2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakerTail2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkLListCode2
import ConLecheX86.F2.Prove.Store.MkLListLemmas2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkLamCode
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkPiCode
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.Store.TabsZero
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Prove.Walk.GoMCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.GoPBase
import ConLecheX86.F2.Prove.Walk.GoPBin
import ConLecheX86.F2.Prove.Walk.GoPEntry
import ConLecheX86.F2.Prove.Walk.GoPLemmas
import ConLecheX86.F2.Prove.Walk.GoPLet
import ConLecheX86.F2.Prove.Walk.GoPProj
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86.F2.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.RangeText
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.Part117
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Link
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
open ConLecheX86.Compose.Bridge
open_if_ns ConLecheX86.F2.Compose.Bridge

section Fields

variable [XHost]

variable
  (f_st_mk_app : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k →
    ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
  (f_st_mk_lam : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k →
    ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
  (f_st_mk_pi : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k →
    ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
  (f_st_mk_bvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k →
    ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
  (f_st_mk_let : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k →
    ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
  (f_st_mk_proj : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k →
    ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
  (f_walk_wrap : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k →
    ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
  (f_inst_list : ∀ {T : Tables2} {dm : Nat} {k k' : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.inst_list k →
    XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k' →
    ConLecheX86.F2.Prove.Walk.CalleesM T dm →
    (∀ dd', (ConLecheX86.F2.Prove.Walk.goMC T dm true dd').Meets dd'
        (Kraken.Labels.label! "inst_rev_go_m") ∧
      (ConLecheX86.F2.Prove.Walk.GoP.goPC T dm dd').Meets dd'
        (Kraken.Labels.label! "inst_rev_go_p")) →
    ∀ (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat), (F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT T g) dm dd).Meets dd
      (Kraken.Labels.label! "inst_list"))
  (f_st_mk_fvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k →
    ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
  (H_ilwe : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2), T.V = ConLecheX86.F2.Prove.View.wholeKView L →
    ∀ (fe : EnvV) (σ0 : RState) (x0 : ConLecheX86.F2.Prove.F7.KImg T.V) (φ0 : Nat) (lim : BitVec 64) {nw dm : Nat},
    16 ≤ nw → 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack →
    (∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.wholeKView L)) (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.wholeKView L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) →
    (∀ (st0 : Store) (i0 : ConLecheX86.Prove.Store.StoreTImg) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat),
      (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.freshT
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) dm dd).Meets dd
        (Kraken.Labels.label! "inst_list")) →
    (@ConLecheX86.F2.Prove.F11.G0.instListWC _ RState T.I
      (ConLecheX86.F2.Compose.Bridge.WkE T fe σ0 x0 φ0 lim nw)).Meets 0 (Kraken.Labels.label! "inst_list"))

include f_st_mk_app f_st_mk_lam f_st_mk_pi f_st_mk_bvar f_st_mk_let f_st_mk_proj f_walk_wrap f_inst_list in
theorem instList_dw_f [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    {k_il k_rm k_app k_lam k_pi k_bv k_let k_pj k_ww : Nat}
    (h_il : XInfixAt ConLecheX86.Text.F2.fn.inst_list k_il)
    (h_rm : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_rm)
    (h_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (h_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (h_bv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bv)
    (h_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (h_pj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_pj)
    (h_ww : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww)
    {dm : Nat} (hdm : 16 ≤ dm ∧ dm < 2 ^ 32) (st0 : Store) (i0 : StoreTImg) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.freshT
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) dm dd).Meets dd
      (Kraken.Labels.label! "inst_list") := by
  have cal := ConLecheX86.F2.Compose.Bridge.walkCallees_wk i0 st0 (f_st_mk_app h_app) (f_st_mk_lam h_lam)
    (f_st_mk_pi h_pi) (f_st_mk_bvar h_bv) (f_st_mk_let h_let) (f_st_mk_proj h_pj) (f_walk_wrap h_ww) hdm.2
  have calM : ConLecheX86.F2.Prove.Walk.CalleesM (ConLecheX86.F2.Compose.Bridge.freshT
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) dm :=
    { app := cal.app
      appSwk := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 h_app
      appNew := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 h_app
      lam := cal.lam, pi := cal.pi,
      keep := cal.keep, bvar := cal.bvar, letE := cal.letE, proj := cal.proj, wrap := cal.wrap, decl := cal.decl,
      zero := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.out, wk := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.keep, deep := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.deep, spine := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.spine, was := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.was, back := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.back,
      dm_lt := cal.dm_lt, dm_ge := hdm.1 }
  obtain ⟨_, _, hkm, hkp⟩ := ConLecheX86.F2.Prove.Walk.go_infix h_rm
  exact f_inst_list h_il h_rm calM (ConLecheX86.F2.Prove.Walk.go_meets calM hkm hkp) g dd

end Fields

end ConLecheX86.F2.Compose.Supply.Part117
