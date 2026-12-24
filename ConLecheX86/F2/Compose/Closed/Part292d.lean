import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoText
import ConLecheX86.F2.Prove.Walk.GoMeets
import ConLecheX86.F2.Prove.Walk.Inst1Text
import ConLecheX86.F2.Prove.Walk.Inst1N
import ConLecheX86.F2.Prove.Walk.GoNBase
import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86.F2.Prove.Walk.LiftGoMeets
import ConLecheX86.F2.Prove.Walk.AbsCode
import ConLecheX86.F2.Prove.Walk.AbsGoMeets
import ConLecheX86.F2.Prove.F5.InstLiftC
import ConLecheX86.F2.Prove.F5.InstLiftGoMeets
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Walk.AbsCodeText
import ConLecheX86.F2.Prove.Walk.LiftCodeText
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

namespace ConLecheX86.F2.Compose.Closed.Part292d

open Kraken.X64.Parser X86WP
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

variable [XHost]

section Callees

variable (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) {dm : Nat}
variable {ka kl kp kb kle kpr kw : Nat}

theorem callees_of_places [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hkle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hkpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw)
    (hdm : dm < 2 ^ 32) :
    ConLecheX86.F2.Prove.Walk.Callees
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT
        (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) dm :=
  ConLecheX86.F2.Compose.Bridge.walkCallees_wk i0 st0
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hka)
    (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hkl)
    (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hkp)
    (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hkb)
    (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hkle)
    (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hkpr)
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hkw) hdm

theorem calleesM_of_places [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hkle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hkpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw)
    (hdm : 16 ≤ dm ∧ dm < 2 ^ 32) :
    ConLecheX86.F2.Prove.Walk.CalleesM
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT
        (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) dm :=
  have cal := callees_of_places i0 st0 hka hkl hkp hkb hkle hkpr hkw hdm.2
  { app := cal.app
    appSwk := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 hka
    appNew := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 hka
    lam := cal.lam
    pi := cal.pi
    keep := cal.keep
    bvar := cal.bvar
    letE := cal.letE
    proj := cal.proj
    wrap := cal.wrap
    zero := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.out
    wk := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.keep
    deep := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.deep
    spine := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.spine
    was := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.was
    back := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.back
    decl := cal.decl
    dm_lt := cal.dm_lt
    dm_ge := hdm.1 }

end Callees

section Bundlefree

/-- `TT i0 st0` is the view `walkCallees_wk` concludes at. -/
abbrev TT (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) :
    ConLecheX86.Prove.Store.Tables2 :=
  ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT
    (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0

/-- **`inst1_m`** with NO callee bundle: the memo walks' record comes from `calleesM_of_places`. -/
theorem inst1_m_closed_wk [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store)
    {dm ka kl kp kb kle kpr kw k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k)
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hkle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hkpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw)
    (hdm : 16 ≤ dm ∧ dm < 2 ^ 32) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT (TT i0 st0) g) dm dd).Meets dd (Kraken.Labels.label! "inst1_m") :=
  have calM := calleesM_of_places i0 st0 hka hkl hkp hkb hkle hkpr hkw hdm
  let ⟨_, _, hkm, hkp'⟩ := ConLecheX86.F2.Prove.Walk.go_infix hk
  ConLecheX86.F2.Prove.Walk.Inst1M.inst1M_meets_text hk calM
    (ConLecheX86.F2.Prove.Walk.go_meets calM hkm hkp') g dd

end Bundlefree
end ConLecheX86.F2.Compose.Closed.Part292d
