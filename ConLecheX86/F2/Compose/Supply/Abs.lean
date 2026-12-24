import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.AbsKnot
import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Prove.Walk.AbsGoMeets
import ConLecheX86.F2.Prove.Walk.AbsCode
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Walk.AbsCodeText
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Compose.Supply.Abs

variable [XHost]

omit [XHost] in
/-- The text of the field is the text of the proofs. -/
theorem code_eq_f2 : ConLecheX86.F2.Prove.Walk.AbsCode.code = ConLecheX86.Text.Version37.fn.abs_range :=
  ConLecheX86.F2.Prove.Walk.AbsCode.code_eq_text

theorem calleesAt [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {dm kap kla kpi kbv kle kpr kwr : Nat} (vi0 : StoreTImg) (st0 : Store)
    (hap : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) (hdm : dm < 2 ^ 32) :
    ConLecheX86.F2.Prove.Walk.Callees (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA vi0 st0) dm :=
  ConLecheX86.F2.Compose.Bridge.walkCallees_wk vi0 st0
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hap)
    (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hla)
    (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hpi)
    (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hbv)
    (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hle)
    (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hpr)
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hwr) hdm

theorem callees [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {kap kla kpi kbv kle kpr kwr : Nat} (vi0 : StoreTImg) (st0 : Store)
    (hap : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) :
    ConLecheX86.F2.Prove.Walk.Callees (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA vi0 st0) 0 :=
  calleesAt vi0 st0 hap hla hpi hbv hle hpr hwr (Nat.two_pow_pos 32)

theorem absRange_native [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.abs_range k)
    {kap kla kpi kbv kle kpr kwr : Nat}
    (hap : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) (st0 : Store) (vi0 : StoreTImg) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.walkAbsRangeC (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA vi0 st0) 32 dd).Meets
      (dd + 16) (Kraken.Labels.label! "abs_range") :=
  have hk' : XInfixAt ConLecheX86.F2.Prove.Walk.AbsCode.code k := code_eq_f2 ▸ hk
  have cal := calleesAt (dm := 32) vi0 st0 hap hla hpi hbv hle hpr hwr (by decide)
  let ⟨_, hkn⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.gn
  let ⟨_, hkh⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.gnh
  ConLecheX86.F2.Prove.Walk.AbsGo.absRange_meets hk' hkn hkh _ 32 dd (Nat.le_refl 32) cal.keep cal.decl cal.app cal.lam cal.pi cal.bvar
    cal.letE cal.proj cal.wrap ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok

omit [XHost] in
/-- The walk-depth bound at `dm = 32` that both bridges take. -/
theorem dm32_slack48 : 48 + 32 ≤ ConLecheX86.Prove.F7.cStackSlack := by
  unfold ConLecheX86.Prove.F7.cStackSlack; lia

end ConLecheX86.F2.Compose.Supply.Abs
