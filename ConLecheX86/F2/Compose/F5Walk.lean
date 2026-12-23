import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Prove.F5.InstListText
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoText
import ConLecheX86.F2.Prove.Walk.GoMeets
import ConLecheX86.F2.Prove.Walk.Inst1Text
import ConLecheX86.F2.Prove.Walk.Inst1N
import ConLecheX86.F2.Prove.Walk.GoNBase
import ConLecheX86.F2.Prove.Walk.LiftGoMeets
import ConLecheX86.F2.Prove.Walk.AbsGoMeets
import ConLecheX86.F2.Prove.F5.InstLiftC
import ConLecheX86.F2.Prove.F5.InstLiftGoMeets

open Kraken.X64

namespace ConLecheX86.F2.Compose.F5Walk
open_if_ns ConLecheX86.Compose

set_option maxRecDepth 8192

open Kraken.X64.Parser X86WP X86WP.Mech
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

theorem tie_lift_loose :
    ConLecheX86.Text.Version14.fn.lift_loose = ConLecheX86.Text.Version14.fn.lift_loose := rfl
theorem tie_abs_range : ConLecheX86.F2.Prove.Walk.AbsCode.code = ConLecheX86.Text.Version14.fn.abs_range := rfl
theorem tie_inst_rev_m :
    ConLecheX86.Text.Version14.fn.inst_rev_m = ConLecheX86.Text.Version14.fn.inst_rev_m := rfl
theorem tie_inst_lift :
    ConLecheX86.Text.Version14.fn.inst_lift = ConLecheX86.Text.Version14.fn.inst_lift := rfl

variable [XHost]

/-! ## The walks' callee record out of the callees' fields -/

theorem walkCallees_of_fields {code ro : Program} {V : ConLecheX86.F2.Compose.Views}
    [ConLecheX86.Compose.HostOf code ro] (B : ConLecheX86.F2.Compose.AllF8 code ro V)
    {T : Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart T)
    (Bp : ConLecheX86.F2.Compose.Bridge.B11.BvarPart T) (keep : TablesKeep2 T)
    (decl : ConLecheX86.F2.Prove.Walk.VDecl T) {dm : Nat} (hdm : dm < 2 ^ 32)
    {k_app k_lam k_pi k_bvar k_let k_proj k_wrap : Nat}
    (h_app : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app k_app)
    (h_lam : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi k_pi)
    (h_bvar : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar k_bvar)
    (h_let : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let k_let)
    (h_proj : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj k_proj)
    (h_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap) :
    ConLecheX86.F2.Prove.Walk.Callees T dm where
  app := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h_app
  lam := ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets h_lam
  pi := ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h_pi
  keep := keep
  bvar := ConLecheX86.F2.Compose.Bridge.B11.mkBVarVC_of_native Bp
    (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 h_bvar)
  letE := ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native G
    (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 h_let)
  proj := ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native G
    (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 h_proj)
  wrap := B.walk_wrap h_wrap
  decl := decl
  dm_lt := Nat.lt_of_lt_of_le hdm (Nat.pow_le_pow_right (by decide) (by decide))

theorem calleesM_of {T : Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.Callees T dm)
    (swk : ConLecheX86.F2.Prove.Store.MkApp.mkAppSwkC2.Meets 0 (Kraken.Labels.label! "st_mk_app_swk"))
    (new : ConLecheX86.F2.Prove.Store.MkApp.mkAppNewC2.Meets 0 (Kraken.Labels.label! "st_mk_app_new")) :
    ConLecheX86.F2.Prove.Walk.CalleesM T dm where
  app := cal.app
  appSwk := swk
  appNew := new
  lam := cal.lam
  pi := cal.pi
  keep := cal.keep
  bvar := cal.bvar
  letE := cal.letE
  proj := cal.proj
  wrap := cal.wrap
  decl := cal.decl
  dm_lt := cal.dm_lt

theorem liftLoose_of_callees {T : Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.Callees T dm) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.lift_loose k) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseC' T dm dd).Meets (dd + 16)
      (Kraken.Labels.label! "lift_loose") :=
  ConLecheX86.F2.Prove.Walk.LiftGo.liftLoose_meets
    (by rw [ConLecheX86.F2.Prove.Walk.LiftCode.code_eq_text, ← tie_lift_loose]; exact hk)
    T dm dd cal.keep cal.decl cal.app cal.lam cal.pi cal.bvar cal.letE cal.proj cal.wrap

/-- **`lift_loose`** in the form that keeps the other kinds' places at every stamp (`liftLooseKC`): what the walk of
`inst_lift`, whose own stamp is older than the generation, asks of it. -/
theorem liftLoose_of_calleesK {T : Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.Callees T dm) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.lift_loose k) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC T dm dd).Meets (dd + 16)
      (Kraken.Labels.label! "lift_loose") :=
  ConLecheX86.F2.Prove.Walk.LiftGo.liftLooseK_meets
    (by rw [ConLecheX86.F2.Prove.Walk.LiftCode.code_eq_text, ← tie_lift_loose]; exact hk)
    T dm dd cal.keep cal.decl cal.app cal.lam cal.pi cal.bvar cal.letE cal.proj cal.wrap

theorem absRange_of_callees {T : Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.Callees T dm) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.abs_range k) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.walkAbsRangeC T dm dd).Meets (dd + 16) (Kraken.Labels.label! "abs_range") :=
  ConLecheX86.F2.Prove.Walk.AbsGo.absRange_meets (tie_abs_range ▸ hk)
    T dm dd cal.keep cal.decl cal.app cal.lam cal.pi cal.bvar cal.letE cal.proj cal.wrap

theorem abs1_of_callees {T : Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.Callees T dm) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.abs_range k) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.walkAbs1C T dm dd).Meets (dd + 32) (Kraken.Labels.label! "abs1") :=
  ConLecheX86.F2.Prove.Walk.AbsGo.abs1_meets (tie_abs_range ▸ hk)
    T dm dd cal.keep cal.decl cal.app cal.lam cal.pi cal.bvar cal.letE cal.proj cal.wrap

theorem inst1M_of_callees {T : Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.CalleesM T dm) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT T g) dm dd).Meets dd
      (Kraken.Labels.label! "inst1_m") :=
  have hk4 : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k := tie_inst_rev_m ▸ hk
  let ⟨_, _, hkm, hkp⟩ := ConLecheX86.F2.Prove.Walk.go_infix hk4
  ConLecheX86.F2.Prove.Walk.Inst1M.inst1M_meets_text hk4 cal
    (ConLecheX86.F2.Prove.Walk.go_meets cal hkm hkp) g dd

theorem instLift_of_callees {T : Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.Callees T dm) {k kl : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_lift k)
    (hkl : XInfixAt ConLecheX86.Text.Version14.fn.lift_loose kl) (dd : Nat) :
    (ConLecheX86.F2.Prove.F5.InstLift.instLiftC T dm dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift") :=
  have hdm : dm < 2 ^ 64 := cal.dm_lt
  ConLecheX86.F2.Prove.F5.InstLift.Go.inst_lift_meets (by rw [← tie_inst_lift]; exact hk) cal.keep cal.decl
    (fun dd' => liftLoose_of_calleesK cal hkl dd')
    (cal.app.mono_room (Nat.zero_le _) hdm) (cal.lam.mono_room (Nat.zero_le _) hdm)
    (cal.pi.mono_room (Nat.zero_le _) hdm) cal.bvar cal.letE cal.proj cal.wrap dd

/-! ## The edges against the fields, at a general view and at the walks' own view -/

/-- edges `lift_loose → walk_wrap` and `lift_go → st_mk_app, st_mk_bvar, st_mk_lam, st_mk_let, st_mk_pi,
st_mk_proj`, against the makers' native theorems and `AllF8`'s field. -/
example {code ro : Program} {V : ConLecheX86.F2.Compose.Views} [ConLecheX86.Compose.HostOf code ro]
    (B : ConLecheX86.F2.Compose.AllF8 code ro V)
    {T : Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart T)
    (Bp : ConLecheX86.F2.Compose.Bridge.B11.BvarPart T) (keep : TablesKeep2 T)
    (decl : ConLecheX86.F2.Prove.Walk.VDecl T) {dm : Nat} (hdm : dm < 2 ^ 32)
    {k_app k_lam k_pi k_bvar k_let k_proj k_wrap k : Nat}
    (h_app : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app k_app)
    (h_lam : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi k_pi)
    (h_bvar : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar k_bvar)
    (h_let : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let k_let)
    (h_proj : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj k_proj)
    (h_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.lift_loose k) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseC' T dm dd).Meets (dd + 16)
      (Kraken.Labels.label! "lift_loose") :=
  liftLoose_of_callees
    (walkCallees_of_fields B G Bp keep decl hdm h_app h_lam h_pi h_bvar h_let h_proj h_wrap) hk dd

/-- edges `abs_range → walk_wrap`, `abs_go → the six makers`, `abs1 → abs_range`, `inst1_m → walk_wrap,
inst_rev_go_m`, at the walks' own view, from the FIELDS AND TEXTS ALONE. -/
example {code ro : Program} {V : ConLecheX86.F2.Compose.Views} [ConLecheX86.Compose.HostOf code ro]
    (B : ConLecheX86.F2.Compose.AllF8 code ro V)
    (i0 : StoreTImg) (st0 : ConLecheX86.Model.Store) {dm : Nat} (hdm : dm < 2 ^ 32)
    {k_app k_lam k_pi k_bvar k_let k_proj k_wrap k_ll k_abs k_ir : Nat}
    (h_app : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app k_app)
    (h_lam : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi k_pi)
    (h_bvar : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar k_bvar)
    (h_let : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let k_let)
    (h_proj : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj k_proj)
    (h_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (h_ll : XInfixAt ConLecheX86.Text.Version14.fn.lift_loose k_ll)
    (h_abs : XInfixAt ConLecheX86.Text.Version14.fn.abs_range k_abs)
    (h_ir : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k_ir) :
    let W := ConLecheX86.F2.Compose.Bridge.freshT
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0
    ∀ dd, (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseC' W dm dd).Meets (dd + 16)
        (Kraken.Labels.label! "lift_loose") ∧
      (ConLecheX86.F2.Prove.Walk.walkAbsRangeC W dm dd).Meets (dd + 16) (Kraken.Labels.label! "abs_range") ∧
      (ConLecheX86.F2.Prove.Walk.walkAbs1C W dm dd).Meets (dd + 32) (Kraken.Labels.label! "abs1") ∧
      ∀ g, (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT W g) dm dd).Meets dd
        (Kraken.Labels.label! "inst1_m") :=
  have cal := ConLecheX86.F2.Compose.Bridge.walkCallees_wk i0 st0
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h_app)
    (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets h_lam)
    (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h_pi)
    (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 h_bvar)
    (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 h_let)
    (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 h_proj) (B.walk_wrap h_wrap) hdm
  have calM := calleesM_of cal (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 h_app)
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 h_app)
  fun dd => ⟨liftLoose_of_callees cal h_ll dd, absRange_of_callees cal h_abs dd, abs1_of_callees cal h_abs dd,
    fun g => inst1M_of_callees calM h_ir g dd⟩

/-- edges `inst_lift → walk_wrap`, `inst_lift_go → lift_loose` and the six makers, at the walks' own view, from the
fields and texts alone. -/
example {code ro : Program} {V : ConLecheX86.F2.Compose.Views} [ConLecheX86.Compose.HostOf code ro]
    (B : ConLecheX86.F2.Compose.AllF8 code ro V)
    (i0 : StoreTImg) (st0 : ConLecheX86.Model.Store) {dm : Nat} (hdm : dm < 2 ^ 32)
    {k_app k_lam k_pi k_bvar k_let k_proj k_wrap k_il k_ll : Nat}
    (h_app : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app k_app)
    (h_lam : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi k_pi)
    (h_bvar : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar k_bvar)
    (h_let : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let k_let)
    (h_proj : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj k_proj)
    (h_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (h_il : XInfixAt ConLecheX86.Text.Version14.fn.inst_lift k_il)
    (h_ll : XInfixAt ConLecheX86.Text.Version14.fn.lift_loose k_ll) :
    let W := ConLecheX86.F2.Compose.Bridge.freshT
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0
    ∀ dd, (ConLecheX86.F2.Prove.F5.InstLift.instLiftC W dm dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift") :=
  have cal := ConLecheX86.F2.Compose.Bridge.walkCallees_wk i0 st0
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h_app)
    (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets h_lam)
    (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets h_pi)
    (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 h_bvar)
    (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 h_let)
    (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 h_proj) (B.walk_wrap h_wrap) hdm
  fun dd => instLift_of_callees cal h_il h_ll dd

end ConLecheX86.F2.Compose.F5Walk

/-! Axiom lists, guarded: a build of this module fails if any of these declarations gains an axiom. -/
