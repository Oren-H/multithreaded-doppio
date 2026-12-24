import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F5.InstLiftTwo
import ConLecheX86.F2.Prove.F5.InstLiftBGoMeets
import ConLecheX86.F2.Prove.Walk.TwoWaysAt
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Prove.Walk.GoNBase
import ConLecheX86.F2.Prove.Walk.LiftGoMeets
import ConLecheX86.F2.Prove.Walk.AbsGoMeets
import ConLecheX86.Prove.F5.InstList
import ConLecheX86.F2.Prove.F5.InstListModel
import ConLecheX86.F2.Prove.F5.InstLiftGoMeets
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Prove.Walk.Inst1Text
import ConLecheX86.F2.Prove.Walk.LiftCodeText
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

namespace ConLecheX86.F2.Compose.F5Walk

open_if_ns ConLecheX86.Compose
set_option maxRecDepth 8192
open Kraken.X64.Parser X86WP X86WP.Mech
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

theorem tie_lift_loose :
    ConLecheX86.Text.Version37.fn.lift_loose = ConLecheX86.Text.Version37.fn.lift_loose := rfl

theorem tie_abs_range : ConLecheX86.F2.Prove.Walk.AbsCode.code = ConLecheX86.Text.Version37.fn.abs_range := rfl

theorem tie_inst_lift :
    ConLecheX86.Text.Version37.fn.inst_lift = ConLecheX86.Text.Version37.fn.inst_lift := rfl

variable [XHost]

/-- **`lift_loose`** in the form that keeps the other kinds' places at every stamp (`liftLooseKC`): what the walk of
`inst_lift`, whose own stamp is older than the generation, asks of it. -/
theorem liftLoose_of_calleesK {T : Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.Callees T dm) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.lift_loose k) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC T dm dd).Meets (dd + 16)
      (Kraken.Labels.label! "lift_loose") :=
  ConLecheX86.F2.Prove.Walk.LiftGo.liftLooseK_meets
    (by rw [ConLecheX86.F2.Prove.Walk.LiftCode.code_eq_text, ← tie_lift_loose]; exact hk)
    T dm dd cal.keep cal.decl cal.app cal.lam cal.pi cal.bvar cal.letE cal.proj cal.wrap

theorem abs1_of_callees [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {T : Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.Callees T dm) (hdm : 32 ≤ dm)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.abs_range k) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.walkAbs1C T dm dd).Meets (dd + 32) (Kraken.Labels.label! "abs1") :=
  let ⟨_, hkn⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.gn
  let ⟨_, hkh⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.gnh
  ConLecheX86.F2.Prove.Walk.AbsGo.abs1_meets (tie_abs_range ▸ hk) hkn hkh
    T dm dd hdm cal.keep cal.decl cal.app cal.lam cal.pi cal.bvar cal.letE cal.proj cal.wrap
    ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok

theorem instLift_of_callees [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {T : Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.Callees T dm) {k kl : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_lift k)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.lift_loose kl) (h32 : 32 ≤ dm) (dd : Nat) :
    (ConLecheX86.F2.Prove.F5.InstLift.instLiftC T dm dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift") := by
  have hdm : dm < 2 ^ 64 := cal.dm_lt
  have loose := fun dd' => liftLoose_of_calleesK cal hkl dd'
  have app := cal.app.mono_room (Nat.zero_le _) hdm
  have lam := cal.lam.mono_room (Nat.zero_le _) hdm
  have pi := cal.pi.mono_room (Nat.zero_le _) hdm
  obtain ⟨_, hw⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.walksB
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hp⟩ := ConLecheX86.F2.Prove.Walk.WalksBCode.placed hw
  have old := fun dd' => ConLecheX86.F2.Prove.F5.InstLiftB.Go.inst_lift_meets hp.lift cal.keep cal.decl loose app lam pi cal.bvar cal.letE cal.proj cal.wrap dd'
  exact ConLecheX86.F2.Prove.F5.InstLiftTwo.inst_lift_two (ConLecheX86.F2.Prove.Walk.test_infix rfl hk)
    (ConLecheX86.F2.Prove.F5.InstLift.Go.inst_lift_meets (by rw [← tie_inst_lift]; exact hk) cal.keep cal.decl loose app lam pi cal.bvar cal.letE cal.proj
      ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok h32 (fun dd' => ConLecheX86.F2.Prove.F5.InstLiftTwo.instLiftC_of_b (old dd')) dd)
    (old dd)

example {code ro : Program} {V : ConLecheX86.F2.Compose.Views} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    (B : ConLecheX86.F2.Compose.AllF8 code ro V)
    (i0 : StoreTImg) (st0 : ConLecheX86.Model.Store) {dm : Nat} (hdm : dm < 2 ^ 32) (h32 : 32 ≤ dm)
    {k_app k_lam k_pi k_bvar k_let k_proj k_wrap k_il k_ll : Nat}
    (h_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (h_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (h_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (h_bvar : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bvar)
    (h_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (h_proj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj)
    (h_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (h_il : XInfixAt ConLecheX86.Text.Version37.fn.inst_lift k_il)
    (h_ll : XInfixAt ConLecheX86.Text.Version37.fn.lift_loose k_ll) :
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
  fun dd => instLift_of_callees cal h_il h_ll h32 dd

end ConLecheX86.F2.Compose.F5Walk
