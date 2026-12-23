import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Supply.Abs
import ConLecheX86.F2.Prove.Walk.GoMeets
import ConLecheX86.F2.Prove.Walk.Inst1Text
import ConLecheX86.F2.Prove.Walk.RangeText
import ConLecheX86.F2.Prove.F5.InstListText
import ConLecheX86.F2.Compose.Bridge.RangeKnotW
import ConLecheX86.F2.Compose.Bridge.InstListIKnot
import ConLecheX86.F2.Compose.Bridge.Inst1MKnot
import ConLecheX86.F2.Prove.View.SFitM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Supply.StepWalk

variable [XHost]

theorem calleesM_wk {ka kl kp kb ke kj kw : Nat}
    (hka : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw) (i0 : StoreTImg) (st0 : Store) :
    ConLecheX86.F2.Prove.Walk.CalleesM (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA i0 st0) 0 :=
  have cal := ConLecheX86.F2.Compose.Supply.Abs.callees i0 st0 hka hkl hkp hkb hke hkj hkw
  { app := cal.app
    appSwk := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 hka
    appNew := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 hka
    lam := cal.lam, pi := cal.pi, keep := cal.keep, bvar := cal.bvar, letE := cal.letE, proj := cal.proj,
    wrap := cal.wrap, decl := cal.decl, dm_lt := Nat.two_pow_pos 64 }

theorem walks_of_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k)
    {W : ConLecheX86.Prove.Store.Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.CalleesM W dm) :
    ∀ dd', (ConLecheX86.F2.Prove.Walk.goMC W dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m") ∧
      (ConLecheX86.F2.Prove.Walk.goMC W dm false dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p") :=
  let ⟨_, _, hkm, hkp⟩ := ConLecheX86.F2.Prove.Walk.go_infix hk
  ConLecheX86.F2.Prove.Walk.go_meets cal hkm hkp

theorem rangeM_wk {k ka kl kp kb ke kj kw : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k)
    (hka : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw) (i0 : StoreTImg) (st0 : Store)
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA i0 st0) g) 0 dd).Meets
      dd
      (Kraken.Labels.label! "inst_rev_range_m") :=
  have cal := calleesM_wk hka hkl hkp hkb hke hkj hkw i0 st0
  ConLecheX86.F2.Prove.Walk.Range.rangeM_meets_text hk cal (walks_of_text hk cal) g dd

theorem inst1M_wk {k ka kl kp kb ke kj kw : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k)
    (hka : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw) (i0 : StoreTImg) (st0 : Store)
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA i0 st0) g) 0 dd).Meets
      dd
      (Kraken.Labels.label! "inst1_m") :=
  have cal := calleesM_wk hka hkl hkp hkb hke hkj hkw i0 st0
  ConLecheX86.F2.Prove.Walk.Inst1M.inst1M_meets_text hk cal (walks_of_text hk cal) g dd

theorem instList_wk {kil k ka kl kp kb ke kj kw : Nat} (hkil : XInfixAt ConLecheX86.Text.F2.fn.inst_list kil)
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k)
    (hka : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw) (i0 : StoreTImg) (st0 : Store)
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA i0 st0) g) 0 dd).Meets
      dd
      (Kraken.Labels.label! "inst_list") :=
  have cal := calleesM_wk hka hkl hkp hkb hke hkj hkw i0 st0
  ConLecheX86.F2.Prove.F5.InstList.inst_list_meets_text hkil hk cal (walks_of_text hk cal) g dd

omit [XHost] in
theorem dm0_slack : 48 + 0 ≤ ConLecheX86.Prove.F7.cStackSlack := by
  unfold ConLecheX86.Prove.F7.cStackSlack; omega

end ConLecheX86.F2.Compose.Supply.StepWalk
