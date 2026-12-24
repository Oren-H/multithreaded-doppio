import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Prove.F5.InstListText
import ConLecheX86.F2.Prove.Walk.Inst1Text
import ConLecheX86.F2.Compose.Supply.WalkCallees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Supply.StepWalk

variable [XHost]

theorem walks_of_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k)
    {W : ConLecheX86.Prove.Store.Tables2} {dm : Nat} (cal : ConLecheX86.F2.Prove.Walk.CalleesM W dm) :
    ∀ dd', (ConLecheX86.F2.Prove.Walk.goMC W dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m") ∧
      (ConLecheX86.F2.Prove.Walk.GoP.goPC W dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p") :=
  let ⟨_, _, hkm, hkp⟩ := ConLecheX86.F2.Prove.Walk.go_infix hk
  ConLecheX86.F2.Prove.Walk.go_meets cal hkm hkp

theorem rangeM_wk [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k ka kl kp kb ke kj kw : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k)
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw) (i0 : StoreTImg) (st0 : Store)
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA i0 st0) g) 16 dd).Meets
      dd
      (Kraken.Labels.label! "inst_rev_range_m") :=
  have cal := calleesM_wk hka hkl hkp hkb hke hkj hkw i0 st0
  ConLecheX86.F2.Prove.Walk.Range.rangeM_meets_text hk cal (walks_of_text hk cal) g dd

/-- **`inst_rev_range_c` at the bridges' view, closed**: `Wn.rangeShC` at the memo view `imT (viewA i0 st0) g`, relative only to the callees' placements. -/
theorem rangeShM_wk [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k ka kl kp kb ke kj kw : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k)
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw) (i0 : StoreTImg) (st0 : Store)
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Wn.rangeShC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA i0 st0) g) 16 dd).Meets
      dd
      (Kraken.Labels.label! "inst_rev_range_c") :=
  ConLecheX86.F2.Prove.Walk.Range.rangeSh_meets_text hk (calleesM_wk hka hkl hkp hkb hke hkj hkw i0 st0) g dd

theorem inst1M_wk [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k ka kl kp kb ke kj kw : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k)
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw) (i0 : StoreTImg) (st0 : Store)
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Inst1M.inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA i0 st0) g) 16 dd).Meets
      dd
      (Kraken.Labels.label! "inst1_m") :=
  have cal := calleesM_wk hka hkl hkp hkb hke hkj hkw i0 st0
  ConLecheX86.F2.Prove.Walk.Inst1M.inst1M_meets_text hk cal (walks_of_text hk cal) g dd

theorem instList_wk [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {kil k ka kl kp kb ke kj kw : Nat} (hkil : XInfixAt ConLecheX86.Text.F2.fn.inst_list kil)
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k)
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw) (i0 : StoreTImg) (st0 : Store)
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA i0 st0) g) 16 dd).Meets
      dd
      (Kraken.Labels.label! "inst_list") :=
  have cal := calleesM_wk hka hkl hkp hkb hke hkj hkw i0 st0
  ConLecheX86.F2.Prove.F5.InstList.inst_list_meets_text hkil hk cal (walks_of_text hk cal) g dd

end ConLecheX86.F2.Compose.Supply.StepWalk
