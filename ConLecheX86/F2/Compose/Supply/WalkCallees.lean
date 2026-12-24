import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.Abs
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Store.MkApp2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Supply.StepWalk

variable [XHost]

theorem calleesM_wk [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {ka kl kp kb ke kj kw : Nat}
    (hka : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app ka)
    (hkl : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kl)
    (hkp : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kp)
    (hkb : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kb)
    (hke : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let ke)
    (hkj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kj)
    (hkw : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kw) (i0 : StoreTImg) (st0 : Store) :
    ConLecheX86.F2.Prove.Walk.CalleesM (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA i0 st0) 16 :=
  have cal := ConLecheX86.F2.Compose.Supply.Abs.callees i0 st0 hka hkl hkp hkb hke hkj hkw
  { app := cal.app
    appSwk := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 hka
    appNew := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 hka
    lam := cal.lam, pi := cal.pi, keep := cal.keep, bvar := cal.bvar.mono_room (by decide) (by decide),
    letE := cal.letE.mono_room (by decide) (by decide), proj := cal.proj.mono_room (by decide) (by decide),
    wrap := cal.wrap, zero := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.out, wk := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.keep, deep := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.deep, spine := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.spine, was := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.was, back := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.back, decl := cal.decl, dm_lt := by decide, dm_ge := Nat.le_refl _ }

end ConLecheX86.F2.Compose.Supply.StepWalk
