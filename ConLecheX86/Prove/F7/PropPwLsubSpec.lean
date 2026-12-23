import ConLecheX86.Prove.F7.KCallF
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.F7.G7aSpec
import ConLecheX86.Prove.F7.G7aCode

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F7.PropPw

open ConLecheX86.Prove.F7

structure LsubA where
  h : Handle
  c : Handle
  us : Handle
  vs : List Handle
  u : Handle
  ci : CInfoH

/-- Its registers and the store facts at the call: `h` and `u` zero-extended u32 handles; `h` a const node of name
`c` (a name node) and level list `us` (an L_LIST holding `vs`); `u` and every level of `vs` decode. -/
def LsubA.regs (σ : RState) (x : LsubA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.h ∧ t.regs.rsi.toBitVec.toNat = x.u ∧ x.h < 2 ^ 32 ∧ x.u < 2 ^ 32 ∧
    σ.store.viewE? x.h = some (.const x.c x.us) ∧ (∃ v, σ.store.node? x.c = some (.n v)) ∧
    σ.store.viewLs? x.us = some x.vs ∧ (σ.store.decodeL x.u).isSome ∧ ∀ v ∈ x.vs, (σ.store.decodeL v).isSome

/-- The view fact: the view finds `c` as `ci` at the call's state, with as many level parameters as `vs` has
levels. -/
def LsubA.xf (x : LsubA) (fe : EnvV) (σ : RState) : Prop :=
  fe.findV σ.store x.c = some x.ci ∧ x.ci.cv.lps.length = x.vs.length

section Contract

variable [XHost] (W : KView)

end Contract

end ConLecheX86.Prove.F7.PropPw
