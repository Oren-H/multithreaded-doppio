import ConLecheX86.F2.Prove.Head.Cuts
import ConLecheX86.F2.Prove.F7.KCallF

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig LiveE resH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

structure LvArg where
  t : Handle
  L : Handle

/-- What `wm_lv` is given. -/
def lvWf (a : LvArg) (fe : EnvV) (σ : RState) : Prop := ∃ T T', σ.store.decodeE a.t = some T ∧ a.L ≠ 0 ∧ LvS fe σ.store a.L T T'

/-- **`wm_lv(rdi = t, rsi = L)`**: `lv fe t L`, a node; `fe` the environment at the call. -/
def lvC [XHost] (V : KView) (lv : EnvV → Handle → Handle → RM Handle) (n : Nat) : Contract (KArgs V LvArg) :=
  rmCF V { regs := fun _ a t => t.regs.rdi.toBitVec.toNat = a.t ∧ t.regs.rsi.toBitVec.toNat = a.L, res := resH, need := 48 } (fun _ _ => True) lvWf
    (fun a fe _ => lv fe a.t a.L) n

end ConLecheX86.F2.Prove.Head
