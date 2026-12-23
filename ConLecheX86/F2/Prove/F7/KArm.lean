import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.KArm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **An arm `(a, b, d) → Bool` at rank `n`** over the model function `f eager k fe d a b`, with `k = K fe n e`. -/
abbrev armC (f : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool) (n : Nat) : Contract (KArgs V HHD) :=
  rmC V ConLecheX86.Prove.F7.sigHHDB (fun x fe e => f e (K fe n e) fe x.d x.a x.b) n

macro_rules
  | `(tactic| xcallK $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- The ghost of a callee called from inside a function in the knot form: the caller's `S`, `B`, view, tower and
stack area, the state `σ` and its image `xi` at the call, the fuel `φ`, the callee's arguments `a`. -/
abbrev KArgs.next {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

/-! ## Callees off the knot cycle that the arms share -/

def lvlEquivC (n : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.UV) :=
  rmC V { regs := ConLecheX86.Prove.F7.UV.regs, res := ConLecheX86.Prove.F7.resOB, need := 48 } (fun x _ _ => isEquivLHF2 x.u x.v) n

def LZeroSlot (V : KView) : Prop :=
  ∀ fe st img hs, StoreImgOK2 st img → V.hOK fe st hs →
    hs.length = 4096 ∧ st.index[Node.l .zero]? = some (hs.getD 66 0#32).toNat

omit [XHost] in
theorem LZeroSlot.of_hOK {V : KView}
    (h : ∀ fe st hs, V.hOK fe st hs → hs.length = 4096 ∧ st.index[Node.l .zero]? = some (hs.getD 66 0#32).toNat) :
    LZeroSlot V :=
  fun fe st _ hs _ hh => h fe st hs hh

end ConLecheX86.F2.Prove.F7
