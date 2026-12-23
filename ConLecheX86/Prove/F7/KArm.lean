import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7

/-- The signature of an arm `(rdi a, rsi b, rdx d) → eax 0/1`. -/
abbrev sigHHDB : KSig HHD Bool := { regs := HHD.regs, res := resB }

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **An arm `(a, b, d) → Bool` at rank `n`** over the model function `f eager k fe d a b`, with `k = K fe n e`. -/
abbrev armC (f : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool) (n : Nat) : Contract (KArgs V HHD) :=
  rmC V sigHHDB (fun x fe e => f e (K fe n e) fe x.d x.a x.b) n

/-- `xcallK hc with y (frame := f)`: a call to a function in the knot form (`wpS_callK`), the ghost `y`, the frame
hole `?f`; the goals left are `wpS_callK`'s, named by its hypotheses. -/
syntax "xcallK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallK $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- The ghost of a callee called from inside a function in the knot form: the caller's `S`, `B`, view, tower and
stack area, the state `σ` and its image `xi` at the call, the fuel `φ`, the callee's arguments `a`. -/
abbrev KArgs.next {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

/-! ## Callees off the knot cycle that the arms share -/

/-- `lvl_equiv(rdi u, rsi v)`: two level handles. -/
structure UV where
  u : Handle
  v : Handle

def UV.regs (σ : RState) (x : UV) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.u ∧ t.regs.rsi.toBitVec.toNat = x.v ∧
    (σ.store.decodeL x.u).isSome ∧ (σ.store.decodeL x.v).isSome ∧ x.u < 2 ^ 32 ∧ x.v < 2 ^ 32

/-- An `Option Bool` answer in `rax`: 0 / 1 for `some false` / `some true`, 2 for `none`. -/
def obCode : Option Bool → Nat
  | some b => b.toNat
  | none => 2

def resOB (v : Option Bool) (_ : RState) (s : MachineData) : Prop := s.regs.rax.toBitVec.toNat = obCode v

def lvlEquivC (n : Nat) : Contract (KArgs V UV) :=
  rmC V { regs := UV.regs, res := resOB, need := 48 } (fun x _ _ => isEquivLH x.u x.v) n

def LZeroSlot (V : KView) : Prop :=
  ∀ fe st img hs, StoreImgOK st img → V.hOK fe st hs →
    hs.length = 4096 ∧ st.index[Node.l .zero]? = some (hs.getD 66 0#32).toNat

omit [XHost] in
theorem LZeroSlot.of_hOK {V : KView}
    (h : ∀ fe st hs, V.hOK fe st hs → hs.length = 4096 ∧ st.index[Node.l .zero]? = some (hs.getD 66 0#32).toNat) :
    LZeroSlot V :=
  fun fe st _ hs _ hh => h fe st hs hh

end ConLecheX86.Prove.F7
