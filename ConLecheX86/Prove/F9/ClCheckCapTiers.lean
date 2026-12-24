import ConLecheX86.Prove.F9.ClCheckCap
import ConLecheX86.Prove.Cap.TiersSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open Std.ExtHashMap (sep_mono)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F0.Layout (cellsAt)
open ConLecheX86.Prove.Cap (Args reads inWords)

namespace ConLecheX86.Prove.F9.ClCheckCap

/-! ## 1. A contract whose ghost the entry memory holds -/

section ExG

variable {α β γ : Type}

/-- **`c` with its ghost held by the pre**: at the ghost `y`, the pre is `c`'s pre at `f y w` for some witness
`w` with `Φ y w` and `c`'s `args`, beside a rest `G y w t`; the post is `c`'s post at the same `w` with `c`'s
`res`, beside the same rest; the ends are `c`'s at some `w`; the access facts are `c`'s at every `w`. -/
def exG (c : Contract α) (f : γ → β → α) (Φ : γ → β → Prop) (G : γ → β → MachineData → SepProp) :
    Contract γ where
  pre y t := ∃∗ w : β, ⌜Φ y w ∧ c.args (f y w) t⌝ ∗ (c.pre (f y w) t ∗ G y w t)
  post y t s := ∃∗ w : β, ⌜Φ y w ∧ c.res (f y w) t s⌝ ∗ (c.post (f y w) t s ∗ G y w t)
  ends y t a s := ∃ w, Φ y w ∧ c.ends (f y w) t a s
  acc y t := ∀ w, Φ y w → c.acc (f y w) t

end ExG

/-! ## 2. The eight words in the view -/

structure TierI (I : Iface) where
  /-- The eight words' values: `S_SMALL`, `S_ARENA_TOP`, `S_ARENA_END` and the five others. -/
  tw : BitVec 64 → BitVec 64 → I.P.St → I.G → Args
  /-- The view without the eight words. -/
  VT : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  /-- The view holds the eight words. -/
  v_tier : ∀ S B σ g, I.V S B σ g = ((reads S (tw S B σ g) ∗ cellsAt S (inWords (tw S B σ g))) ∗ VT S B σ g)
  t_args : ∀ S B σ g, I.V S B σ g ⊢
    ⌜(tw S B σ g).small < 2 ^ 64 ∧ (tw S B σ g).P ≤ (tw S B σ g).A ∧
      (tw S B σ g).A ≤ ConLecheX86.Model.Layout.C_ARENA_WORDS⌝ ∗ I.V S B σ g

variable [XHost] (I : Iface) (TI : TierI I) (Bf lof : CallArgs → BitVec 64)

/-- `FrontOut`'s pure part at the witness `q`. -/
def frontPure (b pb : ByteArray) (S B lo : BitVec 64) (q : FrontGhost I) : Prop :=
  I.P.front b pb = .ok (q.σ0, q.rs) ∧ DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧ RecsV I q.d q.os q.rs q.σ0 ∧
    (∀ r ∈ q.rs, I.Live q.σ0 q.g0 r) ∧ I.LoOK q.g0 lo ∧ AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length)

end ConLecheX86.Prove.F9.ClCheckCap
