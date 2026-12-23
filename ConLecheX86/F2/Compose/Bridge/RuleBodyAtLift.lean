import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M3k.Caches
import ConLecheX86.M3a.IotaRecLink
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.L57

/-! ## The environment's rule right-hand sides -/

/-- Every rule right-hand side of every recursor the view `fe` finds decodes (what `RbaPre` asks for `c`). -/
def RhsDec (st : Store) (fe : EnvV) : Prop :=
  ∀ (n : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH),
    fe.findV st n = some (.recInfo cv mI rP isK rules) → ∀ rl ∈ rules, (st.decodeE rl.rhs).isSome

/-! ## Store and model facts -/

/-- A live expression handle is at least 1. -/
theorem pos_of_live {st : Store} (hwf : st.WF) {h : Nat} (hl : ConLecheX86.Prove.F7.LiveE st h) : 1 ≤ h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  obtain ⟨n, hn⟩ := ConLecheX86.Prove.Store.live_of_decodeE (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  exact (ConLecheX86.Prove.Store.handle_bounds hwf hn).1

/-- T10's write keeps both towers' memo views. -/
theorem memos_putRule (σ : RState) (k : Handle × Handle × Handle) (v : Handle) (e : Bool) :
    (σ.putRule k v).memos e = σ.memos e := by
  cases e <;> rfl

/-! ## The view, the images after the call -/

variable [XHost]

/-- The kept image after the call: T14's generation and words and T10's image replaced. -/
def keptNew (k : KeptW) (gen' : BitVec 32) (ws' : List (BitVec 64)) (rt' : DImg) : KeptW :=
  { k with gen := gen', walk := ws', rule := rt' }

end ConLecheX86.F2.Compose.Bridge.L57

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
