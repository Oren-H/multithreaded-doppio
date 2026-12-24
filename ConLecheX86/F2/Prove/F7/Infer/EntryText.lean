import ConLecheX86.F2.Prove.Head.RawF
import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F7.Infer.Text
import ConLecheX86.F2.Prove.F7.Infer.EntryMeets2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

variable [XHost] {L : Lim2} (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## On the pinned text `infer.s` -/

/-- The entry knot sits at the start of the pinned text `infer.s`. -/
theorem code_at {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.infer k) : XInfixAt InferE.code k :=
  ConLecheX86.F2.Prove.F7.Infer.Text.hk_entry hk

end ConLecheX86.F2.Prove.F7.Infer.Entry
