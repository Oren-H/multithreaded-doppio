import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86Text.Checker3C16
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16.GoCuts

/-- The cut points of `cap_promote_go`. `arm t` carries the TAG, not the label, so that a region proof can be
written once per arm group and instantiated by tag. -/
inductive GoCut where
  /-- The guard, the save of `rbx` and the tag chain. -/
  | entry
  /-- Behind a memo's probe that found nothing: the save of `rbx` and the tag chain. -/
  | miss
  /-- The head of the arm of tag `t`. -/
  | arm (t : Nat)
  | copyW (j : Nat)
  | copyB (j : Nat)
  | llist (i : Nat)
  /-- The end of an arm: the result is in `eax`, the handle in `rbx`. -/
  | out
  /-- `popq %rbx; retq`. -/
  | ret
  deriving Repr, DecidableEq

namespace GoCut

def lab : GoCut → String
  | entry => "cap_promote_go"
  | miss => "cap_promote_go__miss"
  | arm 1 => "cap_promote_go__bvar"
  | arm 2 => "cap_promote_go__fvar"
  | arm 3 => "cap_promote_go__sort"
  | arm 4 => "cap_promote_go__const"
  | arm 5 => "cap_promote_go__app"
  | arm 6 => "cap_promote_go__lam"
  | arm 7 => "cap_promote_go__pi"
  | arm 8 => "cap_promote_go__let"
  | arm 9 => "cap_promote_go__natlit"
  | arm 10 => "cap_promote_go__strlit"
  | arm 11 => "cap_promote_go__proj"
  | arm 12 => "cap_promote_go__bignat"
  | arm 16 => "cap_promote_go__lzero"
  | arm 17 => "cap_promote_go__lsucc"
  | arm 18 => "cap_promote_go__lmax"
  | arm 19 => "cap_promote_go__limax"
  | arm 20 => "cap_promote_go__lparam"
  | arm 21 => "cap_promote_go__llist"
  | arm 24 => "cap_promote_go__nanon"
  | arm 25 => "cap_promote_go__nstr"
  | arm 26 => "cap_promote_go__nnum"
  | arm 28 => "cap_promote_go__tstr"
  | arm _ => "cl_exhausted"
  | copyW _ => "cap_promote_go__bignat_copy"
  | copyB _ => "cap_promote_go__tstr_copy"
  | llist _ => "cap_promote_go__llist_loop"
  | out => "cap_promote_go__out"
  | ret => "cap_promote_go__ret"

def meas (nw : Nat) : GoCut → Nat
  | entry => nw + 5
  | miss => nw + 4
  | arm 9 => nw + 3
  | arm _ => nw + 2
  | copyW j => j + 1
  | copyB j => j + 1
  | llist i => nw - i + 1
  | out => 0
  | ret => 0

end GoCut

end ConLecheX86.Prove.Cap16.GoCuts
