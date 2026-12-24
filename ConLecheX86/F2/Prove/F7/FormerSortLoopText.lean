import ConLecheX86.F2.Prove.F7.FormerSortLoop
import ConLecheX86.F2.Prove.F7.G7aText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.FormerSortLoop

open_if_ns ConLecheX86.Prove
variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`former_sort_loop` meets its contract.** The code the reader reads from the pinned text of `former_sort_loop`, placed anywhere in any host program, meets `formerSortLoopC V K n` whenever the knot's entries meet theirs at rank `n`
(`KnotMeets`) and `st_mk_fvar`, `inst1_m` meet their knot forms at `fuelTop` with a stack need of at most 64 KiB:
for every model state the bytes stand for (`KRep`), a live handle `e` in `rdi`, a count `n` in `rsi` and a depth `d`
in `rdx`, the call returns `rax` = 0 where `formerSortLoopH (K fe n eager) d n e` answers `none`, else its level
handle (a level node that decodes), with the new state's image in memory, or ends at a give-up. -/
theorem former_sort_loop_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.former_sort_loop k) (n nd : Nat)
    (hnd : nd ≤ 65536) (hK : KnotMeets V K n)
    (hfree : CtxFree V) (hfv : (ctxOpenC V nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hin : (inst1K V nd).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (formerSortLoopC V K n).Meets 0 (Kraken.Labels.label! "former_sort_loop") :=
  former_sort_loop_meets_code V K (ConLecheX86.F2.Prove.F7.FormerSortLoop.code_eq_text ▸ hk) n nd hnd hK hfree hfv hin

end ConLecheX86.F2.Prove.F7.FormerSortLoop
