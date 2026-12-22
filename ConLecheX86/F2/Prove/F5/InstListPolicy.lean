import ConLecheX86.F2.Prove.F5.InstListModel
import ConLecheX86.F2.Prove.F5.InstRevPolicy
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

namespace ConLecheX86.F2.Prove.F5.InstList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.InstList

open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Store
open ConLecheX86.Link
open_if_ns ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-- **The post of `rangeC` is the model of `inst_list` at every policy**: `instRevRangeW memoNever` on the whole
array is `instListW p` on the reversed array, when the store is well formed and the arguments decode. -/
theorem rangeC_post_instListW_policy (p : MemoPolicy) {st : Store} {e : Handle} {args : Array Handle}
    {As : Array Expr} (d : Nat) (hwf : st.WF) (ha : ArgsDec st args As) :
    instRevRangeWF2 memoNever st e args 0 args.size d = instListWF2 p st e args.reverse d := by
  rw [instListW_eq_instRevRangeW, Array.reverse_reverse, Array.size_reverse,
    InstRevPolicy.instRevRangeW_policy p hwf ha]

/-- The same at `memoAlways`, the policy of `instListH`. -/
theorem rangeC_post_instListW_always {st : Store} {e : Handle} {args : Array Handle} {As : Array Expr} (d : Nat)
    (hwf : st.WF) (ha : ArgsDec st args As) :
    instRevRangeWF2 memoNever st e args 0 args.size d = instListWF2 memoAlways st e args.reverse d :=
  rangeC_post_instListW_policy memoAlways d hwf ha

end ConLecheX86.F2.Prove.F5.InstList
