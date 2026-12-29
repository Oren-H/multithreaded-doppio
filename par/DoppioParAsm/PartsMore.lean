import DoppioParAsm.MoreCode
import ConLecheX86.F2.Compose.SketchC

/-!
# The release's parts beside more code

`PartsF2` collects what the release's `cl_fold` needs of its callees. Four of its fields say that a callee meets its contract; they
hold in a host with more code as well (`meets_moreCode`). The others speak of memory only.
-/

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.F2.Compose.C (PartsF2)

namespace Doppio.Par

/-- **The parts, at the host in which the spans of `E` may be executed as well.** -/
def partsMore {S : ConLecheX86.F2.Flush.Tiers.SecondRun} (h : XHost) (E : Std.Rco Int64 → Prop) {code ro : Program} {k0 k1 : Nat} (P : @PartsF2 S h code ro k0 k1) :
    @PartsF2 S (moreCode h E) code ro k0 k1 :=
  @PartsF2.mk S (moreCode h E) code ro k0 k1
    (@ConLecheX86.F2.Prove.F9.ClCheckCap.PartsCE.mk (moreCode h E) S code ro k0 k1
      P.M P.E P.L (fun a => meets_moreCode h E (P.fold a)) P.EA P.elC (meets_moreCode h E P.el) P.elx P.ElF P.ArenaZ P.ZRest P.arena_split P.el_pre
      P.el_args P.el_acc P.el_ends P.ElOK P.top P.B P.ElOut P.Hole P.hole P.el_post P.FA P.frC (meets_moreCode h E P.fr) P.frx P.FrF P.lo P.fr_pre
      P.fr_args P.fr_acc P.fr_ends P.TierIn P.fr_post P.tier P.TierOk P.acceptT P.CA P.ctC (meets_moreCode h E P.ct) P.ctx P.CtF P.ct_pre P.ct_args
      P.ct_acc P.ct_ends P.ct_post P.stk)
      P.Q P.Q_E P.fr_post2 P.fr_off P.again_in P.ret_in P.ct_acc2 P.ct_post2

end Doppio.Par

#print axioms Doppio.Par.partsMore
