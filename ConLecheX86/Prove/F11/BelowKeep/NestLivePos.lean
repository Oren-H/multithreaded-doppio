import ConLecheX86.Prove.F11.BelowKeep.NestLiveC
import ConLecheX86.Prove.F11.BelowKeep.PosWalk
import ConLecheX86.Prove.F11.NestN.NctxForms

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.BelowKeep.NestLiveC

open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.NestAnch
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop EnvDecOK)
open ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.Shared
open scoped ConLecheX86.Prove.F11.BelowKeep.Replace
open scoped ConLecheX86.Prove.F11.BelowKeep.NestWalk
open scoped ConLecheX86.Prove.F11.BelowKeep.PosWalk
open scoped ConLecheX86.Prove.F11.BelowKeep.NestAnch

variable (T : TierI)

section Pos

variable (hRF : ∀ (ctx : NestCtx) (prog : List NestHole) (n : Nat) (e : Handle) (σ : RState) (r : Handle)
    (σ' : RState), (@replaceFVars RState T.I (.holeImg ctx prog n) e) σ = .ok (r, σ') → StOK σ.store →
    LiveE σ'.store r)

variable (hGC : ∀ (fe : EnvV) (nPc : Nat) (cs : List Handle) (out : List (CValH × Nat)) (σ : RState)
    (r : List (CValH × Nat)) (σ' : RState), (@nestGroupCtors RState T.I fe nPc cs out) σ = .ok (r, σ') →
    StOK σ.store → OvlDec σ.store fe → EnvDec σ.store fe → (∀ c ∈ out, Leaf.LiveNm σ.store c.1.name) →
    ∀ c ∈ r, Leaf.LiveNm σ'.store c.1.name)

variable (hT : KeepsExtTop T)

variable (hE : EnvDecOK T)

include hRF hGC hT in
/-- **`posTail` leaves the table anchored**: the root frame from the empty state, the uniformity check and the
constructors' sort check around it. -/
theorem ht_posTail (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (holes : List Handle)
    (p : BlockShape) :
    HT (fun st => OvlDec st fe ∧ EnvDec st fe ∧ AnchLs st ctx.lvls ∧
        ∀ cs ∈ p.memberCtors, ∀ c ∈ cs, Leaf.LiveNm st c.1.name)
      (@NestN.Nctx.posTail RState T.I mode fe ctx holes p) (fun v st => TblAnch st v.2) := by
  have hRt := ht_nestRoot T hRF hT mode fe ctx hGC holes p.memberCtors {} []
  have dU := PosWalk.dkx_nestUniform T (NestWalk.dkx_nestCanonCrest T) ctx
  have dR := PosWalk.dkx_nestRoot T (fun mode fe ctx root fuel prog hi us ds names holes cs ns outs =>
    NestWalk.dkx_nestCtors T hT mode fe ctx root fuel cs prog hi us ds names holes ns outs) mode fe ctx holes
  have dA := PosWalk.dkx_checkAbsCtorSortsAll T hT mode fe ctx
  unfold NestN.Nctx.posTail
  htY

/-- **`ib_check_positivity` with the table live at the exit.** -/
def posCL [XHost] (nd : Nat) : Contract (IArgs T NestN.Nctx.PsA) :=
  ibKWC T (sigL (NestN.Nctx.posSig nd) (fun _ _ _ => True) (fun v σ' => TblLive σ'.store v.2))
    (fun x => Nest.NsCells x.X ({} : NestState) ∗ (∃∗ w : BitVec 64, ((x.X + 120#64) ↦₆₄ w)))
    (fun x fe => @NestN.Nctx.posTail RState T.I x.mode fe x.ctx x.holes x.p)
    (fun a => Nest.nestW T (fun _ : NestN.Nctx.PsA => ({} : NestState)) a ∧ True)

include hRF hGC hT hE in
theorem posCL_of [XHost] {nd d : Nat} {f : Int64} (h : (NestN.Nctx.posC T nd).Meets d f) :
    (posCL T nd).Meets d f :=
  ibKWC.refineL T _ _ _ h fun a _ v σ' _ hr _ _ hK hm hK' _ => by
    obtain ⟨_, _, _, hsl, hcl, _⟩ := hr
    refine TblAnch.nfLive hK'.1.wf (ht_posTail T hRF hGC hT a.a.mode a.fe a.a.ctx a.a.holes a.a.p a.σ v σ' hm
      (StOK.of_WF hK.1.wf) ⟨(hE _ _ _ _ hK.2.2.1).1, (hE _ _ _ _ hK.2.2.1).2, AnchLs.of_decodeLs hcl.2, fun cs hcs c hc => ?_⟩)
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcs
    exact ((hsl.1 ms hms).2.2 c hc).2.1

end Pos

end ConLecheX86.Prove.F11.BelowKeep.NestLiveC
