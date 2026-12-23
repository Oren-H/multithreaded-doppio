import ConLecheX86.F2.Compose.Bridge.Abs1KI
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.Walk.AbsModel
import ConLecheX86.F2.Prove.F7.KnotRefine
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Compose.Supply.Abs1IK
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

theorem tier_abs1 (T : ConLecheX86.F2.Prove.F11.TierI) (e : Handle) (d : Nat) :
    @abstract1FastF2 RState T.I coreWalkFuel e d 0 = Red.runW (abs1WF2 memoNever · e d 0) :=
  ConLecheX86.F2.Prove.F11.InstPis.tier_runStoreW T _

/-- **The nest cycle's `abs1` model and the infer side's run alike** at a well-formed store from a decodable
handle: one walk, two wrappers, two memo policies. -/
theorem abstract1Fast_ok_iff (T : ConLecheX86.F2.Prove.F11.TierI) {σ σ' : RState} (hwf : σ.store.WF)
    {e : Handle} (hd : (σ.store.decodeE e).isSome) (d : Nat) (v : Handle) :
    (@abstract1FastF2 RState T.I coreWalkFuel e d 0) σ = .ok (v, σ') ↔
      abstract1HF2 e d 0 σ = .ok (v, σ') := by
  unfold abstract1HF2
  rw [tier_abs1 T]
  simp only [ConLecheX86.Link.Red.runW_ok,
    ConLecheX86.F2.Prove.Walk.abs1W_policy_indep memoNever memoAlways hwf hd d 0]

theorem abs1IK_of_abs1I [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {nd : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F7.Infer.abs1I T.V nd).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.Leaf.abs1IK T nd).Meets 0 entry :=
  ConLecheX86.F2.Prove.F7.rmC_refine_at id (fun _ _ _ hr => hr) (fun _ => rfl) (fun _ hx => hx)
    (Nat.le_refl _)
    (fun _ _ _ a _ _ v _ hr hrep hok =>
      (abstract1Fast_ok_iff T hrep.1.wf
        (ConLecheX86.F2.Compose.Bridge.Abs1KI.decode_of_regs0 hr hrep) a.d v).2 hok)
    (fun _ _ _ hs => hs) h

end ConLecheX86.F2.Compose.Supply.Abs1IK
