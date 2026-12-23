import ConLecheX86.F2.Prove.F11.RoomLend
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.RoomFrame

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open X86WP.Heap SepProp
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open X86WP (XHost)

/-- **THE NARROWING AT THE CALLER'S OWN ASSERTION, which is the step a caller writes.** `IAt`'s frame is its
LAST conjunct and the room sits inside `IbRoom` three conjuncts to its left,
so `restrictReg_intro` does not apply to it directly: it asks for the shape `Q ∗ F`. This walks the nesting --
narrow everything right of `IbRoom` at once, then push the narrowing through the argument cells and the stack
area with `restrictReg_sepConj` and drop it there with `restrictReg_le`.

With this, installing the narrowing at a call is ONE entailment step on the caller's `hmem`, and reading the
room back at the return is `sat_roomBytes_regain_restrict`. -/
theorem IAt_restrictReg (T : TierI) [XHost] {β : Type} (y : IArgs T β) (x : KImg T.V) (φ : Nat) (rt : BitVec 64)
    (xc : SepProp) (r : BitVec 64) (F : SepProp) :
    IAt T y x φ rt xc r F ⊢
      IAt T y x φ rt xc r (restrictReg rt (y.rl.toNat - rt.toNat) F) := by
  simp only [IAt]
  refine sepConj_mono_right (sepConj_mono_right (entails_trans
    (restrictReg_intro _ _ (room_self rt (y.rl.toNat - rt.toNat) |> room_of_right |> room_of_right
      |> room_of_right)) (sepConj_mono_right ?_)))
  refine entails_trans (restrictReg_sepConj _ _ _ _) ?_
  refine entails_trans (sepConj_mono_left (restrictReg_le _ _ _)) (sepConj_mono_right ?_)
  exact entails_trans (restrictReg_sepConj _ _ _ _) (sepConj_mono_left (restrictReg_le _ _ _))

end ConLecheX86.F2.Prove.F11
