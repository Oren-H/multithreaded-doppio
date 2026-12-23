import ConLecheX86.F2.Compose.Bridge.PartCrest
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11 ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Bridge.CrestM

variable [XHost]

theorem crestMkSortK_of_mkSortCM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {entry : Int64} (h : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 entry) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Crest.mkSortK T.V nd).Meets 0 entry :=
  ConLecheX86.F2.Compose.Bridge.PartCrest.crestMkSortK_of_leaf T
    (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.leafMkSortK_of_mkSortCM M L T hV h nd)

theorem crestMkLZeroK_of_mkLZeroCM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (nd : Nat) {d : Nat} {e : Int64} (hd : d ≤ nd)
    (hc : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets d e) :
    (ConLecheX86.F2.Prove.F11.Crest.mkLZeroK T.V nd).Meets 0 e := by
  unfold ConLecheX86.F2.Prove.F11.Crest.mkLZeroK
  exact ConLecheX86.F2.Compose.Bridge.MakerKM.mk0K_of_mk0CM M L T.V hV (.l .zero) (fun _ hb => by cases hb)
    (fun _ => trivial)
    (fun w hw => by rw [show freshW (.l .zero) = [2] from rfl]; exact hw)
    (α := Unit) { regs := fun _ _ _ => True, res := ConLecheX86.Prove.F11.Crest.resL, need := nd }
    (fun _ _ _ => ConLecheX86.Model.mkLF2 .zero) fuelTop
    (fun _ _ _ _ _ _ hint => by
      rw [← ConLecheX86.F2.Prove.F11.Crest.tier_zeroLevel T]
      exact ConLecheX86.F2.Compose.Bridge.MakerK.intern_of T rfl hint)
    (fun _ _ _ _ hwf hint hr =>
      ⟨hr, ConLecheX86.F2.Compose.Bridge.PartCrest.decodeL_isSome_of_intern hwf hint⟩) hd hc

end ConLecheX86.F2.Compose.Bridge.CrestM
