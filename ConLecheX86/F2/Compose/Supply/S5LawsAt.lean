import ConLecheX86.F2.Prove.F9.ArenaUnitsC
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.F2.Prove.F9.ClCheckCapTierViewM
import ConLecheX86.F2.Prove.F9.FlushInstCapM
import ConLecheX86.F2.Compose.Supply.CapTiersFam
import ConLecheX86.F2.Prove.F9.ClCheckCapTierLaw
import ConLecheX86.F2.Compose.Supply.TierLawFullLive
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.Hand.F2.Compose.Supply.TopModelM3AtR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Prove.F9.ClCheckCap (TierI TierLaw)
open ConLecheX86.Prove.F9.Flush (FlushI)

namespace ConLecheX86.F2.Compose.Supply.S5LawsAt

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- The call's own F11 outer part. -/
noncomputable abbrev f11At (a : CallArgs) : Outer ((mapAtOf a).M.lim2 a.b.size) :=
  ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M

noncomputable abbrev oAt (a : CallArgs) : Outer ((mapAtOf a).M.lim2 a.b.size) :=
  ConLecheX86.F2.Compose.OuterCap.theOuterCM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
    (mapAtOf a).Lw

/-- The call's own cap words for the flush interface's liveness. -/
noncomputable abbrev cvAt (a : CallArgs) : ConLecheX86.F2.Prove.F9.FlushInst.CapView (oAt a) :=
  ConLecheX86.F2.Prove.F9.FlushInst.capViewCM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
    (mapAtOf a).Lw

def tierLaw_of_emp_room {I : ConLecheX86.Prove.F9.Decl.Iface} {TI : TierI I} {tier : I.P.St → I.P.St}
    {Ok : I.P.St → Prop} {Lv : I.P.St → I.G → I.P.Rec → Prop} (Xt : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp)
    (hXt : ∀ S B σ g, Xt S B σ g ⊢ SepProp.emp)
    (TL : TierLaw I TI tier Ok Lv (fun _ _ _ _ => SepProp.emp)) : TierLaw I TI tier Ok Lv Xt where
  GtR := TL.GtR
  Fp := TL.Fp
  v_out := fun S B σ g hfr hfp hres =>
    Entails.trans (SepProp.sepConj_mono_right (hXt S B σ g)) (TL.v_out S B σ g hfr hfp hres)
  ok := TL.ok
  live := TL.live
  own := TL.own
  lo := TL.lo

omit [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] in
theorem topRoom_emp_full {M : LMap} {Lw : Nat} (hM : M.Is Lw)
    (hLn : ConLecheX86.F2.Model.Layout.W_END ≤ Lw) (S B : BitVec 64) :
    ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom M S B ⊢ SepProp.emp := by
  have hw : M.arenaWords - M.arenaLimit = 0 := by
    rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, hlt⟩
    · rfl
    · omega
  simp only [ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom, hw]
  refine Entails.sepExists_elim (fun wt => Entails.pure_left (fun hlen => ?_))
  obtain rfl : wt = [] := by
    cases wt with
    | nil => rfl
    | cons x xs => simp at hlen
  exact Entails.of_eq (X86WP.Heap.pointsToWords32_nil _)

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The same for the room after `cap_tiers`. -/
theorem topRoomZ_emp_full {M : LMap} {Lw : Nat} (hM : M.Is Lw)
    (hLn : ConLecheX86.F2.Model.Layout.W_END ≤ Lw) (B : BitVec 64) (us : List (BitVec 32)) (top : Nat) (sm : BitVec 64) :
    ConLecheX86.F2.Prove.F9.ClCheckCap.topRoomZ M B us top sm ⊢ SepProp.emp := by
  refine entails_trans ?_ (topRoom_emp_full hM hLn 0#64 B)
  unfold ConLecheX86.F2.Prove.F9.ClCheckCap.topRoomZ ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom
  refine Entails.sepExists_elim (fun wt => Entails.pure_left (fun h => ?_))
  exact entails_trans (Entails.pure_right h.1 (Entails.refl _)) (sepExists_intro
    (P := fun wt : List (BitVec 32) => ⌜wt.length = M.arenaWords - M.arenaLimit⌝ ∗
      X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * M.arenaLimit)) wt) wt)

/-! ## 1. The two `TierI`s at the twin, and the total one the consumer binds -/

/-! ## 3. The full arm's law at the twin -/

end ConLecheX86.F2.Compose.Supply.S5LawsAt
