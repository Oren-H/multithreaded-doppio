import ConLecheX86.F2.Prove.F9.ArenaUnitsC
import ConLecheX86.F2.Compose.Supply.TwinModelAt
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.F2.Prove.F9.ClCheckCapTierViewM
import ConLecheX86.F2.Prove.F9.FlushInstCapM
import ConLecheX86.F2.Compose.Supply.CapTiersFam
import ConLecheX86.F2.Prove.F9.ClCheckCapTierLaw
import ConLecheX86.F2.Compose.Supply.TierLawFullLive
import ConLecheX86.Hand.F2.Compose.ViewsR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt)
open ConLecheX86.F2.Prove.F9.ClCheckCap (TierI TierLaw)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)

namespace ConLecheX86.F2.Compose.Supply.S5LawsAt

variable [XHost]

/-- The call's own F11 outer part. -/
noncomputable abbrev f11At (a : CallArgs) : Outer ((mapAtOf a).M.lim2 a.b.size) :=
  ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M

/-- The call's own tied outer part -- the second argument of `ifaceWholeMapAt` in `IMi`. -/
noncomputable abbrev oAt (a : CallArgs) : Outer ((mapAtOf a).M.lim2 a.b.size) :=
  ConLecheX86.F2.Compose.OuterCap.theOuterCM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
    (mapAtOf a).Lw

/-- The views the call is read at, with its TYPE written out. -/
noncomputable abbrev vAt (a : CallArgs) : ConLecheX86.F2.Compose.Views :=
  viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size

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
  lo := TL.lo

omit [XHost] in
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

/-- **The room after `cap_tiers` at the call**: the unit at the layout's top is 0 in the small map. -/
noncomputable def roomZAt (a : CallArgs) : BitVec 64 → BitVec 64 → (MMi a).I.P.St → (MMi a).I.G → SepProp :=
  fun _S B _σ (g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG (oAt a)) => ConLecheX86.F2.Prove.F9.ClCheckCap.topRoomZ (mapAtOf a).M B g.w.img.us g.w.img.top g.o.2.small

/-! ## 1. The two `TierI`s at the twin, and the total one the consumer binds -/

noncomputable def tiCMAt (a : CallArgs) : TierI (MMi a).I where
  tw := fun _ _ σ g =>
    ConLecheX86.F2.Prove.F9.ClCheckCap.twCM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
      (mapAtOf a).Lw σ g
  VT := ConLecheX86.F2.Prove.F9.ClCheckCap.VTCM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
    (mapAtOf a).Lw (mapAtOf a).M
  v_tier := fun S B σ g =>
    ConLecheX86.F2.Prove.F9.ClCheckCap.v_tierCM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
      (mapAtOf a).Lw (mapAtOf a).M S B σ g
  t_args := fun S B σ g =>
    ConLecheX86.F2.Prove.F9.ClCheckCap.t_argsCM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
      (mapAtOf a).Lw (mapAtOf a).M S B σ g

noncomputable def tiFMAt (a : CallArgs)
    (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) : TierI (MMi a).I where
  tw := fun _ _ σ g =>
    ConLecheX86.F2.Prove.F9.ClCheckJoin.twFM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
      (mapAtOf a).Lw σ g
  VT := ConLecheX86.F2.Prove.F9.ClCheckCap.VTCM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
    (mapAtOf a).Lw (mapAtOf a).M
  v_tier := fun S B σ g =>
    ConLecheX86.F2.Prove.F9.ClCheckJoin.v_tierFM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
      (mapAtOf a).Lw (mapAtOf a).M S B σ g h
  t_args := fun S B σ g =>
    ConLecheX86.F2.Prove.F9.ClCheckJoin.t_argsFM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
      (mapAtOf a).Lw (mapAtOf a).M S B σ g

/-- **`TIf`, TOTAL**: `tiFMAt` at a full call, `tiCMAt` otherwise. -/
noncomputable def tiAtF (a : CallArgs) : TierI (MMi a).I :=
  if h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw then tiFMAt a h else tiCMAt a

/-- At a full call `tiAtF` IS `tiFMAt`, by `dif_pos`. -/
theorem tiAtF_full {a : CallArgs} (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    tiAtF a = tiFMAt a h := dif_pos h

/-- `tiAtF`'s small word is zero at a full call, by `rfl` after that rewrite. -/
theorem tiAtF_hfull (a : CallArgs) (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    ∀ S B σ g, ((tiAtF a).tw S B σ g).small = 0 := by
  rw [tiAtF_full h]
  exact fun _ _ _ _ => rfl

/-! ## 3. The full arm's law at the twin -/

variable (L : ∀ a : CallArgs, FlushI (MMi a).I)

noncomputable def fullLawAt (a : CallArgs)
    (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw)
    (hlv : ∀ σ g rs r, (∃ b pb, (MMi a).I.P.front b pb = .ok (σ, rs)) → r ∈ rs →
      (MMi a).I.Live σ r →
      ConLecheX86.F2.Prove.F9.ClCheckJoin.QFull (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).Lw
        (mapAtOf a).M σ g →
      (L a).LiveF σ g r) :
    TierLaw (MMi a).I (tiAtF a) (fun σ => σ) (fun _ => True) (L a).LiveF (roomZAt a) :=
  tierLaw_of_emp_room _ (fun _ B _ (g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG (oAt a)) => topRoomZ_emp_full (mapAtOf a).is h B g.w.img.us g.w.img.top g.o.2.small)
    { GtR := fun _ _ σ g g' => g' = g ∧
        ConLecheX86.F2.Prove.F9.ClCheckJoin.QFull (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).Lw
          (mapAtOf a).M σ g
      Fp := fun _ _ => True
      v_out := fun S B σ g _ _ _ => by
        refine entails_trans ?_ (sepExists_intro g)
        simp only [sepConj_emp]
        rw [ConLecheX86.F2.Flush.Tiers.outWords_full _ (tiAtF_hfull a h S B σ g),
          ← (tiAtF a).v_tier S B σ g]
        exact entails_trans (ConLecheX86.F2.Prove.F9.ClCheckJoin.vw_QFull (f11At a)
            ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).Lw (mapAtOf a).M S B σ g h)
          (pure_elim (fun hq => Entails.pure_right ⟨by trivial, hq⟩ (Entails.refl _)))
      ok := fun _ _ _ _ _ _ => trivial
      live := fun _ _ σ g g' rs r hg hf _ hr hl => by
        obtain ⟨rfl, hq⟩ := hg
        exact hlv σ _ rs r hf hr hl hq
      lo := fun _ _ _ _ _ _ hg hlo => by
        obtain ⟨rfl, -⟩ := hg
        exact hlo }

end ConLecheX86.F2.Compose.Supply.S5LawsAt
