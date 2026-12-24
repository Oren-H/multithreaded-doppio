import ConLecheX86.F2.Compose.Supply.S5LawsAt
import ConLecheX86.F2.Compose.Supply.TwinModelAt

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

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

/-- The views the call is read at, with its TYPE written out. -/
noncomputable abbrev vAt (a : CallArgs) : ConLecheX86.F2.Compose.Views :=
  viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size

/-- **The room after `cap_tiers` at the call**: the unit at the layout's top is 0 in the small map. -/
noncomputable def roomZAt (a : CallArgs) : BitVec 64 → BitVec 64 → (MMi a).I.P.St → (MMi a).I.G → SepProp :=
  fun _S B _σ (g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG (oAt a)) => ConLecheX86.F2.Prove.F9.ClCheckCap.topRoomZ (mapAtOf a).M B g.w.img.us g.w.img.top g.o.2.small

noncomputable def tiCMAt (a : CallArgs) : TierI (MMi a).I where
  tw := fun _ _ σ g =>
    ConLecheX86.F2.Prove.F9.ClCheckCap.twCM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
      (mapAtOf a).Lw σ g
  VT := ConLecheX86.F2.Prove.F9.ClCheckCap.VTCM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
    (mapAtOf a).Lw (mapAtOf a).M
  v_tier := fun S B σ g =>
    ConLecheX86.F2.Prove.F9.ClCheckCap.v_tierCM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
      (mapAtOf a).Lw (mapAtOf a).M S B σ g
  topOf := fun σ => (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs (L2 := (mapAtOf a).M.lim2 a.b.size) σ).store.top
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
  topOf := fun σ => (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs (L2 := (mapAtOf a).M.lim2 a.b.size) σ).store.top
  t_args := fun S B σ g =>
    ConLecheX86.F2.Prove.F9.ClCheckJoin.t_argsFM (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M
      (mapAtOf a).Lw (mapAtOf a).M S B σ g

/-- **`TIf`, TOTAL**: `tiFMAt` at a full call, `tiCMAt` otherwise. -/
noncomputable def tiAtF (a : CallArgs) : TierI (MMi a).I :=
  if h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw then tiFMAt a h else tiCMAt a

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- At a full call `tiAtF` IS `tiFMAt`, by `dif_pos`. -/
theorem tiAtF_full {a : CallArgs} (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    tiAtF a = tiFMAt a h := dif_pos h

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- `tiAtF`'s small word is zero at a full call, by `rfl` after that rewrite. -/
theorem tiAtF_hfull (a : CallArgs) (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    ∀ S B σ g, ((tiAtF a).tw S B σ g).small = 0 := by
  rw [tiAtF_full h]
  exact fun _ _ _ _ => rfl

variable (L : ∀ a : CallArgs, FlushI (MMi a).I)

noncomputable def fullLawAt (a : CallArgs)
    (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw)
    (hlv : ∀ σ g rs r, (∃ b pb, (MMi a).I.P.front b pb = .ok (σ, rs)) → r ∈ rs →
      (MMi a).I.Live σ g r →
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
      own := fun _ _ _ _ _ _ _ _ _ _ _ ho => ho
      lo := fun _ _ _ _ _ _ hg hlo => by
        obtain ⟨rfl, -⟩ := hg
        exact hlo }

end ConLecheX86.F2.Compose.Supply.S5LawsAt
