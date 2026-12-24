import ConLecheX86.F2.Prove.F9.VOutSmAt
import ConLecheX86.F2.Prove.F9.ClCheckCapRetopAtProofs
import ConLecheX86.F2.Compose.Supply.S5LawsAt
import ConLecheX86.F2.Compose.Supply.PartOuterRetopAt
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Compose.Supply.OuterRetopAtText
import ConLecheX86.F2.Compose.Supply.S5LawsAtText

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Decl (Iface)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.ClCheckCap (TierI TierLaw GtRSmAt v_outSmAt retopSt tierOkSm topRoom movedGV_lo
  liveRetopAt_the pureRetop_smallAt)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.Supply.S5LawsAt (f11At vAt cvAt tiCMAt roomZAt)

namespace ConLecheX86.F2.Compose.Supply.SmallLawAt

theorem arena_le_endB4 {M : LMap} {L : Nat} (hM : M.Is L) : M.arena + 4 * M.arenaWords ≤ M.endB := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · exact Nat.le_refl _

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

noncomputable def smallLawAt_the (a : CallArgs)
    (h : ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    TierLaw (MMi a).I (tiCMAt a) (retopSt (mapAtOf a).M.arenaWords)
      (tierOkSm (mapAtOf a).M.arenaWords)
      (ConLecheX86.F2.Prove.F9.FlushInst.LiveFW (cvAt a)) (roomZAt a) where
  GtR := GtRSmAt (mapAtOf a).M _ (vAt a).rd (vAt a).room (vAt a).cap (vAt a).preB
    (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf (mapAtOf a).M) (f11At a)
    ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).Lw
  Fp := fun σ g => ConLecheX86.Model.Store.FrontPads2 σ.core.store g.w.img.us
  v_out := fun S B σ g hfr hpads hres =>
    v_outSmAt (f11At a) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M (mapAtOf a).Lw
      (Nat.not_le.mp h) (mapAtOf a).is.ok.words_le (mapAtOf a).is.ok.limit_le
      (arena_le_endB4 (mapAtOf a).is) rfl
      (fun _ st => ConLecheX86.F2.Prove.F0.LayoutMap.initAt_store (mapAtOf a).M st _)
      (pureRetop_smallAt (mapAtOf a).M _ (vAt a).rd (vAt a).room (vAt a).cap (vAt a).preB
        (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf (mapAtOf a).M))
      (ConLecheX86.F2.Compose.Supply.PartOuterRetopAt.outerRetopAt_call a) S B σ g hfr hpads hres
  ok := fun _ _ _ _ _ hg => by
    obtain ⟨_, _, hR, _⟩ := hg
    exact hR.tier
  live := fun S B σ g g' rs r hg hf _ hr hl =>
    liveRetopAt_the (mapAtOf a).M (vAt a).rd (vAt a).room (vAt a).cap (vAt a).preB
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf (mapAtOf a).M) (f11At a)
      ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).Lw S B σ g g' rs r hg hf hr hl
  own := fun _ _ _ _ _ _ _ hg _ _ hl ho => by
    obtain ⟨_, _, hR, _⟩ := hg
    exact ConLecheX86.F2.Prove.F1.Masks.OwnRec.same ho hl.1 (ConLecheX86.Link.retop_node? hR.rep.1.wf _ _)
  lo := fun _ _ _ _ _ lo hg hok => by
    obtain ⟨wt, rfl, _⟩ := hg
    exact (movedGV_lo lo).2 hok

section
variable (L : ∀ a : CallArgs, FlushI (MMi a).I)

noncomputable def smallLawAt (a : CallArgs)
    (h : ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw)
    (hlv : ∀ (_S _B : BitVec 64) (σ : St ((mapAtOf a).M.lim2 a.b.size))
        (_g g' : DG (ConLecheX86.F2.Compose.OuterCap.theOuterCM (f11At a)
        ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M (mapAtOf a).Lw))
        (_rs : List ConLecheX86.Model.DeclH) (r : ConLecheX86.Model.DeclH),
      ConLecheX86.F2.Prove.F9.FlushInst.LiveFW (cvAt a) (retopSt (mapAtOf a).M.arenaWords σ) g' r →
        (L a).LiveF (retopSt (mapAtOf a).M.arenaWords σ) g' r) :
    TierLaw (MMi a).I (tiCMAt a) (retopSt (mapAtOf a).M.arenaWords)
      (tierOkSm (mapAtOf a).M.arenaWords) (L a).LiveF (roomZAt a) where
  GtR := GtRSmAt (mapAtOf a).M _ (vAt a).rd (vAt a).room (vAt a).cap (vAt a).preB
    (ConLecheX86.F2.Prove.F9.IfaceWholeAt.initOf (mapAtOf a).M) (f11At a)
    ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).Lw
  Fp := (smallLawAt_the a h).Fp
  v_out := (smallLawAt_the a h).v_out
  ok := (smallLawAt_the a h).ok
  live := fun S B σ g g' rs r hg hf hres hr hl =>
    hlv S B σ g g' rs r ((smallLawAt_the a h).live S B σ g g' rs r hg hf hres hr hl)
  own := (smallLawAt_the a h).own
  lo := (smallLawAt_the a h).lo

end

end ConLecheX86.F2.Compose.Supply.SmallLawAt
