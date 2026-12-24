import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F0.ZoneRoom
import ConLecheX86.F2.Compose.Supply.HclImcMAt
import ConLecheX86.F2.Compose.FrPost.FrontEnvE
import ConLecheX86.F2.Prove.F9.ClCheckCapLiveRetopAt
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.FlushInstCapM
import ConLecheX86.F2.FlushCone.Cap16.TiledEntryAt

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.HtFrontAtG

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM)
open ConLecheX86.F2.Prove.F9.ClCheckCap (retopSt GtRSmAt TierI TierLaw topRoom)
open ConLecheX86.F2.Flush.Tiers (SecondRun zoneU zoneU_le)
open ConLecheX86.Prove.F9.ClCheckCap (frontPure)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt)
open ConLecheX86.F2.Prove.F9.IfaceWholeAt (initOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.FrPost.FrontEnvE (E E_apply FrontEnvAt)

section
variable [X86WP.XHost] [SecondRun]

def TiledFrontAt (a : ConLecheX86.Check.CallArgs) : Prop :=
  ∀ {S B : BitVec 64} {σ : St ((mapAtOf a).M.lim2 a.b.size)}
    {g g' : DG (theOuterCM (ConLecheX86.F2.Compose.OuterF11M.outer (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M)
      (ConLecheX86.F2.Compose.OuterFront.outer (L2 := (mapAtOf a).M.lim2 a.b.size)) (mapAtOf a).M (mapAtOf a).Lw)},
    GtRSmAt (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size)
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).rd
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).room
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).cap
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).preB (initOf (mapAtOf a).M)
      (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M) ConLecheX86.F2.Compose.OuterFront.outer
      (mapAtOf a).Lw S B σ g g' →
    FrontEnvAt (mapAtOf a).M (mapAtOf a).Lw a.b.size g →
    (mapAtOf a).M.arenaLimit + zoneU + 2 ≤ (mapAtOf a).M.arenaWords →
    TiledW (capViewCM (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M)
        ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M (mapAtOf a).Lw)
      (retopSt (mapAtOf a).M.arenaWords σ) g'

theorem tiledFrontAt_holds (a : ConLecheX86.Check.CallArgs) : TiledFrontAt a := fun hG hF hzr =>
  ConLecheX86.F2.Prove.Cap16.TiledEntryAt.tiledW_frontAt
    (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).hrd
    (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).hcap1
    (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).hcap2
    (ini := initOf (mapAtOf a).M)
    (ConLecheX86.F2.Link.initAt_store_eq ((mapAtOf a).M.lim2 a.b.size)
      (ConLecheX86.Model.knotBodiesF2 ((mapAtOf a).M.lim2 a.b.size)) (mapAtOf a).M)
    (ConLecheX86.F2.Link.initAt_initOKL ((mapAtOf a).M.lim2 a.b.size)
      (ConLecheX86.Model.knotBodiesF2 ((mapAtOf a).M.lim2 a.b.size)) (mapAtOf a).M)
    (fun _ _ => rfl) hG hF hzr

theorem tiled_frontAt (a : ConLecheX86.Check.CallArgs)
    (h : ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw)
    {S B : BitVec 64} {σ : St ((mapAtOf a).M.lim2 a.b.size)}
    {g g' : DG (theOuterCM (ConLecheX86.F2.Compose.OuterF11M.outer (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M)
      (ConLecheX86.F2.Compose.OuterFront.outer (L2 := (mapAtOf a).M.lim2 a.b.size)) (mapAtOf a).M (mapAtOf a).Lw)}
    (hG : GtRSmAt (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size)
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).rd
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).room
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).cap
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).preB (initOf (mapAtOf a).M)
      (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M) ConLecheX86.F2.Compose.OuterFront.outer
      (mapAtOf a).Lw S B σ g g')
    (hE : E a g) :
    TiledW (capViewCM (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M)
        ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M (mapAtOf a).Lw)
      (retopSt (mapAtOf a).M.arenaWords σ) g' :=
  tiledFrontAt_holds a hG (E_apply hE (Nat.lt_of_not_le h))
    (ConLecheX86.F2.Prove.F0.ZoneRoom.zone_room zoneU_le (mapAtOf a).is (Nat.lt_of_not_le h))

/-- **`hT`'s entailment at one SMALL call of the twin**, for a flush interface `Fl` of the twin whose `Tiled`
contains `TiledW` at the cap view, at a free frame `R`: the right disjunct, by `tiled_frontAt`. -/
theorem hT_frontAt (a : ConLecheX86.Check.CallArgs)
    (h : ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw)
    (Fl : FlushI (MMi a).I)
    (hTi : ∀ s g, TiledW (capViewCM (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M)
        ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M (mapAtOf a).Lw) s g → Fl.Tiled s g)
    {S B : BitVec 64} {σ : St ((mapAtOf a).M.lim2 a.b.size)}
    {g g' : DG (theOuterCM (ConLecheX86.F2.Compose.OuterF11M.outer (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M)
      (ConLecheX86.F2.Compose.OuterFront.outer (L2 := (mapAtOf a).M.lim2 a.b.size)) (mapAtOf a).M (mapAtOf a).Lw)}
    (hG : GtRSmAt (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size)
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).rd
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).room
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).cap
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).preB (initOf (mapAtOf a).M)
      (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M) ConLecheX86.F2.Compose.OuterFront.outer
      (mapAtOf a).Lw S B σ g g')
    (hE : E a g) (R : SepProp) :
    R ⊢ ⌜(Fl.bnd S B (retopSt (mapAtOf a).M.arenaWords σ) g').small = 0 ∨
        Fl.Tiled (retopSt (mapAtOf a).M.arenaWords σ) g'⌝ ∗ R :=
  Entails.pure_right (Or.inr (hTi _ _ (tiled_frontAt a h hG hE))) (Entails.refl _)

end

end ConLecheX86.F2.Prove.Cap16.HtFrontAtG
