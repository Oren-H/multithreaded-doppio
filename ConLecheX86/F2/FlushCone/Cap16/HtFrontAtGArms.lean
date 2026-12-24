import ConLecheX86Text.Version37
import ConLecheX86.F2.FlushCone.Cap16.HtFrontAtG
import ConLecheX86.Carry.Tie
import ConLecheX86.F2.Prove.F9.ClCheckJoinAssembleTE
import ConLecheX86.F2.Compose.SketchA
import ConLecheX86.F2.Compose.TblF2
import ConLecheX86.F2.Compose.ClosedF2
import ConLecheX86.Hand.Own.Top
import ConLecheX86.Hand.Own.Claim

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.HtFrontAtGArms

open X86WP X86WP.Heap SepProp
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM)
open ConLecheX86.F2.Prove.F9.ClCheckCap (retopSt tierOkSm GtRSmAt TierI TierLaw topRoom)
open ConLecheX86.Prove.F9.ClCheckCap (frontPure)
open ConLecheX86.F2.Prove.F9.ClCheckJoin (FrSideTJE)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt)
open ConLecheX86.F2.Prove.F9.IfaceWholeAt (initOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)

variable [X86WP.XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

theorem hT_smallAt {XtO : ∀ a : ConLecheX86.Check.CallArgs, BitVec 64 → BitVec 64 → (MMi a).I.P.St → (MMi a).I.G → X86WP.Heap.SepProp}
    (L : ∀ a : ConLecheX86.Check.CallArgs, FlushI (MMi a).I) (TIs : ∀ a : ConLecheX86.Check.CallArgs, TierI (MMi a).I)
    (smallLawAt : ∀ (a : ConLecheX86.Check.CallArgs), ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw →
      TierLaw (MMi a).I (TIs a)
        (retopSt (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords)
        (tierOkSm (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords)
        (L a).LiveF (XtO a))
    (hTi : ∀ a : ConLecheX86.Check.CallArgs, ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw →
      ∀ s g, TiledW (capViewCM (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M)
        ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).M (mapAtOf a).Lw) s g → (L a).Tiled s g)
    (hGtR : ∀ (a : ConLecheX86.Check.CallArgs) (h : ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) S B σ g g',
      (smallLawAt a h).GtR S B σ g g' →
        GtRSmAt (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size)
          (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).rd
          (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).room
          (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).cap
          (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).preB (initOf (mapAtOf a).M)
          (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M) ConLecheX86.F2.Compose.OuterFront.outer
          (mapAtOf a).Lw S B σ g g') :
    ∀ (a : ConLecheX86.Check.CallArgs) (h : ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw)
      (q : FrontGhost (MMi a).I),
      frontPure (MMi a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) q →
      ConLecheX86.F2.Compose.FrPost.FrontEnvE.E a q.g0 →
      ∀ g', (smallLawAt a h).GtR (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q.σ0 q.g0 g' →
      (MMi a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
          (retopSt (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords q.σ0) g' ⊢
        ⌜((L a).bnd (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
            (retopSt (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords q.σ0) g').small = 0 ∨
          (L a).Tiled (retopSt (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords q.σ0) g'⌝ ∗
          (MMi a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
            (retopSt (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords q.σ0) g' := by
  intro a h q _ hE g' hg
  exact ConLecheX86.F2.Prove.Cap16.HtFrontAtG.hT_frontAt a h (L a) (hTi a h)
    (hGtR a h _ _ _ _ _ hg) hE _

end ConLecheX86.F2.Prove.Cap16.HtFrontAtGArms
