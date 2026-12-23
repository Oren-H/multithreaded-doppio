import ConLecheX86.F2.Compose.Supply.S5LawsAt
import ConLecheX86.F2.Compose.Supply.TierLawFullLive
import ConLecheX86.F2.Prove.F9.FlushInstTheMAt
import ConLecheX86.F2.Prove.F9.MemoView
import ConLecheX86.Prove.F9.ClCheckJoinAssemble
import ConLecheX86.Prove.F9.ClCheckCapE
import ConLecheX86.Prove.F9.ClCheckCapTierLaw
import ConLecheX86.Prove.F9.PartFrontOutE
import ConLecheX86.Prove.F9.ClCheckCapAssemble
import ConLecheX86.Prove.F9.CapFlush
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F9.ClCheckCapTierLawSm
import ConLecheX86.Prove.Env.BlockRep
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86Text.Pa1
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.GenVarLemmas
import ConLecheX86.Prove.Kept.ModelGrow
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.F9.ClCheckCapOuterRetop
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.Prove.F9.IfaceWholeM
import ConLecheX86.M4a.ModelAt
import ConLecheX86.Prove.F0.LayoutMapInit
import ConLecheX86.Compose.Supply.InitAtEntry
import ConLecheX86.Compose.ValueFamilyM
import ConLecheX86.Prove.F9.FlushInstTheM
import ConLecheX86.Compose.FrPost.TwinCarry
import ConLecheX86.Prove.F9.VOutSmAt
import ConLecheX86.Compose.FrPost.FrameJ5
import ConLecheX86.Prove.Env.Fit
import ConLecheX86.FlushCone.Cap16.PromoteLawCM
import ConLecheX86.FlushCone.Cap16.PartEnvFacts
import ConLecheX86.FlushCone.Cap16.PartRetopEntry
import ConLecheX86.Hand.F2.Compose.ViewsR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Prove.F9.ClCheckCap (TierI TierLaw)
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2At)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.Supply.S5LawsAt (tiAtF f11At)

namespace ConLecheX86.F2.Compose.Supply.TwinApply

variable [XHost]

noncomputable def LAt (DFA : ∀ a : CallArgs, DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size))
    (a : CallArgs) : FlushI (MMi a).I :=
  ConLecheX86.F2.Prove.F9.FlushInst.theFlushCMAt (mapAtOf a).M
    (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M) ConLecheX86.F2.Compose.OuterFront.outer
    (mapAtOf a).Lw (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR (DFA a)

/-- The limit and count words of the three tables that forget, in the view of the flush record at the twin. -/
noncomputable def memoAt (DFA : ∀ a : CallArgs, DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size))
    (a : CallArgs) : ConLecheX86.F2.Prove.F9.FlushR.MemoSplit (LAt DFA a) :=
  ConLecheX86.F2.Prove.F9.FlushInst.theMemoCMAt (mapAtOf a).M
    (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M) ConLecheX86.F2.Compose.OuterFront.outer
    (mapAtOf a).Lw (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR (DFA a)

noncomputable def fullLawAtL (DFA : ∀ a : CallArgs, DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size))
    (a : CallArgs) (h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    TierLaw (MMi a).I (tiAtF a) (fun σ => σ) (fun _ => True) (LAt DFA a).LiveF
      (ConLecheX86.F2.Compose.Supply.S5LawsAt.roomZAt a) :=
  ConLecheX86.F2.Compose.Supply.S5LawsAt.fullLawAt (LAt DFA) a h
    (fun _σ _g _rs _r _hfr _hr hl hq =>
      ConLecheX86.F2.Prove.F9.ClCheckJoin.liveFW_of_QFull (f11At a)
        ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).Lw (mapAtOf a).M _ _ hl hq)

end ConLecheX86.F2.Compose.Supply.TwinApply
