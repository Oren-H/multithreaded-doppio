import ConLecheX86.F2.Compose.Supply.TwinApply
import ConLecheX86.F2.Compose.Supply.SmallLawAt

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.ClCheckCap (TierLaw retopSt tierOkSm topRoom)
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2At)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.Supply.S5LawsAt (tiCMAt)

namespace ConLecheX86.F2.Compose.Supply.TwinApply

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

noncomputable def smallLawAtL (DFA : ∀ a : CallArgs, DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size))
    (a : CallArgs) (h : ¬ ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw) :
    TierLaw (MMi a).I (tiCMAt a) (retopSt (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords)
      (tierOkSm (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M.arenaWords) (LAt DFA a).LiveF
      (ConLecheX86.F2.Compose.Supply.S5LawsAt.roomZAt a) :=
  ConLecheX86.F2.Compose.Supply.SmallLawAt.smallLawAt (LAt DFA) a h
    (fun _S _B _σ _g _g' _rs _r hl => hl)

end ConLecheX86.F2.Compose.Supply.TwinApply
