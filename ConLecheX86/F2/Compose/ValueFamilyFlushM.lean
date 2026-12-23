import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Prove.F9.FlushInstTheM
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F0.LayoutMap (full)
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2)

namespace ConLecheX86.F2.Compose.ValueM

/-- The map's arena is at most `2^32` units, at every call. -/
theorem arenaWords_le (a : CallArgs) : (mapAtOf a).M.arenaWords ≤ 2 ^ 32 :=
  Nat.le_trans (mapAtOf a).is.ok.words_le
    (by decide : ConLecheX86.F2.Model.Layout.C_ARENA_WORDS ≤ 2 ^ 32)

/-- **The flush value at a call**: `theFlushCM` at the map the call is read at, given the two declaration-step
facts at every call's limits. -/
noncomputable def LM [XHost] (DF : ∀ a : CallArgs, DeclFacts2 ((mapAtOf a).M.lim2 a.b.size)) (a : CallArgs) :
    ConLecheX86.Prove.F9.Flush.FlushI (IM a) :=
  ConLecheX86.F2.Prove.F9.FlushInst.theFlushCM (mapAtOf a).M
    (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M) ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).Lw
    (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR (DF a)

noncomputable abbrev LMc (DF : ∀ a : CallArgs, DeclFacts2 ((mapAtOf a).M.lim2 a.b.size)) :
    ∀ (a : CallArgs) [XHost], ConLecheX86.Prove.F9.Flush.FlushI (IMc a) :=
  fun a => LM DF a

end ConLecheX86.F2.Compose.ValueM
