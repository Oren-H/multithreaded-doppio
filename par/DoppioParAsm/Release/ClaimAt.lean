import DoppioParAsm.CutClaim
import ConLecheX86.F2.Compose.Supply.AcceptIdAt
import ConLecheX86.F2.Compose.Supply.HclImcMAt
import ConLecheX86.F2.Compose.Supply.TwinApply
import ConLecheX86.F2.Compose.ValueFamilyFlushM
import ConLecheX86.Hand.Own.PreludeBytes

/-!
# The claim at the release's own interface of a call

`rangeEnd_claim` holds at every interface of the release's kind. Here it is put at the one that the release's top theorem uses for a
call `a` (`MMi a` with the flush `LAt DFA a`), where the map of the memory, and with it `tier`, depends on the size of the work area.
-/

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt capAt_range arenaWords_le)
open ConLecheX86.F2.Compose.Supply.HclImcMAt
open ConLecheX86.F2.Compose.Supply.TwinApply (LAt)
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2 DeclFacts2At)

namespace Doppio.Par.Release

/-- The bytes of the built-in prelude, as con-leche has them. -/
abbrev preB : ByteArray := ConLeche.Frontend.builtinPreludeText.toUTF8

/-- **An exit 0 is the worker's claim, at the interface of the call `a`.** -/
theorem rangeEnd_at [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]
    (DF : ∀ a : CallArgs, DeclFacts2 ((mapAtOf a).M.lim2 a.b.size))
    (DFA : ∀ a : CallArgs, DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size)) (a : CallArgs) {lo hi : Nat}
    (h : RangeEndI (MMi a).I (LAt DFA a) (armTierAt a) (armOkAt a) (recordM3R ((mapAtOf a).M.lim2 a.b.size)) a.b a.pb lo hi) :
    RangeClaim preB a.b a.pb lo hi := by
  have e := ConLecheX86.Hand.Own.PreludeBytes.preludeText_bytes
  unfold preB
  rw [← e]
  refine rangeEnd_claim (M := (mapAtOf a).M) (L := (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR)
    ConLecheX86.Link.Renum.rdRen_links (capAt_range a).1 (capAt_range a).2 (arenaWords_le a)
    (ConLecheX86.F2.Link.initAt_store_eq ((mapAtOf a).M.lim2 a.b.size) (knotBodiesF2 ((mapAtOf a).M.lim2 a.b.size)) (mapAtOf a).M)
    (ConLecheX86.F2.Link.initAt_initOKL ((mapAtOf a).M.lim2 a.b.size) (knotBodiesF2 ((mapAtOf a).M.lim2 a.b.size)) (mapAtOf a).M)
    (LAt DFA a)
    (ConLecheX86.F2.Prove.F9.FlushInst.theFlushCM_keepAtF (mapAtOf a).M (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M)
      ConLecheX86.F2.Compose.OuterFront.outer (mapAtOf a).Lw (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR (DF a) (DFA a))
    (liveStep_flushWAt (DFA a) _ _ _ fun _ _ _ _ h => h.1) ?_ h
  by_cases hw : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw
  · exact .inr (armTierAt_full hw)
  · exact .inl ⟨armTierAt_small hw, fun σ hs => by rw [armOkAt_small hw] at hs; exact hs⟩

end Doppio.Par.Release

#print axioms Doppio.Par.Release.rangeEnd_at
