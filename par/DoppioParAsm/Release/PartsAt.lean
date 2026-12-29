import DoppioParAsm.PartsMore
import DoppioParAsm.Release.FoldAt
import DoppioParAsm.Release.ClaimAt
import DoppioParAsm.Release.Second
import ConLecheX86.F2.Again.AroundText
import ConLecheX86.F2.Compose.PartsDFA
import ConLecheX86.F2.Compose.RetryDFA
import ConLecheX86.F2.Compose.Supply.FoldTieAt
import ConLecheX86.F2.Prove.F0.EntryLayoutXText

/-!
# The release's own parts, beside more code

The parts that the release's top theorem uses (`partsInOfDFA`, `ConLecheX86/F2/Compose/PartsDFA.lean`), at a host in which more code than
the release's may be executed, and what the two tries of a worker need of them (`FirstAt`, `LaterAt`): the call of `cap_tiers` at the
cut view, the access facts at the narrowed host, the two loops, and the claim.

Three things that the release proves in files not imported here are gathered in `Rest`.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk Code)
open ConLecheX86.Compose (HostOf hostOf_narrow)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt)
open ConLecheX86.F2.Compose.Supply
open ConLecheX86.F2.Compose.Values
open ConLecheX86.F2.Compose.Supply.HclImcMAt
open ConLecheX86.F2.Compose.Supply.TwinApply (LAt memoAt startsAt risesAt)
open ConLecheX86.F2.Compose.HostT ConLecheX86.F2.Compose.HostT2
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2 DeclFacts2At)
open ConLecheX86.F2.Again ConLecheX86.F2.Again.Narrow
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open Doppio.Par.EntryR (cutOK_of)

namespace Doppio.Par.Release

/-- **What is taken from the release as a hypothesis here.** Each of the three is a theorem of the release, in files that this library
does not import: `given`, the contracts of the checker proper (`GClosedKC.g_closedKC`); `side` and `keeps`, the front `fr_main` and what
its answer says of the memory (`TopBF.fRec2P`, `TopBF.hfr2_fRec2P`). -/
structure Rest where
  given : ∀ [XHost] [HostOf C R] (a : CallArgs), RestIMc.Given (mapAtOf a) a.b.size
  side : ∀ (k0 k1 : Nat) [XHost] [HostOf C R], Code C k0 → Code R k1 → FrSideM k0 k1
  keeps : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] (hc : Code C k0) (hr : Code R k1), Hfr2M k0 k1 (side k0 k1 hc hr)

theorem df [XHost] : ∀ a : CallArgs, DeclFacts2 ((mapAtOf a).M.lim2 a.b.size) :=
  ConLecheX86.F2.Compose.ValueM.dfAt BelowAll.belowHyps2_all

/-- **The release's own loop** at the interface of a call, as its top theorem has it. -/
theorem drvFold_at (r : Rest) [XHost] [HostOf C R] (a : CallArgs) :
    (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (MMi a).I (LAt dfa a)).Meets 0 (Kraken.Labels.label! "drv_fold") :=
  HclImcMAt.fold_twinAt (ro := R)
    (fun a => fun [XHost] => ConLecheX86.F2.Compose.ValueM.LMc df a) (fun a => fun [XHost] => LAt dfa a) (fun a => fun [XHost] => memoAt dfa a)
    (fun a => fun [XHost] => ConLecheX86.F2.Prove.F9.Cur.curLaws_at (mapAtOf a).M _ _ (mapAtOf a).Lw _ (dfa a))
    (fun a => fun [XHost] => startsAt dfa a) (fun a => fun [XHost] => risesAt dfa a)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (PayHstepB.hstep_d PinListX.hP_closed (DeclStepOf.hgate_of (fun V => KeepsDeclClosedA.keepsDecl_AW_closed_binder V) (fun a => r.given a)))
    (fun a => ConLecheX86.F2.Prove.Cap16.FlushAll.flushC_meets_capFlush_DF df (HpadsClosed.hpads_closed _) a) a

section
variable {k0 k1 : Nat}

/-- **The release's parts**, at a host of the release's text. -/
noncomputable def ownIn (r : Rest) (h : XHost) [HostOf C R] (S : ConLecheX86.F2.Flush.Tiers.SecondRun) (hc : Code C k0) (hr : Code R k1) : PartsInM k0 k1 :=
  partsInOfDFA df dfa ConLecheX86.F2.Prove.F0.EntryLayoutX.entry_layout_x_join_meets (drvFold_at r) (r.side k0 k1 hc hr) (r.keeps k0 k1 hc hr)

/-- The same parts, beside more code. -/
noncomputable def own (r : Rest) (h : XHost) [HostOf C R] (E : Std.Rco Int64 → Prop) (S : ConLecheX86.F2.Flush.Tiers.SecondRun) (hc : Code C k0) (hr : Code R k1) :
    @PartsF2 S (moreCode h E) C R k0 k1 :=
  partsMore h E (ownIn r h S hc hr).parts

/-- **The call of `cap_tiers` at the cut view**, at the release's parts. -/
noncomputable def cutAt [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun] (p : PartsInM k0 k1) (n : Nat) : CutTiers p.parts n :=
  cutTiers_of p.parts n (ConLecheX86.F2.Flush.Tiers2Pin.cap_tiers_meets_f2 (ro := R)) p.TI p.AI (fun _ => rfl) p.hE p.hAcc
    (fun _ h => Nat.le_trans (by decide) (show ConLecheX86.F2.Model.Layout.W_SMALL_MIN ≤ _ from h)) p.TL
    (fun a q hq he g' hg => entails_trans (p.hT a q hq he g' hg) (pure_elim fun h =>
      Entails.pure_right ⟨h, (p.hcur a q.σ0 q.rs hq.1).1, (p.hcur a q.σ0 q.rs hq.1).2 g'⟩ (Entails.refl _))) p.hFp

/-- A cut call, beside more code. -/
def cutMore {S : ConLecheX86.F2.Flush.Tiers.SecondRun} (h : XHost) (E : Std.Rco Int64 → Prop) {P : @PartsF2 S h C R k0 k1} {n : Nat} (T : @CutTiers h S C R k0 k1 P n) :
    @CutTiers (moreCode h E) S C R k0 k1 (partsMore h E P) n :=
  @CutTiers.mk (moreCode h E) S C R k0 k1 (partsMore h E P) n T.C T.c T.y T.F (meets_moreCode h E T.meets) T.pre T.args T.acc T.ends T.post

end

end Doppio.Par.Release
