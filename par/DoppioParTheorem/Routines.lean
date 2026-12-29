import DoppioParAsm.Closed.Whole
import DoppioParAsm.Release.ParseLeaves
import DoppioParTheorem.Closed
import ConLecheX86.Hand.Own.PinCarveV4Text
import ConLecheX86.Hand.Own.PinTieText
import ConLecheX86.Hand.Own.StrongTie
import ConLecheX86.F2.Roots.TieRodata

/-!
**NOT CHECKED BY LEAN YET: a draft, until this line is gone.**

# What the three routines of `doppio-par` do

`routines_do`: the hypothesis of `LayerPar.soundness_of` about `cl_parse`, `cl_fold` and `rg_cl_fold`, with nothing left to assume but that
Lean's words have 64 bits. It puts the theorem of step 5 (`cl_fold_claim_closed`), what the release's `cl_parse` leaves (`parse_leaves`)
and the release's step for its second call (`fold_leaves`), all three at the same parts, into `routinesDo_of`.
-/

open Kraken.X64

namespace Doppio.Par.Release

open X86WP (XHost)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Supply

/-- **The release's `cl_fold`, called with the memory that its `cl_parse` leaves**, accepts only what con-leche accepts. The same step as
`parse_leaves`, for the second call. -/
theorem fold_leaves (r : Rest) [Host] {k0 k1 : Nat} (hc : Code C k0) (hr : Code R k1) :
    ConLecheX86.Hand.Own.Weak.FoldStepAtW @ConLecheX86.Hand.Own.PinCells.CallInE (Between r k0 k1)
      (ConLecheX86.Hand.Own.Weak.FoldConclIn ConLecheX86.Hand.Own.Claim.ClaimOwn C R) C R k0 k1 :=
  (ConLecheX86.F2.Compose.C.foldSteps_of_conclS _
    (ConLecheX86.F2.Compose.C.sketchS _ ConLecheX86.F2.Walk.Parse.parseWalkF2
      (ConLecheX86.F2.Compose.TopB.retry_DFA df dfa ConLecheX86.F2.Prove.F0.EntryLayoutX.entry_layout_x_join_meets (drvFold_at r) r.side r.keeps)
      (ConLecheX86.F2.Compose.FrPost.AreasSupply.hT_areas _ _ (fun _ _ _ _ _ _ _ => rfl)))
    k0 k1 hc hr).1

end Doppio.Par.Release

namespace Doppio.Par.Theorem

open ConLecheX86.Hand.Own.PinText (pnWords)
open ConLecheX86.Hand.Own.StrongCarve ConLecheX86.Hand.Own.PinTieText ConLecheX86.F2.Roots.TieRodata
open Doppio.Par.Link Doppio.Par.Release

/-- The pin bytes that the text holds. -/
abbrev pinBytes : ByteArray := blockBuf pnWords

theorem pin_image : ConLecheX86.Hand.Own.TopStrong.PinImage pinBytes C R :=
  ConLecheX86.Hand.Own.StrongTie.pinImage_of_tie (blockBuf_size pinTie)
    (dup_of_carve rodata_data_f2 ConLecheX86.Hand.Own.PinCarve.V4.hsplit (hn_of_tie pinTie))
    (inImg_of_carve rodata_data_f2 ConLecheX86.Hand.Own.PinCarve.V4.hsplit (hn_of_tie pinTie))

theorem entry_in : EntryR.code <:+: workerText := by rw [Text.entryCode_eq_text]; decide +kernel
theorem kind_in : kindCode <:+: workerText := by rw [Text.kindCode_eq_text]; decide +kernel
theorem gate_in : GateR.code <:+: workerText := by rw [Text.gateCode_eq_text]; decide +kernel
theorem step_in : StepR.code <:+: workerText := by rw [Text.stepCode_eq_text]; decide +kernel
theorem fold_text_in : FoldR.codeR <:+: workerText := by rw [Text.foldCode_eq_text]; decide +kernel

/-- **What the routines do.** -/
theorem routines_do (h64 : System.Platform.numBits = 64) : RoutinesDo C workerText R ConLecheX86.Check.PureAcceptsOwn :=
  routinesDo_of pin_image (blockBuf_pins pinTie) (fun k0 k1 => Between (rest h64) k0 k1)
    (fun _ _ hc hr => parse_leaves (rest h64) hc hr)
    (fun _ _ hc hr => fold_leaves (rest h64) hc hr)
    (fun _ _ hc hr a t E hw lo hi F ra hcall hg =>
      @cl_fold_claim_closed h64 workerText (moreCode (ConLecheX86.Engine.xhostOf C R _ _ a t) E) hw _ _ hc hr
        entry_in kind_in gate_in step_in fold_text_in _ _ _ _ _ _ hcall hg)

end Doppio.Par.Theorem

#print axioms Doppio.Par.Theorem.routines_do
