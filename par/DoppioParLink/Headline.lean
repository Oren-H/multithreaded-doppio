import DoppioParLink.File
import DoppioParLink.Fold
import Doppio.Model

/-!
# The statement about the bytes of `doppio-par`, and what is still missing for it

* `LayerPar.soundness_of`: **`SoundnessPar` of a program file**, from its bytes (`LayerPar`) and what the routines do (`RoutinesDo`);
* `routinesDo_of`: `RoutinesDo`, from the theorems about the routines in the form in which step 5 and the release have them.

**Nothing here says that `doppio-par` is verified.** Two things are missing, both named in `PLAN-parallel.md`, step 6c: the `LayerPar` of the
binary, which has to be generated from it and checked by Lean's kernel, and the file that puts step 5's and the release's theorems into
`routinesDo_of`.
-/

open Kraken.X64

namespace Doppio.Par.Link

open ConLecheX86.Check ConLecheX86.Hand.Own.Claim ConLecheX86.Hand.Own.Weak ConLecheX86.Hand.Own.PinCells ConLecheX86.Hand.Own.TopStrong
open Doppio.Par.Fork (WORKER_ENTRY)

/-- **The theorem about a file with a `LayerPar`**: its SHA-256 is `digest`, its text is closed and has the three entries that the start code calls,
its routines do what `RoutinesDo` says, and `good` of the input means that con-leche's plain checking function accepts it. -/
theorem LayerPar.soundness_of.{w} {f : File} {code extra ro : Program} (Λ : LayerPar f (code ++ extra) ro) {digest : Nat}
    (hsha : f.sha256 = digest) (hC : ClosedText (code ++ extra) ro)
    (hparse : V2.PARSE_ENTRY ∈ Kraken.Program.labels (code ++ extra)) (hfold : V2.FOLD_ENTRY ∈ Kraken.Program.labels (code ++ extra))
    (hworker : WORKER_ENTRY ∈ Kraken.Program.labels (code ++ extra))
    {good : ByteArray → Prop} (h : RoutinesDo code extra ro good) (hgood : ∀ b, good b → PureAcceptsOwn b) :
    SoundnessPar.{w} f digest := by
  refine ⟨hsha, Λ.entry_exists, fun args p hp => ?_⟩
  refine eventually_weaken _ _ _ _ ?_ (Λ.runs (Λ.chain hC hparse hfold hworker) h hp)
  rintro q ⟨status, he, hok⟩
  refine ⟨status, he, fun h0 => ?_⟩
  obtain ⟨name, fd, b, hname, hin, hb⟩ := hok h0
  obtain ⟨pre, hpre, r, env, hr, hc⟩ := hgood b hb
  obtain ⟨r', hr', hV⟩ := Model.file_of_checkDeclsPure hr hc
  obtain rfl : r = r' := Except.ok.inj (hr.symm.trans hr')
  exact ⟨name, fd, b, hname, hin, r, hr, ⟨pre, env, hpre, hc⟩, hV⟩

/-- **What the routines do, from what is proved of them.** `Pb` are the text's own pin bytes; `Inv` is what `cl_parse` leaves
(`Release.Between`). `hparse` is `Release.parse_leaves`, `hworker` is `Release.cl_fold_claim_closed`, `hfold` is the release's theorem about its
second call. -/
theorem routinesDo_of {Pb : ByteArray} {code extra ro : Program} (hI : PinImage Pb code ro) (hpins : PinsOwn Pb)
    (Inv : ∀ [Host], Nat → Nat → CallArgs → List (BitVec 8) → Prop)
    (hparse : ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
      ParseStepAtW @CallInE (ParseConclIn (Inv k0 k1) code ro) code ro k0 k1)
    (hfold : ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
      FoldStepAtW @CallInE (Inv k0 k1) (FoldConclIn ClaimOwn code ro) code ro k0 k1)
    (hworker : ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
      FoldClaim ConLeche.Frontend.builtinPreludeText.toUTF8 (Inv k0 k1) code extra ro k0 k1) :
    RoutinesDo code extra ro PureAcceptsOwn := by
  intro _ k0 k1 hc hr
  have hc0 : Code code k0 := (List.IsInfixAt.append hc).1
  exact ⟨_, _, parseStep_of hI hc0 hr (hparse k0 k1 hc0 hr), foldStep_of hI hpins hc0 hr (hfold k0 k1 hc0 hr),
    workerStep_of hI hc hr (hworker k0 k1 hc0 hr), all_of hpins⟩

end Doppio.Par.Link

#print axioms Doppio.Par.Link.LayerPar.soundness_of
#print axioms Doppio.Par.Link.routinesDo_of
