import X86ArmRelease.File
import Doppio.Model

/-!
# The statement about a program file for AArch64, in the words of the release's theorem

`ArmSoundness f digest` is `Doppio.Soundness` (`Doppio/Headline/Statement.lean`) with the AArch64 process in the place of
the x86-64 one: `Started`, `step` and `Exits` of `X86Arm/Bytes/Process.lean`. Read them, the decoder
(`X86Arm/Bytes/Decode.lean`) and what they import before it.

`soundness_of` proves it of a file `f`, given four things: the release's two-call statement of the checker's text (the
release proves it), the program that the translator makes of that text, a computation that finds that program in the
bytes of the file, and the place of the file's segments. NOTHING HERE SAYS THAT THEY HOLD OF `arm/bin/doppio-arm`: the
computations have been run as compiled code and not by Lean's kernel.
-/

namespace X86Arm.Release

open Doppio (File)
open ConLecheX86.Start ConLecheX86.Check ConLecheX86.Check.Strong
open X86Arm.Bytes (Started Exits)
open ConLeche
open ConLeche.Frontend (parseChunks)

universe w

/-- **The program file `f`, whose SHA-256 is `digest`, run on AArch64, answers 0 only for a file that has a model.** The
three parts are those of `Doppio.Soundness`. -/
def ArmSoundness (f : File) (digest : Nat) : Prop :=
  f.sha256 = digest ∧
  (∀ args : List (List UInt8),
    (∀ a ∈ args, 0 ∉ a) → args.length < 2 ^ 32 → (args.map List.length).sum < 2 ^ 32 →
    ∃ p, Started f args p) ∧
  (∀ (args : List (List UInt8)) (p : X86Arm.Proc), Started f args p →
    Eventually (Bytes.step f)
      (fun q => ∃ status, Exits f q status ∧
        (status = 0 → ∃ name fd b,
          fileArg (args.drop 1) = some name ∧ q.input = some ⟨name, fd, b, true⟩ ∧
          ∃ r, parseChunks [b] = .ok r ∧
            (∃ pre env, Frontend.builtinPreludeE = .ok pre ∧
              checkDeclsPure .verified (pureOps .verified) natOpPinSets
                (Frontend.preparePrelude pre r.decls).toList = .ok env) ∧
            ∀ (V : Type w) [SetTheory V],
              (∃ model, IsModel V model (· ∈ constantsOf r.decls.toList)) ∧
              ∀ c ∈ constantsOf r.decls.toList, c.type ≠ .const falseName [] ∧ c.type ≠ .const emptyName []))
      p)

/-- **The theorem about a program file for AArch64**, from the release's statement about the checker's text and three
facts about the file: it holds the translated program, its segments lie one after the other, and its SHA-256. -/
theorem soundness_of_holds {code ro : XProg} (h : TwoStepStatementOf code ro) (h64 : System.Platform.numBits = 64)
    {live : Nat → Live} {L : LabelLive} {q : AProg}
    (hq : translateWhole live L ConLecheX86.Text.Start.code ConLecheX86.Text.Start.rodata code ro = some q)
    {f : File} {lab pos} (hh : Bytes.Holds f q lab pos) (ho : Bytes.inOrder f.loaded = true) {digest : Nat}
    (hd : f.sha256 = digest) : ArmSoundness.{w} f digest := by
  obtain ⟨o1, o2⟩ := Bytes.inOrder_sound ho
  refine ⟨hd, started_exists f o1 o2, fun args p hp => ?_⟩
  refine eventually_weaken _ _ _ _ ?_ (file_of h h64 hq hh args p hp)
  rintro p ⟨status, he, hok⟩
  refine ⟨status, he, fun h0 => ?_⟩
  obtain ⟨name, fd, b, hname, hin, pre, hpre, r, env, hr, hc⟩ := hok h0
  obtain ⟨r', hr', hV⟩ := Doppio.Model.file_of_checkDeclsPure hr hc
  obtain rfl : r = r' := Except.ok.inj (hr.symm.trans hr')
  exact ⟨name, fd, b, hname, hin, r, hr, ⟨pre, env, hpre, hc⟩, hV⟩

/-- The same, where the first fact is a computation (`Bytes.check`), the one that `x86arm --check` runs. -/
theorem soundness_of {code ro : XProg} (h : TwoStepStatementOf code ro) (h64 : System.Platform.numBits = 64)
    {live : Nat → Live} {L : LabelLive} {q : AProg}
    (hq : translateWhole live L ConLecheX86.Text.Start.code ConLecheX86.Text.Start.rodata code ro = some q)
    {f : File} {m} (hc : Bytes.check f q m = true) (ho : Bytes.inOrder f.loaded = true) {digest : Nat}
    (hd : f.sha256 = digest) : ArmSoundness.{w} f digest := by
  obtain ⟨pos, hh⟩ := Bytes.check_sound hc
  exact soundness_of_holds h h64 hq hh ho hd

#print axioms soundness_of_holds
#print axioms soundness_of

end X86Arm.Release
