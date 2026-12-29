import X86Arm.Joint
import Doppio.Start.Whole
import X86ArmRelease.Statement

/-!
# What the exit status 0 of the AArch64 process means

`process_of`: IF the two-call statement of the release holds of a checker's text, then every run of the process of the
program that `translateWhole` makes of the release's start code and that text ends at its `exit`, with one of the four
answers or 125, and with 0 only if the file that the command line names was read to its end and con-leche's checking
function accepts its bytes. The premise is what the release proves; `Final.lean` puts it in.
-/

namespace X86Arm.Release

open Kraken (WellFormedLayout Layout)
open Kraken.X64 (Host)
open ConLecheX86.Start ConLecheX86.Check ConLecheX86.Check.Strong

/-- **The statement about the AArch64 program `q` of the whole process.** `Entry`, `procStep` and `AtExit` are in
`X86Arm/System.lean`: how Linux starts the program, one step of the process (Kraken's step, or the contract of the
operating system at an `svc`), and its end. -/
def ArmProcess (q : AProg) : Prop :=
  ∀ [WellFormedLayout q], Four q → ∀ (args : List (List UInt8)) (p : X86Arm.Proc), X86Arm.Entry q args p →
    Eventually (procStep q (OwnSet q)) (fun p => AtExit q p ∧
      (p.m.data.regs.X0.toNat < 4 ∨ p.m.data.regs.X0.toNat = 125) ∧
      (p.m.data.regs.X0.toNat = 0 → ∃ name fd b, fileArg (args.drop 1) = some name ∧
        p.input = some ⟨name, fd, b, true⟩ ∧ PureAcceptsOwn b)) p

theorem process_of {code ro : XProg} (h : TwoStepStatementOf code ro) (h64 : System.Platform.numBits = 64)
    {live : Nat → Live} {L : LabelLive} {q : AProg}
    (hq : translateWhole live L ConLecheX86.Text.Start.code ConLecheX86.Text.Start.rodata code ro = some q) :
    ArmProcess q := by
  intro l h4 args p he
  have := process_arm hq (fun d hd a e => by
      subst e; cases List.all_eq_true.mp h.1.formsNamed _ hd) h4 he
    (Q := fun st inp => (st.toNat < 4 ∨ st.toNat = 125) ∧ (st.toNat = 0 →
      Accepts ⟨fun name => fileArg (args.drop 1) = some name, PureAcceptsOwn⟩ inp)) ?_
  · refine eventually_weaken _ _ _ _ ?_ this
    rintro p ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun h0 => ?_⟩
    obtain ⟨⟨name, fd, b, ended⟩, e, he, hn, hg⟩ := h3 h0
    obtain rfl : ended = true := he
    exact ⟨name, fd, b, hn, e, hg⟩
  · rintro ⟨prog, L⟩ k0 k1 hp P
    obtain rfl : prog = _ := hp
    obtain ⟨himg, hI, hm, hoff⟩ := P.data
    exact start_ends_of (good := PureAcceptsOwn) _ _ P.entries P.inCode P.inRo P.own h.2.2.2.1 h64 himg hI _ args
      { pc := rfl
        df := rfl
        aligned := he.aligned
        stack := fun x hx => (he.stack x hx).1
        stackApart := fun x hx => (he.stack x hx).2
        tablesIn := hm
        tablesOff := hoff
        argv := he.argv
        input := rfl }

#print axioms process_of

end X86Arm.Release
