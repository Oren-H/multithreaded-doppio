module

public import Doppio.Headline.Safety
public import Doppio.Start.Lift

open Kraken.X64

public section

namespace Doppio

open ConLecheX86.Start

theorem step_of_stepSafe {f : File} {args : List (List UInt8)} {p0 p : Proc} {post : Proc → Prop}
    (h : stepSafe f args p0 p post) : step f p post := by
  unfold stepSafe at h
  unfold step
  cases hf : f.fetch p.m.pc with
  | none => simp only [hf] at h
  | some dn =>
    obtain ⟨d, next⟩ := dn
    cases d with
    | syscall => simp only [hf] at h ⊢; exact h.2
    | jcc cc dist => simp only [hf] at h ⊢; exact h
    | instr i => simp only [hf] at h ⊢; exact all_of_allP _ h

theorem eventually_step_of_safe {f : File} {args : List (List UInt8)} {p0 p : Proc} {Q : Proc → Prop}
    (h : Eventually (stepSafe f args p0) Q p) : Eventually (step f) Q p := by
  induction h with
  | done p hq => exact .done p hq
  | step p mid hs _ ih => exact .step p mid (step_of_stepSafe hs) ih

end Doppio
