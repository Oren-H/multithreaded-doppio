module

public import ConLecheX86.Check.Statement2

@[expose] public section

namespace ConLecheX86.Check.V2.FirstReturn

open Kraken (Labels WellFormedLayout Layout)
open ConLecheX86.Check ConLecheX86.Check.V2

variable [Host]

/-- An execute request that `ExecIn` admits starts at an address of the written `.text`. -/
theorem inText_of_execIn {code : Program} {k0 : Nat} {p : Std.Rco Int64} (h : ExecIn code k0 p) :
    InText code k0 p.lower := by
  obtain ⟨off, len, hle, hlt, hlo, -⟩ := h
  exact ⟨off, by omega, hlo⟩

/-- **Kraken's directives at an address outside the `.text`, under v2's checked step.** A list of directives,
each data directive at the size Kraken's layout gives it, at a `pc` outside the `.text`: a label or an empty data
directive passes on at the same `pc` with the same state, a data directive of positive size stops
(`unimplemented`), and an instruction would need its execute span (which starts at `pc`) inside the `.text`. So
the checked run either stops or reaches the continuation at the same `pc` with the same state. -/
theorem allP_interp_outside [Labels] {Rd Wr : Nat → Prop} {code : Program} {k0 : Nat}
    (post : MachineState → Prop) (ret : Int64 → MachineData → Effects) :
    ∀ (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64), ¬ InText code k0 pc →
      (∀ c ∈ ds, isInstrDir c.directive = false → c.size = minSize c.directive) →
      AllP Rd Wr (ExecIn code k0) post (Directives.interp ds s pc ret) →
      AllP Rd Wr (ExecIn code k0) post (ret pc s)
  | [], s, pc, _, _, h => by simpa [Directives.interp] using h
  | ⟨d, sz⟩ :: ds, s, pc, hout, hds, h => by
    have hsz := hds ⟨d, sz⟩ List.mem_cons_self
    have ih := allP_interp_outside (Rd := Rd) (Wr := Wr) post ret ds s pc hout (fun c hc => hds c (List.mem_cons_of_mem _ hc))
    dsimp only at hsz
    cases d with
    | instr i =>
      simp only [Directives.interp, Directive.interp, Instr.interp, AllP] at h
      exact absurd (inText_of_execIn h.1) hout
    | label _ =>
      have hsz := hsz rfl
      simp only [minSize] at hsz
      subst hsz
      simp only [Directives.interp, Directive.interp] at h
      apply ih
      simpa using h
    | byteArray bs =>
      have hsz := hsz rfl
      simp only [minSize] at hsz
      subst hsz
      by_cases hb : bs.size = 0
      · simp only [Directives.interp, Directive.interp, ByteArray.isEmpty, hb] at h
        apply ih
        simpa using h
      · simp [Directives.interp, Directive.interp, ByteArray.isEmpty, hb, AllP] at h
    | word n e =>
      cases n with
      | zero =>
        have hsz := hsz rfl
        simp only [minSize] at hsz
        subst hsz
        simp only [Directives.interp, Directive.interp] at h
        apply ih
        simpa using h
      | succ n => simp [Directives.interp, Directive.interp, AllP] at h

/-- Every data directive or label at an address of the host's layout has the size Kraken's layout gives it. -/
theorem dataSize_at (pc : Int64) :
    ∀ c ∈ Host.exe.directivesAtAddress pc, isInstrDir c.directive = false → c.size = minSize c.directive := by
  intro c hc hni
  obtain ⟨i, rfl, -⟩ := @Kraken.Program.mem_directivesAtAddress _ _ Host.prog Host.layout.toLayout _ _ hc
  dsimp only at hni ⊢
  unfold Layout.size
  rw [List.getElem?_eq_getElem i.isLt]
  revert hni
  cases Host.prog[i] with
  | instr _ => exact fun h => Bool.noConfusion h
  | label _ => exact fun _ => rfl
  | byteArray _ => exact fun _ => rfl
  | word _ _ => exact fun _ => rfl

/-- **At an address outside the `.text`, v2's checked step has no successor but the state itself.** -/
theorem callStep_at_outside {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData}
    {s : MachineState} (hout : ¬ InText code k0 s.pc) {post : MachineState → Prop}
    (h : callStep code ro k0 k1 a t s post) : post s := by
  unfold callStep step1P Executable.step at h
  dsimp only at h
  exact @allP_interp_outside _ Host.exe.labels _ _ code k0 post (fun pc s => .done ⟨s, pc⟩) _ s.data s.pc hout
    (dataSize_at s.pc) h

/-- **v2's "eventually a return" in a placement is that placement's "the first state back at `ra` is a
return"**, for a return address outside the `.text`. -/
theorem firstReach_of_eventually {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData} {ra : Int64}
    {P : MachineState → Prop} (hP : ∀ s, P s → BackAt ra t s) (hout : ReturnOutside code k0 ra)
    {s : MachineState} (h : Eventually (callStep code ro k0 k1 a t) P s) :
    FirstReach (callStep code ro k0 k1 a t) (BackAt ra t) P s := by
  induction h with
  | done s hp => exact .done s (hP s hp) hp
  | step s mid hstep _ ih =>
    by_cases hpc : s.pc = ra
    · exact ih s (callStep_at_outside (hpc ▸ hout) hstep)
    · exact .step s mid (fun hb => hpc hb.1) hstep ih

end ConLecheX86.Check.V2.FirstReturn

namespace ConLecheX86.Check

open ConLecheX86.Check.V2.FirstReturn

end ConLecheX86.Check
