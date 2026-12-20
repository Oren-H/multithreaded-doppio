module

public import Leap.Start.Os

/-!
# A run of Kraken's steps is a run of the process

The statements of the checker are about runs of the checked step (`V2.step1P`); a stretch of the start code between
two calls is a run of Kraken's step (`step1`); the theorem of the start code is about runs of the process
(`sysStep`). This module joins them:

* `eventually_step1_of_checked`: a run of the checked step is a run of Kraken's step (a checked step is Kraken's
  step with its access requests checked besides).
* `sys_of_step1`: a run of Kraken's step, continued by runs of the process from its end states, is a run of the
  process: Kraken's step does not run at the address of a routine of `os.s` (`OsEntries.noStep`), so no state of
  the run is at one.
* `sys_call`: at the address of a routine, the routine's call is a step of the process.

The three hold for every file system `fs` and every monitor `may` of `sysStep`.
-/

public section

namespace ConLecheX86.Start

open ConLecheX86.Check

/-- A checked outcome is an outcome. -/
theorem all_of_allP {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {post : MachineState → Prop}
    (eff : Effects) : V2.AllP Rd Wr Ex post eff → Kraken.Effects.All post eff := by
  induction eff with
  | done a => exact id
  | unimplemented _ => exact id
  | gp_unaligned _ _ => exact id
  | divide_error => exact id
  | unaligned_sp _ => exact id
  | nonmem_load _ _ _ _ _ => exact id
  | nonmem_store _ _ _ _ _ => exact id
  | undefined cont ih => exact fun h v => ih v (h v)
  | require_read_access r cont ih => exact fun h => ih () h.2
  | require_write_access r cont ih => exact fun h => ih () h.2
  | require_exec_access p cont ih => exact fun h => ih () h.2

/-- A run of the checked step is a run of Kraken's step. -/
theorem eventually_step1_of_checked {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {e : Executable}
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually (V2.step1P Rd Wr Ex e) Q s) :
    Eventually (step1 e) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid ht _ ih => exact .step s mid (all_of_allP _ ht) ih

variable [Host] (image : Nat → Prop) (fs : List UInt8 → ByteArray → Prop) (may : List UInt8 → Prop)

/-- A run of Kraken's step, continued from its end states, is a run of the process. -/
theorem sys_of_step1 (E : OsEntries) {Q : MachineState → Prop} {s : MachineState} {file : OpenFile}
    {post : Proc → Prop} (h : Eventually (step1 Host.exe) Q s)
    (hQ : ∀ m, Q m → Eventually (sysStep image fs may) post ⟨m, file⟩) :
    Eventually (sysStep image fs may) post ⟨s, file⟩ := by
  induction h with
  | done s hq => exact hQ s hq
  | step s mid ht _ ih =>
    refine .step _ (fun p => mid p.m ∧ p.file = file) (Or.inr ⟨?_, ?_⟩) ?_
    · intro c hc
      exact E.noStep c s.data mid (hc ▸ ht)
    · have e : (fun m' : MachineState => mid m' ∧ file = file) = mid :=
        funext fun _ => propext ⟨And.left, fun h => ⟨h, rfl⟩⟩
      show step1 Host.exe s (fun m' : MachineState => mid m' ∧ file = file)
      rw [e]
      exact ht
    · rintro ⟨m, f⟩ ⟨hm, rfl⟩
      exact ih m hm

/-- At the address of a routine of `os.s`, its call is a step of the process. -/
theorem sys_call (E : OsEntries) (c : OsCall) {d : MachineData} {file : OpenFile} {post : Proc → Prop}
    (h : osCall image fs may c ⟨⟨d, entry c⟩, file⟩ (Eventually (sysStep image fs may) post)) :
    Eventually (sysStep image fs may) post ⟨⟨d, entry c⟩, file⟩ :=
  .step _ _ (Or.inl ⟨c, rfl, fun c' hc' => (E.distinct c c' hc').symm, h⟩) fun _ => id

end ConLecheX86.Start
