import DoppioParStart.Step
import Doppio.Headline.Bridge
import Doppio.Binary.ProcessRun

/-!
# A run of the start code's steps is a run of the bytes

`DoppioParStart/Step.lean` has the calls of `os_clone`, `os_wait4` and `os_prctl` as one step each; `DoppioParOs/Contract.lean` has the bytes:
`movl $N, %eax`, then the `syscall`, then `retq`. Here: when the file `f` holds the program (`FileRuns`), a run of the first is a run of the second,
for a child (`child_run`) and for the parent (`parent_run_file`).

The two differ in where a child begins: there behind the `syscall`, here behind the `retq` of its `os_clone`. So the children of the two
parents are not the same states but correspond (`KidRel`): what holds of all runs from the one holds of all runs from the other, and with this what
`wait4` may report of the one it may report of the other (`reported_of`).

The contract of the three calls is taken, not proved.
-/

open Kraken.X64

namespace Doppio.Par.Link

open Doppio.Machine (movEax retq run_movEax run_retq)
open ConLecheX86.Start
open Doppio.Par.Fork (NewCall entryNew kidStep parentStep prctlCall cloneCall waitCall Reported)

/-- The numbers of the three new calls. -/
def newNumber : NewCall → Nat
  | .clone => cloneNumber
  | .wait4 => wait4Number
  | .prctl => prctlNumber

/-- **The file `f` runs the program of the host**: a run of the steps with the first six calls is a run of the file; from `os_exit` the
process comes to its exit; and at the address of each new routine there are its three instructions. -/
structure FileRuns [Host] (f : File) : Prop where
  sys : ∀ {p : Proc} {Q : Proc → Prop}, Eventually (sysStep f.image) Q p → Eventually (step f) Q p
  exit : ∀ {p : Proc}, Exited p → Eventually (step f) (fun q => Exits f q (p.m.data.regs.rdi.toNat % 256) ∧ q.input = p.input) p
  new : ∀ c : NewCall, ∃ a1 a2 a3, f.fetch (entryNew c) = some (movEax (Int64.ofNat (newNumber c)), a1) ∧
    f.fetch a1 = some (.syscall, a2) ∧ f.fetch a2 = some (retq, a3)

/-- The data after `movl $n, %eax`. -/
def withRax (d : MachineData) (n : Nat) : MachineData :=
  { d with regs := { d.regs with rax := UInt64.ofBitVec (((Int64.ofNat n).toBitVec.truncate 32).zeroExtend 64) } }

theorem withRax_number (d : MachineData) (c : NewCall) : (withRax d (newNumber c)).regs.rax.toNat = newNumber c := by
  have h : ∀ c : NewCall, (UInt64.ofBitVec (((Int64.ofNat (newNumber c)).toBitVec.truncate 32).zeroExtend 64)).toNat = newNumber c := by
    intro c
    cases c <;> decide
  exact h c

section
variable {f : File}

theorem step_mov {d : MachineData} {pc a : Int64} {inp : Option Input} {n : Nat} (h : f.fetch pc = some (movEax (Int64.ofNat n), a)) :
    step f ⟨⟨d, pc⟩, inp⟩ (fun q => q = ⟨⟨withRax d n, a⟩, inp⟩) := by
  unfold step
  simp only [h]
  exact (run_movEax (Int64.ofNat n) ⟨d, pc⟩ a fun m => (⟨m, inp⟩ : Proc) = ⟨⟨withRax d n, a⟩, inp⟩).mpr rfl

theorem step_ret {d : MachineData} {pc a ra : Int64} {inp : Option Input} (h : f.fetch pc = some (retq, a)) (hra : RetAddr d ra) :
    step f ⟨⟨d, pc⟩, inp⟩ (fun q => q = ⟨⟨{ d with regs := { d.regs with
      rsp := UInt64.ofBitVec (d.regs.rsp.toBitVec + 8#64) } }, ra⟩, inp⟩) := by
  unfold step
  simp only [h]
  exact (run_retq ⟨d, pc⟩ a (fun m => (⟨m, inp⟩ : Proc) = _) ra hra).mpr rfl

/-- A step with a weaker conclusion. -/
theorem step_mono {p : Proc} {post post' : Proc → Prop} (h : step f p post) (hq : ∀ q, post q → post' q) : step f p post' := by
  unfold step at h ⊢
  split at h
  · exact h
  · rename_i next hf
    obtain ⟨c, hc, hk⟩ := h
    exact ⟨c, hc, Doppio.Machine.kernel_mono (fun _ _ _ hp rcx r11 fl z => hq _ (hp rcx r11 fl z)) hk⟩
  · exact hq _ h
  · exact Doppio.Machine.all_mono (fun _ hm => hq _ hm) _ h

/-! ## The child -/

/-- A run of a single process is a run of a child. -/
theorem child_of_step {p : Proc} {Q : Proc → Prop} (h : Eventually (step f) Q p) : Eventually (childStep f) Q p := by
  induction h with
  | done p hq => exact .done p hq
  | step p mid hs _ ih => exact .step p mid (.inl hs) ih

/-- **A run of the child's steps is a run of the child's bytes.** -/
theorem child_run [Host] (R : FileRuns f) {p : Proc} {Q : Proc → Prop} (h : Eventually (kidStep f.image) Q p) :
    Eventually (childStep f) Q p := by
  induction h with
  | done p hq => exact .done p hq
  | step p mid hs _ ih =>
    rcases hs with hs | ⟨hpc, hdi, hsi, ra, hra, hpost⟩
    · exact eventually_trans _ _ _ _ (child_of_step (R.sys (.step p mid hs fun q hq => .done q hq))) ih
    · obtain ⟨⟨d, pc⟩, inp⟩ := p
      dsimp only at hpc hdi hsi hra hpost
      subst hpc
      obtain ⟨a1, a2, a3, h1, h2, h3⟩ := R.new .prctl
      refine .step _ _ (.inl (step_mov h1)) ?_
      rintro _ rfl
      refine .step _ (Eventually (childStep f) Q) (.inr ⟨a2, ⟨h2, withRax_number d .prctl⟩, hdi, hsi, fun res rcx r11 fl z => ?_⟩) fun _ hq => hq
      refine .step _ _ (.inl (step_ret h3 (ra := ra) hra)) ?_
      rintro _ rfl
      exact ih _ (hpost res rcx r11 fl z)

/-! ## The children of the two parents -/

/-- **The child `k` of the one parent corresponds to the child `k'` of the other**: the same pid, and what every run from the start of `k` comes
to, every run from the start of `k'` comes to. -/
def KidRel (f : File) (k k' : Kid) : Prop :=
  k'.pid = k.pid ∧ ∀ Q : Proc → Prop, Eventually (childStep f) Q k.start → Eventually (childStep f) Q k'.start

/-- The lists of children correspond, one by one. -/
inductive KidsRel (f : File) : List Kid → List Kid → Prop
  | nil : KidsRel f [] []
  | cons {k k' : Kid} {l l' : List Kid} : KidRel f k k' → KidsRel f l l' → KidsRel f (k :: l) (k' :: l')

theorem KidsRel.split {k : Kid} {l2 : List Kid} : ∀ {l1 l' : List Kid}, KidsRel f (l1 ++ k :: l2) l' →
    ∃ l1' k' l2', l' = l1' ++ k' :: l2' ∧ KidRel f k k' ∧ KidsRel f (l1 ++ l2) (l1' ++ l2')
  | [], _, .cons hk hl => ⟨[], _, _, rfl, hk, hl⟩
  | _ :: _, _, .cons hk hl =>
    let ⟨l1', k', l2', e, h1, h2⟩ := KidsRel.split hl
    ⟨_ :: l1', k', l2', by rw [e]; rfl, h1, .cons hk h2⟩

theorem KidsRel.mem {k : Kid} : ∀ {l l' : List Kid}, KidsRel f l l' → k ∈ l → ∃ k' ∈ l', k'.pid = k.pid
  | _, _, .cons hk hl, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hk.1⟩
    · obtain ⟨k', hk', e⟩ := hl.mem h
      exact ⟨k', List.mem_cons_of_mem _ hk', e⟩

/-- **What `wait4` may report of a child of the bytes, it may report of the corresponding child of the start code.** -/
theorem reported_of [Host] (R : FileRuns f) {k k' : Kid} (hk : KidRel f k k') {s : Nat} (h : ReportedStatus f k'.start s) :
    Reported f.image k.start s := by
  refine ⟨h.1, fun Q hQ => h.2 Q (hk.2 _ (eventually_trans _ _ _ _ (child_run R hQ) ?_))⟩
  rintro q ⟨hex, hq⟩
  exact eventually_weaken _ _ _ _ (fun q' hq' => ⟨_, hq'.1, hq⟩) (child_of_step (R.exit hex))

/-! ## The parent -/

/-- A run of a single process is a run of the parent; its children stay. -/
theorem parent_of_step {p : Proc} {Q : Proc → Prop} {kids : List Kid} (h : Eventually (step f) Q p) :
    Eventually (parStep f) (fun s => Q s.p ∧ s.kids = kids) ⟨p, kids⟩ := by
  induction h with
  | done p hq => exact .done _ ⟨hq, rfl⟩
  | step p mid hs _ ih =>
    refine .step _ (fun s => mid s.p ∧ s.kids = kids) (.inl ?_) ?_
    · have e : (fun q : Proc => mid q ∧ kids = kids) = mid := funext fun _ => propext ⟨And.left, fun h => ⟨h, rfl⟩⟩
      show step f p (fun q : Proc => mid q ∧ kids = kids)
      rw [e]
      exact hs
    · rintro ⟨q, _⟩ ⟨hq, rfl⟩
      exact ih q hq

/-- **A run of the parent's steps is a run of the parent's bytes**, with children that correspond. -/
theorem parent_run_file [Host] (R : FileRuns f) {s : Par} {Q : Par → Prop} (h : Eventually (parentStep f.image) Q s) :
    ∀ kids', KidsRel f s.kids kids' →
      Eventually (parStep f) (fun t' => ∃ t, Q t ∧ t'.p = t.p ∧ KidsRel f t.kids t'.kids) ⟨s.p, kids'⟩ := by
  induction h with
  | done s hq => exact fun kids' hk => .done _ ⟨s, hq, rfl, hk⟩
  | step s mid hs _ ih =>
    intro kids' hk
    rcases hs with hs | ⟨hpc, hdi, hsi, ra, hra, hpost⟩ | ⟨hpc, hdx, h10, hmap, before, k, rest, hkids, hpid, hpost⟩
    · refine eventually_trans _ _ _ _ (parent_of_step (kids := kids') (R.sys (.step s.p _ hs fun q hq => .done q hq))) ?_
      rintro ⟨q, _⟩ ⟨hq, rfl⟩
      exact ih ⟨q, s.kids⟩ hq _ hk
    · obtain ⟨⟨⟨d, pc⟩, inp⟩, kids⟩ := s
      dsimp only at hpc hdi hsi hra hpost hk
      subst hpc
      obtain ⟨a1, a2, a3, h1, h2, h3⟩ := R.new .clone
      refine .step _ (fun q => q = ⟨⟨⟨withRax d cloneNumber, a1⟩, inp⟩, kids'⟩) (.inl ?_) ?_
      · exact step_mono (step_mov h1) fun q hq => by rw [hq]; rfl
      rintro _ rfl
      refine .step _ (Eventually (parStep f) _) (.inr (.inl ⟨a2, ⟨h2, withRax_number d .clone⟩, hdi, hsi, fun rcx r11 fl z => ⟨?_, ?_⟩⟩)) fun _ hq => hq
      · intro res hres
        refine .step _ (fun q => q = ⟨⟨⟨back d res d.dmem rcx r11 fl z, ra⟩, inp⟩, kids'⟩) (.inl ?_) ?_
        · exact step_mono (step_ret h3 (ra := ra) hra) fun q hq => by rw [hq]; rfl
        rintro _ rfl
        exact ih _ ((hpost rcx r11 fl z).1 res hres) _ hk
      · intro pid h0 h31 hnew rcx' r11' fl' z'
        refine .step _ (fun q => q = ⟨⟨⟨back d pid d.dmem rcx r11 fl z, ra⟩, inp⟩,
          ⟨pid, after ⟨⟨withRax d cloneNumber, a1⟩, inp⟩ a2 0#64 d.dmem rcx' r11' fl' z'⟩ :: kids'⟩) (.inl ?_) ?_
        · exact step_mono (step_ret h3 (ra := ra) hra) fun q hq => by rw [hq]; rfl
        rintro _ rfl
        refine ih _ ((hpost rcx r11 fl z).2 pid h0 h31 (fun k hkm e => ?_) rcx' r11' fl' z') _ (.cons ⟨rfl, fun Q hQ => ?_⟩ hk)
        · obtain ⟨k', hk', e'⟩ := hk.mem hkm
          exact hnew k' hk' (e'.trans e)
        · refine .step _ _ (.inl (step_ret h3 (ra := ra) hra)) ?_
          rintro _ rfl
          exact hQ
    · obtain ⟨⟨⟨d, pc⟩, inp⟩, kids⟩ := s
      dsimp only at hpc hdx h10 hmap hkids hpid hpost hk
      subst hpc hkids
      obtain ⟨before', k', rest', rfl, hkk, hrest⟩ := hk.split
      obtain ⟨a1, a2, a3, h1, h2, h3⟩ := R.new .wait4
      refine .step _ (fun q => q = ⟨⟨⟨withRax d wait4Number, a1⟩, inp⟩, before' ++ k' :: rest'⟩) (.inl ?_) ?_
      · exact step_mono (step_mov h1) fun q hq => by rw [hq]; rfl
      rintro _ rfl
      refine .step _ (Eventually (parStep f) _) (.inr (.inr ⟨a2, ⟨h2, withRax_number d .wait4⟩, hdx, h10, hmap, before', k', rest', rfl,
        hkk.1.trans hpid, fun mem rcx r11 fl z hmem => ?_⟩)) fun _ hq => hq
      obtain ⟨ra, hra, hpost⟩ := hpost mem hmem
      refine ⟨fun res hres => ?_, fun word hw hat hrep => ?_⟩
      · refine .step _ (fun q => q = ⟨⟨⟨back d res mem rcx r11 fl z, ra⟩, inp⟩, before' ++ k' :: rest'⟩) (.inl ?_) ?_
        · exact step_mono (step_ret h3 (ra := ra) hra) fun q hq => by rw [hq]; rfl
        rintro _ rfl
        exact ih _ ((hpost rcx r11 fl z).1 res fun e => hres (e.trans hkk.1.symm)) _ hk
      · refine .step _ (fun q => q = ⟨⟨⟨back d k.pid mem rcx r11 fl z, ra⟩, inp⟩, before' ++ rest'⟩) (.inl ?_) ?_
        · exact step_mono (step_ret h3 (ra := ra) hra) fun q hq => by rw [hq, hkk.1]; rfl
        rintro _ rfl
        refine ih _ ((hpost rcx r11 fl z).2 word hw hat ?_) _ hrest
        rcases hrep with ⟨st, hst, e⟩ | h
        · exact .inl ⟨st, reported_of R hkk hst, e⟩
        · exact .inr h

end

end Doppio.Par.Link

#print axioms Doppio.Par.Link.child_run
#print axioms Doppio.Par.Link.parent_run_file
