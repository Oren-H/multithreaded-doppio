module

public import ConLecheX86.M4a.CtorTele
public import ConLecheX86.M4a.TabCtor
public import ConLeche.Verify.EnvWF

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- **No recursor bears an operation's name, or `Nat.succ`'s**: a head normal form of an operation's application, or of a successor, is not a rule's step. It holds
at a phase environment of an inductive block too. -/
def RecFree (env : Env) : Prop :=
  ∀ n cv mI rP isK rules, env.find? n = some (.recInfo cv mI rP isK rules) → natOpName n = false ∧ n ≠ natSuccName

theorem RecFree.empty : RecFree Env.empty := fun _ _ _ _ _ _ h => by simp [Env.find?, Env.empty] at h

/-- A constant in front that is no recursor, or one with a name that is no operation's and not `Nat.succ`'s. -/
theorem RecFree.cons {env : Env} {c : ConstantInfo} {ts : List ProjTable} (h : RecFree env)
    (hc : ∀ cv mI rP isK rules, c = .recInfo cv mI rP isK rules → natOpName c.name = false ∧ c.name ≠ natSuccName) : RecFree ⟨c :: env.consts, ts⟩ := by
  intro n cv mI rP isK rules hf
  simp only [Env.find?, List.find?_cons] at hf
  split at hf
  · rename_i hn
    have he : c.name = n := by simpa using hn
    exact he ▸ hc _ _ _ _ _ (Option.some.inj hf)
  · exact h n cv mI rP isK rules hf

/-- A recursor's own check refuses an operation's name. -/
theorem natOpName_of_reservedRec {n : Name} (h : reservedRecName n = false) : natOpName n = false := by
  simp only [reservedRecName, natOpName, Bool.or_eq_false_iff] at h ⊢
  exact ⟨⟨⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩

/-- A recursor's own check refuses `Nat.succ`'s name. -/
theorem ne_natSucc_of_reservedRec {n : Name} (h : reservedRecName n = false) : n ≠ natSuccName := by
  rintro rfl
  exact absurd h (by decide)

/-- **What the core asks of an environment beside its table**, a phase environment of an inductive block included: no recursor bears an operation's name, and
every stored constructor's type is as its install left it. -/
structure PhaseEnv (env : Env) : Prop where
  recs : RecFree env
  tele : CtorTele env

/-- What the environment `env` that the core computes at keeps of the table's environment `P`: a block's temporary constants stand beside the table's. -/
structure ViewEnv (P env : Env) : Prop where
  tab : TabCtor env
  /-- a constant of the table is the one found at `env` -/
  keep : ∀ n ci, P.find? n = some ci → env.find? n = some ci
  recs : RecFree env
  /-- every stored constructor's type is as its install left it -/
  tele : CtorTele env

/-- **The facts of an environment's names.** -/
structure HeadEnv (env : Env) : Prop where
  tab : TabCtor env
  ops : ∀ n c, env.find? n = some c → natOpName n = true → ∃ cv v hint, c = .defnInfo cv v hint
  nat : NatKinds env
  tabs : ∀ t ∈ env.tables, t.ctor ≠ natSuccName ∧
    ∃ cv caps, env.find? t.structName = some (.indInfo cv caps) ∧ cv.levelParams.length = t.levelParams.length
  tele : CtorTele env
  /-- `Quot` is stored by its pin, which records no sort: its constructor's fact is this one -/
  quot : ∀ cv caps, env.find? quotName = some (.indInfo cv caps) → caps.neverZero = false

theorem HeadEnv.view {env : Env} (h : HeadEnv env) : ViewEnv env env where
  tab := h.tab
  keep := fun _ _ h => h
  tele := h.tele
  recs := fun n cv mI rP isK rules hf => by
    refine ⟨?_, fun he => ?_⟩
    · cases hn : natOpName n with
      | false => rfl
      | true => obtain ⟨_, _, _, e⟩ := h.ops n _ hf hn; cases e
    · obtain ⟨_, _, _, _, e⟩ := h.nat.2.2 _ (he ▸ hf); cases e

theorem HeadEnv.empty : HeadEnv Env.empty where
  tab := TabCtor.empty
  ops := fun n c h => by simp [Env.find?, Env.empty] at h
  nat := ⟨fun c h => by simp [Env.find?, Env.empty] at h, fun c h => by simp [Env.find?, Env.empty] at h, fun c h => by simp [Env.find?, Env.empty] at h⟩
  tabs := fun _ ht => nomatch ht
  tele := CtorTele.empty
  quot := fun _ _ h => by simp [Env.find?, Env.empty] at h

end ConLecheX86.Model
