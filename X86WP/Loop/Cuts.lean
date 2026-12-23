module

public import X86WP.Compose
public import X86WP.Rules.Int

open Kraken.X64

@[expose] public section

namespace X86WP.Loop

/-- A table of cuts of a function: per cut `i`, its label, the assertion on registers and flags, the memory
assertion and the measure. -/
structure Cuts (ι : Type) where
  /-- The label of the function at which the cut sits. -/
  lab : ι → String
  /-- What holds of the registers, flags and vector registers (never of the memory field). -/
  pre : ι → MachineData → Prop
  /-- The memory assertion, which may name register values of the state. -/
  mem : ι → MachineData → DataMem → Prop
  /-- The measure; a region must reach a cut with a smaller one. -/
  meas : ι → MachineData → Nat

variable [XHost] {ι : Type}

namespace Cuts

/-- The address of a cut: its label, for every layout. -/
def addr (C : Cuts ι) (i : ι) : Int64 := Kraken.Labels.label! (C.lab i)

/-- What holds at a cut, the memory included. -/
def P (C : Cuts ι) (i : ι) (s : MachineData) : Prop := C.pre i s ∧ C.mem i s s.dmem

/-- The target of a region whose cut had the measure `n`: the end `post`, or a cut with a smaller
measure. -/
def Tgt (C : Cuts ι) (post : MachineState → Prop) (n : Nat) : MachineState → Prop :=
  CutPost C.addr C.P C.meas post n

/-- The region of the cut `i`: from every state the cut admits (registers `s`, memory `m`), every run
reaches the end `post` or a cut with a smaller measure. -/
def Region (C : Cuts ι) (post : MachineState → Prop) (i : ι) : Prop :=
  ∀ s, C.pre i s → ∀ m, C.mem i s m → Runs (C.addr i) { s with dmem := m } (C.Tgt post (C.meas i s))

/-- **The fixpoint.** If every cut's region holds, every run from every cut reaches `post`. -/
theorem runs (C : Cuts ι) {post : MachineState → Prop} (h : ∀ i, C.Region post i) :
    ∀ i s, C.P i s → Runs (C.addr i) s post :=
  runs_of_cuts C.addr C.P C.meas fun i s hp => h i s hp.1 s.dmem hp.2

/-- The fixpoint at one cut, with the registers and the memory apart. -/
theorem runs_at (C : Cuts ι) {post : MachineState → Prop} (h : ∀ i, C.Region post i) (i : ι)
    {s : MachineData} (hpre : C.pre i s) (hmem : C.mem i s s.dmem) : Runs (C.addr i) s post :=
  C.runs h i s ⟨hpre, hmem⟩

/-- The fixpoint at one cut, at its label written out. -/
theorem runs_label (C : Cuts ι) {post : MachineState → Prop} (h : ∀ i, C.Region post i) (i : ι)
    {l : String} (hl : C.lab i = l) {s : MachineData} (hpre : C.pre i s) (hmem : C.mem i s s.dmem) :
    Runs (Kraken.Labels.label! l) s post :=
  hl ▸ C.runs_at h i hpre hmem

end Cuts

/-- A jump (or a fall-through, after `nil_exit`) to the cut `j`: what the cut asks of the registers, the
memory and the measure, for every memory the assertion admits. -/
theorem exit_cut {C : Cuts ι} {post : MachineState → Prop} {n : Nat} (j : ι) {l : String}
    (hl : C.lab j = l) {s : MachineData} {M : DataMem → Prop}
    (h : ∀ m, M m → C.pre j { s with dmem := m } ∧ C.mem j { s with dmem := m } m ∧
      C.meas j { s with dmem := m } < n) :
    ExitS (fun a s' => Runs a s' (C.Tgt post n)) (Kraken.Labels.label! l) s M := by
  intro m hm
  obtain ⟨h1, h2, h3⟩ := h m hm
  exact Runs.done (Or.inr ⟨j, by simp only [Cuts.addr, hl], ⟨h1, h2⟩, h3⟩)

/-- As `exit_cut`, with the three facts as separate hypotheses. -/
theorem exit_cut' {C : Cuts ι} {post : MachineState → Prop} {n : Nat} (j : ι) {l : String}
    (hl : C.lab j = l) {s : MachineData} {M : DataMem → Prop}
    (hpre : ∀ m, M m → C.pre j { s with dmem := m })
    (hmem : ∀ m, M m → C.mem j { s with dmem := m } m)
    (hμ : ∀ m, M m → C.meas j { s with dmem := m } < n) :
    ExitS (fun a s' => Runs a s' (C.Tgt post n)) (Kraken.Labels.label! l) s M :=
  exit_cut j hl fun m hm => ⟨hpre m hm, hmem m hm, hμ m hm⟩

/-- An end of the function (a return, a tail call, a panic end): `post` at the exit. -/
theorem exit_end {C : Cuts ι} {post : MachineState → Prop} {n : Nat} {a : Int64} {s : MachineData}
    {M : DataMem → Prop} (h : ∀ m, M m → post ⟨{ s with dmem := m }, a⟩) :
    ExitS (fun a s' => Runs a s' (C.Tgt post n)) a s M :=
  fun m hm => Runs.done (Or.inl (h m hm))

/-- An exit that continues as a run (e.g. a tail call through a contract, `Contract.Meets.use`). -/
theorem exit_runs {T : MachineState → Prop} {a : Int64} {s : MachineData} {M : DataMem → Prop}
    (h : ∀ m, M m → Runs a { s with dmem := m } T) : ExitS (fun a s' => Runs a s' T) a s M := h

/-- Runs compose: every run from `pc` reaches `T`, and from every state in `T` every run reaches `post`. The use: a
sub-theorem of a piece of a function (`Runs l s T`, its own cut table) inside a region, `exit_runs` at the exit to its
label, then this with the continuation from each of its end states. -/
theorem runs_trans {pc : Int64} {s : MachineData} {T post : MachineState → Prop}
    (h : Runs pc s T) (hT : ∀ st, T st → Runs st.pc st.data post) : Runs pc s post :=
  eventually_trans _ _ _ _ h fun st hst => hT st hst

/-- The second part of a fragment `A ++ B` at `k` sits at `e` when `A` ends at `e`. -/
theorem infix_right_at {A B : Program} {k e : Nat} (h : XInfixAt (A ++ B) k)
    (he : k + A.length = e) : XInfixAt B e :=
  he ▸ infix_append_right h

omit [XHost] in
/-- Where `A ++ B` ends, from where `A` and `B` end. -/
theorem len_app_at {A B : Program} {k eA eB : Nat} (heA : k + A.length = eA)
    (heB : eA + B.length = eB) : k + (A ++ B).length = eB := by
  rw [List.length_append, ← Nat.add_assoc, heA, heB]

omit [XHost] in
/-- The fall-through index of a block at `k`, in the form the region lemmas name it (the tactics read the
key from this statement). -/
theorem fall_key (b : Program) (k : Nat) : k + b.length = k + b.length := rfl

/-- A label at the head of a fragment at `k` is the address of `k`. -/
theorem label_head {b : Program} {k : Nat} (hb : XInfixAt b k) {l : String}
    (hl : b[0]? = some (.label l)) : Kraken.Labels.label! l = Host.addrOf k :=
  label_addr (j := 0) hb hl

/-- Entering a block: a run from its label is its `wpS` in the continuation form. -/
theorem region_enter {b : Program} {k : Nat} (hb : XInfixAt b k) {l : String}
    (hl : Kraken.Labels.label! l = Host.addrOf k) {T : MachineState → Prop} {s : MachineData}
    {M : DataMem → Prop} {m : DataMem} (hm : M m)
    (h : wpS b (fun s' => Runs (Host.addrOf (k + b.length)) s' T) (fun a s' => Runs a s' T) s M) :
    Runs (Kraken.Labels.label! l) { s with dmem := m } T := by
  rw [hl]; exact runs_of_wpS_cont hb hm h

/-- A jump to a block of the function that is not a cut: stepping goes on in that block. -/
theorem exit_goto {b : Program} {k : Nat} (hb : XInfixAt b k) {l : String}
    (hl : Kraken.Labels.label! l = Host.addrOf k) {T : MachineState → Prop} {s : MachineData}
    {M : DataMem → Prop}
    (h : wpS b (fun s' => Runs (Host.addrOf (k + b.length)) s' T) (fun a s' => Runs a s' T) s M) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! l) s M :=
  fun _ hm => region_enter hb hl hm h

/-- The end of a block that falls through into the next block `b` (at `k`), not a cut: stepping goes on
in `b`. -/
theorem nil_goto {b : Program} {k : Nat} (hb : XInfixAt b k) {T : MachineState → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop}
    (h : wpS b (fun s' => Runs (Host.addrOf (k + b.length)) s' T) (fun a s' => Runs a s' T) s M) :
    wpS [] (fun s' => Runs (Host.addrOf k) s' T) E s M :=
  wpS_nil fun _ hm => runs_of_wpS_cont hb hm h

/-- The end of a block that falls through into a block whose label `l` is a cut: an exit at `l`. -/
theorem nil_exit {k : Nat} {l : String} (hl : Kraken.Labels.label! l = Host.addrOf k)
    {T : MachineState → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop}
    (h : ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! l) s M) :
    wpS [] (fun s' => Runs (Host.addrOf k) s' T) E s M :=
  wpS_nil fun m hm => by rw [← hl]; exact h m hm

omit [XHost] in
/-- Where a block at `k + n` of `m` directives ends, as a literal offset. -/
theorem end_lit {b : Program} {k n m n' : Nat} (hb : b.length = m) (hn : n + m = n') :
    k + n + b.length = k + n' := by
  rw [hb, Nat.add_assoc, hn]

theorem infix_zero {p : Program} {k : Nat} (h : XInfixAt p k) : XInfixAt p (k + 0) := h

/-- `region_enter` with the fall-through named `e`. -/
theorem region_enter_at {b : Program} {k e : Nat} (hb : XInfixAt b k) {l : String}
    (hl : Kraken.Labels.label! l = Host.addrOf k) (he : k + b.length = e) {T : MachineState → Prop}
    {s : MachineData} {M : DataMem → Prop} {m : DataMem} (hm : M m)
    (h : wpS b (fun s' => Runs (Host.addrOf e) s' T) (fun a s' => Runs a s' T) s M) :
    Runs (Kraken.Labels.label! l) { s with dmem := m } T := by
  subst he; exact region_enter hb hl hm h

/-- `exit_goto` with the fall-through named `e`. -/
theorem exit_goto_at {b : Program} {k e : Nat} (hb : XInfixAt b k) {l : String}
    (hl : Kraken.Labels.label! l = Host.addrOf k) (he : k + b.length = e) {T : MachineState → Prop}
    {s : MachineData} {M : DataMem → Prop}
    (h : wpS b (fun s' => Runs (Host.addrOf e) s' T) (fun a s' => Runs a s' T) s M) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! l) s M := by
  subst he; exact exit_goto hb hl h

/-- `nil_goto` with the fall-through named `e`. -/
theorem nil_goto_at {b : Program} {k e : Nat} (hb : XInfixAt b k) (he : k + b.length = e)
    {T : MachineState → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop}
    (h : wpS b (fun s' => Runs (Host.addrOf e) s' T) (fun a s' => Runs a s' T) s M) :
    wpS [] (fun s' => Runs (Host.addrOf k) s' T) E s M := by
  subst he; exact nil_goto hb h

omit [XHost] in
/-- `v * W + r`: the variant `v`, then the rank `r` (below `W`). -/
abbrev lex (W v r : Nat) : Nat := v * W + r

omit [XHost] in
theorem lex_lt_of_lt {W v v' r r' : Nat} (hr' : r' < W) (hv : v' < v) :
    lex W v' r' < lex W v r := by
  unfold lex
  have : v' * W + W ≤ v * W := by
    have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hv)
    rw [Nat.succ_mul] at this; exact this
  omega

omit [XHost] in
theorem lex_lt_of_eq {W v r r' : Nat} (hr : r' < r) : lex W v r' < lex W v r := by
  unfold lex; omega

end X86WP.Loop
