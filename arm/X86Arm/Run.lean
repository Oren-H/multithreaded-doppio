import X86Arm.Op
import Kraken.X64.OmniSemantics
import Kraken.AArch64.OmniSemantics

/-!
# Programs in memory, on both sides

The checked steps of whole programs, and how a step depends on the program counter alone: a step at an address runs the
one directive of positive size that starts there, or does nothing if there is none.
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Sized Label Labels label! label? ZeroSizePrefix)

section Generic
variable {Instr Const : Type}

/-- At an address there is nothing to run, or a directive of positive size starts there. -/
theorem dirs_at (p : Program Instr Const) [l : WellFormedLayout p] (v : Int64) :
    ZeroSizePrefix (p.toExecutable.directivesAtAddress v) [] ∨
      ∃ (m : Nat) (d : Directive Instr Const), p[m]? = some d ∧ 0 < l.size m ∧ p.toExecutable.addrOf m = v := by
  by_cases h : ∀ c ∈ p.toExecutable.directivesAtAddress v, c.size = 0
  · exact .inl ⟨_, (List.append_nil _).symm, h⟩
  · simp only [Classical.not_forall] at h
    obtain ⟨c, hc, h0⟩ := h
    obtain ⟨i, rfl, ha⟩ := Program.mem_directivesAtAddress p hc
    exact .inr ⟨i, p[i], List.getElem?_eq_getElem i.isLt, Nat.pos_of_ne_zero h0, ha⟩

theorem labels_get {p : Program Instr Const} {l : Label} (h : l ∈ Program.labels p) :
    ∃ i : Nat, p[i]? = some (.label l) := by
  obtain ⟨d, hd, hl⟩ := List.mem_filterMap.mp h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
  cases d <;> simp at hl
  subst hl
  exact ⟨i, hi⟩

theorem mem_labels {p : Program Instr Const} {l : Label} {i : Nat} (h : p[i]? = some (.label l)) :
    l ∈ Program.labels p := List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? h, rfl⟩

theorem label_unique {p : Program Instr Const} (h : (Program.labels p).Nodup) {l : Label} {i j : Nat}
    (hi : p[i]? = some (.label l)) (hj : p[j]? = some (.label l)) : i = j := by
  induction p generalizing i j with
  | nil => simp at hi
  | cons d p ih =>
    have ht : (Program.labels p).Nodup := by
      unfold Program.labels at h ⊢
      rw [List.filterMap_cons] at h
      split at h
      · exact h
      · exact (List.nodup_cons.mp h).2
    have hn : d = .label l → l ∉ Program.labels p := by
      rintro rfl
      exact (List.nodup_cons.mp (show (l :: Program.labels p).Nodup from h)).1
    cases i <;> cases j
    · rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
      exact absurd (mem_labels hj) (hn hi)
    · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
      exact absurd (mem_labels hi) (hn hj)
    · simp only [List.getElem?_cons_succ] at hi hj
      rw [ih ht hi hj]

/-- The address of a label is the address of its directive. -/
theorem label_addr (p : Program Instr Const) [l : WellFormedLayout p] {n : Label} {i : Nat}
    (hi : p[i]? = some (.label n)) :
    @Labels.label! (p.toExecutable.labels) n = p.toExecutable.addrOf i := by
  have h : (p.findIdx? (·.isLabel n)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨_, List.mem_of_getElem? hi, by simp⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  have h1 := Kraken.label?_eq_some_addrOf (p := p) hk
  have h2 : p[k]? = some (.label n) := by
    obtain ⟨hlt, h3, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    rw [List.getElem?_eq_getElem hlt]
    simpa using h3
  rw [label_unique l.unique_labels hi h2]
  exact @Labels.label!_of_label? (p.toExecutable.labels) _ _ h1

/-- A label that the program does not have. -/
theorem label_none (p : Program Instr Const) [l : Layout p] {n : Label} (hn : n ∉ Program.labels p) :
    @Labels.label! (p.toExecutable.labels) n = Kraken.unresolvedLabel n := by
  have h : (p.toExecutable.labels).label? n = none := by
    cases h : (p.toExecutable.labels).label? n with
    | none => rfl
    | some a => exact absurd (Kraken.label?_eq_some_mem h) hn
  unfold Labels.label!
  rw [h]

theorem size_eq (p : Program Instr Const) [l : Layout p] {k : Nat} {d : Directive Instr Const} (hd : p[k]? = some d) :
    p.toExecutable.sizeBefore (k + 1) = p.toExecutable.sizeBefore k + l.size k :=
  Kraken.Executable.sizeBefore_succ _ (c := ⟨d, l.size k⟩) (by rw [Layout.apply_getElem?, hd]; rfl)

end Generic

/-! ## x86-64 -/

abbrev XProg := Kraken.X64.Program
abbrev AProg := Kraken.AArch64.Program

/-- One checked step, as in the checker's theorem. -/
def stepX (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop) (e : Kraken.X64.Executable) (s : Kraken.X64.MachineState)
    (post : Kraken.X64.MachineState → Prop) : Prop :=
  AllP Rd Wr Ex post (Kraken.X64.Executable.step e s .done)

/-- One checked step on AArch64. -/
def stepA (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop) (e : Kraken.AArch64.Executable)
    (s : Kraken.AArch64.MachineState) (post : Kraken.AArch64.MachineState → Prop) : Prop :=
  AllP Rd Wr Ex post (Kraken.AArch64.Executable.step e s .done)

variable {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop}

theorem stepX_stuck {p : XProg} [l : WellFormedLayout p] {s : XData} {v : Int64}
    (h : ZeroSizePrefix (p.toExecutable.directivesAtAddress v) []) {post}
    (hs : stepX Rd Wr Ex p.toExecutable ⟨s, v⟩ post) : post ⟨s, v⟩ := by
  unfold stepX Kraken.X64.Executable.step at hs
  dsimp only at hs
  rw [Kraken.X64.Directives.interp_directivesAtAddress_of_zeroSizePrefix h] at hs
  exact hs

/-- From an address where nothing starts, a run gets nowhere. -/
theorem stuck_post {p : XProg} [l : WellFormedLayout p] {s : XData} {v : Int64}
    (h : ZeroSizePrefix (p.toExecutable.directivesAtAddress v) []) {post}
    (hs : Eventually (stepX Rd Wr Ex p.toExecutable) post ⟨s, v⟩) : post ⟨s, v⟩ := by
  generalize hx : (⟨s, v⟩ : Kraken.X64.MachineState) = x at hs
  induction hs with
  | done _ h => exact h
  | step y mid hm _ ih =>
    subst hx
    exact ih _ (stepX_stuck h hm) rfl

theorem stepX_at {p : XProg} [l : WellFormedLayout p] {m : Nat} {d : XDir} (hd : p[m]? = some d) (hz : 0 < l.size m)
    {s : XData} {post} (hs : stepX Rd Wr Ex p.toExecutable ⟨s, p.toExecutable.addrOf m⟩ post) :
    letI := p.toExecutable.labels
    AllP Rd Wr Ex post (d.interp s ⟨p.toExecutable.addrOf m, p.toExecutable.addrOf (m + 1)⟩
      (fun s' => .done ⟨s', p.toExecutable.addrOf (m + 1)⟩) (fun a s' => .done ⟨s', a⟩)) := by
  unfold stepX Kraken.X64.Executable.step at hs
  dsimp only at hs
  rw [Kraken.X64.Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Program.directivesAtAddress_addrOf p hd hz)] at hs
  have hc : p.toExecutable.program[m]? = some {directive := d, size := l.size m} := by
    rw [Layout.apply_getElem?, hd]; rfl
  rw [Kraken.Executable.addrOf_succ _ hc]
  exact hs

/-! ## AArch64 -/

/-- The addresses of the program's instructions. -/
def ExecIn (q : AProg) [Layout q] (p : Std.Rco Int64) : Prop :=
  ∃ i x, q[i]? = some (.instr x) ∧ p = ⟨q.toExecutable.addrOf i, q.toExecutable.addrOf (i + 1)⟩

theorem stepA_at {q : AProg} [l : WellFormedLayout q] {i : Nat} {x : AInstr} (hx : q[i]? = some (.instr x)) {t : AData}
    {post} (h : letI := q.toExecutable.labels
      AllP Rd Wr (ExecIn q) (Eventually (stepA Rd Wr (ExecIn q) q.toExecutable) post)
        (x.interp t ⟨q.toExecutable.addrOf i, q.toExecutable.addrOf (i + 1)⟩
          (fun s' => .done ⟨s', q.toExecutable.addrOf (i + 1)⟩) (fun a s' => .done ⟨s', a⟩))) :
    Eventually (stepA Rd Wr (ExecIn q) q.toExecutable) post ⟨t, q.toExecutable.addrOf i⟩ := by
  refine .step _ _ ?_ fun _ h => h
  unfold stepA Kraken.AArch64.Executable.step
  dsimp only
  have hz : 0 < l.size i := by unfold Layout.size; rw [hx]; exact l.instrSize_pos i
  rw [Kraken.AArch64.Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Program.directivesAtAddress_addrOf q hx hz)]
  have hc : q.toExecutable.program[i]? = some {directive := .instr x, size := l.size i} := by
    rw [Layout.apply_getElem?, hx]; rfl
  rw [Kraken.Executable.addrOf_succ _ hc] at h
  exact h

/-- A list of emitted instructions runs in the program. -/
theorem run_steps {q : AProg} [l : WellFormedLayout q] {c : List M} {i : Nat}
    (hq : ∀ j m, c[j]? = some m → q[i + j]? = some (.instr m.arm)) {t : AData} {a : AState}
    (h : Steps (@Labels.label! q.toExecutable.labels) Rd Wr c (abs t) a) :
    ∃ t', abs t' = a ∧ ∀ post, Eventually (stepA Rd Wr (ExecIn q) q.toExecutable) post
        ⟨t', q.toExecutable.addrOf (i + c.length)⟩ →
      Eventually (stepA Rd Wr (ExecIn q) q.toExecutable) post ⟨t, q.toExecutable.addrOf i⟩ := by
  induction c generalizing i t with
  | nil => cases h; exact ⟨t, rfl, fun _ h => h⟩
  | cons m c ih =>
    obtain ⟨b, h1, h2⟩ := h
    letI := q.toExecutable.labels
    obtain ⟨t1, rfl, r1⟩ := M.sound m (fun _ _ => rfl) t b h1
    obtain ⟨t2, r2, r3⟩ := ih (i := i + 1) (fun j m h => by
      rw [Nat.add_assoc, Nat.add_comm 1]; exact hq (j + 1) m h) h2
    refine ⟨t2, r2, fun post hp => stepA_at (hq 0 m rfl) (r1 _ _ _ _ _ ⟨_, _, hq 0 m rfl, rfl⟩ (r3 _ ?_))⟩
    rw [Nat.add_assoc, Nat.add_comm 1]; exact hp

end X86Arm
