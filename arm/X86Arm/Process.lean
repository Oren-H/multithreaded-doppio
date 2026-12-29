import X86Arm.Checker
import X86Arm.Routine
import X86Arm.Memory

/-!
# The whole program: start code, system calls and checker

`translateWhole` makes one AArch64 program of the release's start code, the routines of the operating system and the
checker. `process_arm` is the theorem about it: if every run of the x86-64 process ends at its exit with `Q` of the exit
status and the input, at every placement of the x86-64 program in memory, then so does every run of the AArch64 process.
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Sized Label Labels label! ZeroSizePrefix)
open Kraken.X64 (Host)
open ConLecheX86.Start (OsCall Input kernel sysStep entry OsEntries Exited)
open ConLecheX86.Check

/-! ## The program -/

def calls : List OsCall := [.openat, .read, .mmap, .madvise, .write, .exit]

/-- What is written for AArch64: the name and the instructions of each part. -/
def osBlocks : List (String × List ADir) := calls.map (fun c => (c.name, routine c)) ++ [("_arm_start", armStart)]

def blank (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- The same parts in the x86-64 program: a label, and as many bytes of data as the part has. -/
def holes : XProg := osBlocks.flatMap fun b => [.label b.1, .byteArray (blank (4 * b.2.length))]

/-- What `translate` makes of `holes`. -/
def armHoles : AProg := osBlocks.flatMap fun b => [.label b.1, .byteArray (blank (4 * b.2.length))]

/-- What stands there in the end. -/
def filled : List (List ADir) := osBlocks.flatMap fun b => [[.label b.1], b.2]

def gap1 : XProg := [.align gapDir none]

/-- What follows the start code: the parts for the operating system, the start code's read-only data `sro`, the checker's
code and its read-only data. The gaps between them may have any size. -/
def restText (sro code ro : XProg) : XProg := holes ++ (gap1 ++ (sro ++ (gap1 ++ (code ++ (gap1 ++ ro)))))

/-- **The AArch64 program of the process**, from the text of the start code `start` and `sro` and of the checker. -/
def translateWhole (live : Nat → Live) (L : LabelLive) (start sro code ro : XProg) : Option AProg :=
  let p := annotate live (start ++ restText sro code ro) 0
  if headLive p = .none ∧ (∀ c ∈ calls, L c.name = some .none) ∧ L "_start" = some .none ∧
      start[0]? = some (.label "_start") then
    match trBlocks L p with
    | some bs =>
      if (bs.drop start.length).take armHoles.length = armHoles.map ([·]) then
        some ((bs.take start.length).flatten ++ (filled.flatten ++ (bs.drop (start.length + armHoles.length)).flatten))
      else none
    | none => none
  else none

/-- The program in the pieces of `Filled`: `A` the start code, `Z` what follows the parts for the operating system. -/
def cells (A Z : List (List ADir)) : List (List ADir) := A.flatten.map ([·]) ++ (filled ++ Z.flatten.map ([·]))

theorem flatten_single (l : AProg) : (l.map ([·])).flatten = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- The blocks that `translate` makes. -/
abbrev blocks (A Z : List (List ADir)) : List (List ADir) := A ++ (armHoles.map ([·]) ++ Z)

/-- What `translateWhole` has checked. -/
structure Whole (L : LabelLive) (p : List (Live × XDir)) (A Z : List (List ADir)) (start sro code ro : XProg) : Prop where
  eq : prog p = start ++ restText sro code ro
  tr : trBlocks L p = some (blocks A Z)
  head : headLive p = .none
  len : A.length = start.length
  os : ∀ c : OsCall, L c.name = some .none
  entry : L "_start" = some .none
  first : start[0]? = some (.label "_start")

theorem translateWhole_split {live L start sro code ro} {q : AProg}
    (hq : translateWhole live L start sro code ro = some q) : ∃ p A Z, Whole L p A Z start sro code ro ∧
      q = (cells A Z).flatten := by
  unfold translateWhole at hq
  dsimp only at hq
  split at hq
  case isFalse => cases hq
  rename_i h1
  split at hq
  case h_2 => cases hq
  rename_i bs hbs
  split at hq
  case isFalse => cases hq
  rename_i h2
  obtain rfl := Option.some.inj hq
  have hp : prog (annotate live (start ++ restText sro code ro) 0) = _ := annotate_snd live _ 0
  have hlen := (trBlocks_get hbs).1
  have hlen2 := congrArg List.length hp
  simp only [prog, List.length_map, List.length_append] at hlen2
  refine ⟨_, bs.take start.length, bs.drop (start.length + armHoles.length), ⟨hp, ?_, h1.1, ?_,
    fun c => h1.2.1 c (by cases c <;> simp [calls]), h1.2.2.1, h1.2.2.2⟩, ?_⟩
  · rw [blocks, ← h2, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    exact hbs
  · rw [List.length_take]; omega
  · rw [cells, List.flatten_append, List.flatten_append, flatten_single, flatten_single]

/-! ## The parts for the operating system -/

theorem filled_single (l : AProg) : Filled l (l.map ([·])) := by
  refine ⟨by simp, fun k x b h1 h2 => .inl ?_⟩
  rw [List.getElem?_map, h1] at h2
  exact (Option.some.inj h2).symm

theorem Filled.append {l1 l2 : AProg} {c1 c2 : List (List ADir)} (h1 : Filled l1 c1) (h2 : Filled l2 c2) :
    Filled (l1 ++ l2) (c1 ++ c2) := by
  refine ⟨by simp [h1.len, h2.len], fun k x b hx hb => ?_⟩
  by_cases hk : k < l1.length
  · rw [List.getElem?_append_left hk] at hx
    rw [List.getElem?_append_left (by rw [h1.len]; exact hk)] at hb
    exact h1.cell k x b hx hb
  · rw [List.getElem?_append_right (by omega)] at hx
    rw [List.getElem?_append_right (by rw [h1.len]; omega), h1.len] at hb
    exact h2.cell _ x b hx hb

theorem four4_routine (c : OsCall) : ∀ y ∈ routine c, Four4 y := by
  intro y hy
  simp only [routine, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with ⟨m, _, rfl⟩ | rfl | ⟨m, _, rfl⟩ | rfl
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem filled_part (n : String) (b : List ADir) (h0 : b ≠ []) (h : ∀ y ∈ b, Four4 y) :
    Filled [.label n, .byteArray (blank (4 * b.length))] [[.label n], b] := by
  refine ⟨rfl, fun k x c h1 h2 => ?_⟩
  match k with
  | 0 => cases h1; cases h2; exact .inl rfl
  | 1 => cases h1; cases h2; exact .inr ⟨⟨_, rfl, by simp [blank, ByteArray.size]⟩, h0, h⟩
  | k + 2 => cases h1

theorem filled_parts : ∀ (bl : List (String × List ADir)), (∀ b ∈ bl, b.2 ≠ [] ∧ ∀ y ∈ b.2, Four4 y) →
    Filled (bl.flatMap fun b => [.label b.1, .byteArray (blank (4 * b.2.length))])
      (bl.flatMap fun b => [[.label b.1], b.2])
  | [], _ => ⟨rfl, fun _ _ _ h => by simp at h⟩
  | b :: bl, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (filled_part b.1 b.2 (h b List.mem_cons_self).1 (h b List.mem_cons_self).2).append
      (filled_parts bl fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem osBlocks_ok : ∀ b ∈ osBlocks, b.2 ≠ [] ∧ ∀ y ∈ b.2, Four4 y := by
  intro b hb
  simp only [osBlocks, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨c, _, rfl⟩ | rfl
  · exact ⟨by simp [routine], four4_routine c⟩
  · refine ⟨by simp [armStart], fun y hy => ?_⟩
    simp only [armStart, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact .inl ⟨_, rfl⟩

theorem filled_cells (A Z : List (List ADir)) :
    Filled (blocks A Z).flatten (cells A Z) := by
  rw [List.flatten_append, List.flatten_append, flatten_single]
  exact (filled_single _).append ((filled_parts _ osBlocks_ok).append (filled_single _))

/-- The instructions `b` lie in the program behind the label `n`. -/
def Sits (q : AProg) [Layout q] (n : Label) (b : List ADir) : Prop :=
  ∃ i, @Labels.label! q.toExecutable.labels n = q.toExecutable.addrOf i ∧ ∀ j x, b[j]? = some x → q[i + j]? = some x

theorem label_next {Instr Const : Type} {p : Program Instr Const} [l : WellFormedLayout p] {j : Nat} {n}
    (h : p[j]? = some (.label n)) :
    @Labels.label! p.toExecutable.labels n = p.toExecutable.addrOf (j + 1) := by
  have hc : p.toExecutable.program[j]? = some {directive := .label n, size := l.size j} := by
    rw [Layout.apply_getElem?, h]; rfl
  have hz : l.size j = 0 := by unfold Layout.size; rw [h]
  rw [label_addr p h, Kraken.Executable.addrOf_succ _ hc, hz]
  exact (Int64.add_zero _).symm

theorem sits_of {q u w : AProg} [l : WellFormedLayout q] {n : Label} {b : List ADir}
    (h : q = u ++ (.label n :: (b ++ w))) : Sits q n b := by
  have h1 : q[u.length]? = some (.label n) := by rw [h, List.getElem?_append_right (Nat.le_refl _)]; simp
  refine ⟨u.length + 1, label_next h1, fun j x hj => ?_⟩
  have := (List.getElem?_eq_some_iff.mp hj).1
  rw [h, List.getElem?_append_right (by omega), show u.length + 1 + j - u.length = j + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_left this]
  exact hj

theorem sits_part (A Z : List (List ADir)) [l : WellFormedLayout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr)
    (cells A Z).flatten] {b : String × List ADir} (hb : b ∈ osBlocks) : Sits (cells A Z).flatten b.1 b.2 := by
  obtain ⟨u, w, h⟩ := List.append_of_mem hb
  refine sits_of (u := A.flatten ++ (u.flatMap fun b => [[.label b.1], b.2]).flatten)
    (w := (w.flatMap fun b => [[.label b.1], b.2]).flatten ++ Z.flatten) ?_
  rw [cells, List.flatten_append, List.flatten_append, flatten_single, flatten_single, filled, h]
  simp

/-- **A run with the routines as blocks is a run of the program.** -/
theorem block_run {q0 : AProg} {bs : List (List ADir)}
    [l : WellFormedLayout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten] {image : Nat → Prop}
    (hf : Filled q0 bs) (h4 : Four bs.flatten) (hs : ∀ c : OsCall, Sits bs.flatten c.name (routine c))
    {post : Proc → Prop} {p : Proc} (h : letI := fillWf bs hf h4; Eventually (blockStep q0 image) post p) :
    Eventually (procStep bs.flatten image) post p := by
  letI := fillWf bs hf h4
  induction h with
  | done p h => exact .done p h
  | step p mid h1 _ ih =>
    obtain ⟨⟨t, v⟩, input⟩ := p
    rcases h1 with ⟨c, h1, h2⟩ | h1
    · obtain ⟨i, e, hq⟩ := hs c
      have : v = (arm bs).toExecutable.addrOf i := by
        rw [← e, ← fill_same hf h4]; exact h1
      subst this
      exact eventually_trans _ _ _ _ (routine_run hq h2) ih
    · rcases fill_step hf h4 h1 with h | h
      · exact ih _ h
      · exact .step _ mid (.inr h) ih

end X86Arm
