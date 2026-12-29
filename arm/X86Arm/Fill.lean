import X86Arm.RunOs

/-!
# Instructions in the place of data

`translate` leaves the routines of the operating system as blocks of data, because the release's x86-64 program has them
so. In the program that runs, instructions stand there. `Filled q0 bs`: the program `bs.flatten` is `q0` with some blocks
of data replaced by as many bytes of instructions. A step of `q0` is a step of `bs.flatten` at the same addresses
(`fill_step`).
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Sized Label Labels label! ZeroSizePrefix)
open ConLecheX86.Check

/-- One step at an address where something of positive size starts is that directive. -/
theorem stepA_iff {q : AProg} [l : WellFormedLayout q] {m : Nat} {d : ADir} (hd : q[m]? = some d) (hz : 0 < l.size m)
    {Rd Wr Ex} {s : AData} {post} : stepA Rd Wr Ex q.toExecutable ⟨s, q.toExecutable.addrOf m⟩ post ↔
    letI := q.toExecutable.labels
    AllP Rd Wr Ex post (d.interp s ⟨q.toExecutable.addrOf m, q.toExecutable.addrOf (m + 1)⟩
      (fun s' => .done ⟨s', q.toExecutable.addrOf (m + 1)⟩) (fun a s' => .done ⟨s', a⟩)) := by
  unfold stepA Kraken.AArch64.Executable.step
  dsimp only
  rw [Kraken.AArch64.Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Program.directivesAtAddress_addrOf q hd hz)]
  have hc : q.toExecutable.program[m]? = some {directive := d, size := l.size m} := by
    rw [Layout.apply_getElem?, hd]; rfl
  rw [Kraken.Executable.addrOf_succ _ hc]
  exact Iff.rfl

theorem stepA_stuck {q : AProg} [l : WellFormedLayout q] {s : AData} {v : Int64} {Rd Wr Ex}
    (h : ZeroSizePrefix (q.toExecutable.directivesAtAddress v) []) {post}
    (hs : stepA Rd Wr Ex q.toExecutable ⟨s, v⟩ post) : post ⟨s, v⟩ := by
  unfold stepA Kraken.AArch64.Executable.step at hs
  dsimp only at hs
  rw [Kraken.AArch64.Directives.interp_directivesAtAddress_of_zeroSizePrefix h] at hs
  exact hs

/-- An instruction, or a data word of four bytes: what may stand in the place of data. -/
def Four4 (d : ADir) : Prop := (∃ i, d = .instr i) ∨ ∃ e, d = .word 4 e

/-- `bs.flatten` is `q0` with instructions in the place of some data. -/
structure Filled (q0 : AProg) (bs : List (List ADir)) : Prop where
  len : bs.length = q0.length
  cell : ∀ (k : Nat) (x : ADir) (b : List ADir), q0[k]? = some x → bs[k]? = some b →
    b = [x] ∨ (∃ c, x = .byteArray c ∧ c.size = 4 * b.length) ∧ b ≠ [] ∧ ∀ y ∈ b, Four4 y

section
variable {q0 : AProg} {bs : List (List ADir)}
variable [l : WellFormedLayout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten]

variable (q0 bs) in
@[instance_reducible]
def fillLayout : Layout q0 where
  start := l.start
  instrSize k := l.instrSize (idx bs k)
  instrSize_pos _ := l.instrSize_pos _
  alignSize k := l.alignSize (idx bs k)

omit l in
theorem Filled.get (hf : Filled q0 bs) {k : Nat} {x} (h : q0[k]? = some x) : ∃ b, bs[k]? = some b := by
  have := (List.getElem?_eq_some_iff.mp h).1
  exact ⟨_, List.getElem?_eq_getElem (by rw [hf.len]; exact this)⟩

theorem one_size {k : Nat} {x} (h : bs[k]? = some [x]) : l.size (idx bs k) = (fillLayout q0 bs).size k ∨ q0[k]? ≠ some x := by
  by_cases hq : q0[k]? = some x
  · left
    have := flatten_get (j := 0) h rfl
    rw [Nat.add_zero] at this
    unfold Layout.size
    rw [hq, this]
    cases x <;> rfl
  · exact .inr hq

theorem block_off (h4 : Four bs.flatten) {k : Nat} {b} (hb : bs[k]? = some b) (hi : ∀ y ∈ b, Four4 y) :
    off bs (k + 1) = off bs k + 4 * b.length := by
  rw [off, off, idx_succ hb]
  have key : ∀ n, n ≤ b.length → (Program.toExecutable (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr)
      bs.flatten).sizeBefore (idx bs k + n) = (Program.toExecutable (Instr := AInstr)
      (Const := Kraken.AArch64.ConstExpr) bs.flatten).sizeBefore (idx bs k) + 4 * n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨x, hx⟩ : ∃ x, b[n]? = some x := ⟨_, List.getElem?_eq_getElem hn⟩
      have hq := flatten_get hb hx
      have := size_eq (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten hq
      rw [← Nat.add_assoc, this, ih (by omega)]
      have : l.size (idx bs k + n) = 4 := by
        unfold Layout.size
        rw [hq]
        rcases hi x (List.mem_of_getElem? hx) with ⟨y, rfl⟩ | ⟨e, rfl⟩
        · exact h4 _ _ hq
        · rfl
      omega
  exact key _ (Nat.le_refl _)

theorem fill_size (hf : Filled q0 bs) (h4 : Four bs.flatten) {k : Nat} {x} (hx : q0[k]? = some x) :
    off bs (k + 1) = off bs k + (fillLayout q0 bs).size k := by
  obtain ⟨b, hb⟩ := hf.get hx
  rcases hf.cell k x b hx hb with rfl | ⟨⟨c, rfl, hc⟩, _, hi⟩
  · rw [← (one_size hb).resolve_right (fun h => h hx), off, off, idx_succ hb]
    exact size_eq _ (flatten_get (j := 0) hb rfl)
  · rw [block_off h4 hb hi, ← hc]
    unfold Layout.size
    rw [hx]

theorem fill_before (hf : Filled q0 bs) (h4 : Four bs.flatten) {k : Nat} (hk : k ≤ q0.length) :
    (letI := fillLayout q0 bs; q0.toExecutable.sizeBefore k) = off bs k := by
  letI := fillLayout q0 bs
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x, hx⟩ : ∃ x, q0[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    show q0.toExecutable.sizeBefore (k + 1) = _
    rw [size_eq q0 hx, fill_size hf h4 hx]
    exact congrArg (· + _) (ih (by omega))

theorem fill_addr (hf : Filled q0 bs) (h4 : Four bs.flatten) {k : Nat} (hk : k ≤ q0.length) :
    (letI := fillLayout q0 bs; q0.toExecutable.addrOf k) = aa bs k := by
  show l.start + .ofNat _ = _
  unfold aa
  rw [← fill_before hf h4 hk]

omit l in
theorem fill_labels (hf : Filled q0 bs) :
    Program.labels (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten = Program.labels q0 := by
  induction q0 generalizing bs with
  | nil =>
    have := hf.len
    obtain rfl : bs = [] := List.length_eq_zero_iff.mp this
    rfl
  | cons x q0 ih =>
    cases bs with
    | nil => exact absurd hf.len (by simp)
    | cons b bs =>
      have e := ih (bs := bs) ⟨by simpa using hf.len, fun k y c h1 h2 => hf.cell (k + 1) y c h1 h2⟩
      unfold Program.labels at e ⊢
      rw [List.flatten_cons, List.filterMap_append, e, List.filterMap_cons]
      rcases hf.cell 0 x b rfl rfl with rfl | ⟨⟨c, rfl, _⟩, _, hi⟩
      · cases x <;> rfl
      · rw [List.filterMap_eq_nil_iff.mpr fun a ha => by rcases hi a ha with ⟨y, rfl⟩ | ⟨e, rfl⟩ <;> rfl]
        rfl

variable (bs) in
/-- The layout of `q0` that belongs to one of `bs.flatten`: the same directives at the same addresses. -/
@[instance_reducible]
def fillWf (hf : Filled q0 bs) (h4 : Four bs.flatten) : WellFormedLayout q0 :=
  { fillLayout q0 bs with
    no_overflow := by
      letI := fillLayout q0 bs
      show Program.size q0 < _
      have h1 : Program.size q0 = q0.toExecutable.sizeBefore q0.length := by
        rw [← Program.map_size_toExecutable_eq, Kraken.Executable.sizeBefore, List.take_of_length_le]
        simp [Layout.apply]
      have h2 : q0.toExecutable.sizeBefore q0.length = _ := fill_before hf h4 (Nat.le_refl _)
      rw [h1, h2]
      have h3 := (Program.toExecutable (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr)
        bs.flatten).sizeBefore_le (idx bs q0.length)
      rw [Program.map_size_toExecutable_eq] at h3
      exact Nat.lt_of_le_of_lt h3 l.no_overflow
    unique_labels := fill_labels hf ▸ l.unique_labels }

theorem fill_at (hf : Filled q0 bs) (h4 : Four bs.flatten) {k : Nat} (hk : k ≤ q0.length) :
    (letI := fillWf bs hf h4; q0.toExecutable.addrOf k) = (arm bs).toExecutable.addrOf (idx bs k) :=
  fill_addr hf h4 hk

theorem fill_four (hf : Filled q0 bs) (h4 : Four bs.flatten) : @Four q0 (fillWf bs hf h4).toLayout := by
  intro k i hk
  obtain ⟨b, hb⟩ := hf.get hk
  rcases hf.cell k _ b hk hb with rfl | ⟨⟨c, h, _⟩, _⟩
  · exact h4 _ i (flatten_get (j := 0) hb rfl)
  · cases h

omit l in
theorem fill_label (hf : Filled q0 bs) {k : Nat} {n} (hk : q0[k]? = some (.label n)) :
    bs.flatten[idx bs k]? = some (.label n) := by
  obtain ⟨b, hb⟩ := hf.get hk
  rcases hf.cell k _ b hk hb with rfl | ⟨⟨c, h, _⟩, _⟩
  · exact flatten_get (j := 0) hb rfl
  · cases h

theorem label?_addr {Instr Const : Type} (p : Program Instr Const) [l : WellFormedLayout p] {n : Label} {i : Nat}
    (hi : p[i]? = some (.label n)) :
    @Labels.label? (p.toExecutable.labels) n = some (p.toExecutable.addrOf i) := by
  cases h : @Labels.label? (p.toExecutable.labels) n with
  | none =>
    have h2 : (p.findIdx? (·.isLabel n)).isSome := by
      rw [List.findIdx?_isSome, List.any_eq_true]
      exact ⟨_, List.mem_of_getElem? hi, by simp⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
    have h1 := Kraken.label?_eq_some_addrOf (p := p) hk
    rw [h] at h1; cases h1
  | some a => rw [← label_addr p hi, @Labels.label!_of_label? (p.toExecutable.labels) _ _ h]

/-- The labels have the same addresses. -/
theorem fill_same (hf : Filled q0 bs) (h4 : Four bs.flatten) :
    (letI := fillWf bs hf h4; q0.toExecutable.labels) = (arm bs).toExecutable.labels := by
  letI := fillWf bs hf h4
  have : ∀ n, @Labels.label? q0.toExecutable.labels n = @Labels.label? (arm bs).toExecutable.labels n := by
    intro n
    by_cases hn : n ∈ Program.labels q0
    · obtain ⟨k, hk⟩ := labels_get hn
      rw [label?_addr q0 hk, label?_addr (arm bs) (fill_label hf hk)]
      exact congrArg some (fill_addr hf h4 (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hk).1))
    · have e1 : @Labels.label? q0.toExecutable.labels n = none := by
        cases h : @Labels.label? q0.toExecutable.labels n with
        | none => rfl
        | some a => exact absurd (Kraken.label?_eq_some_mem h) hn
      have e2 : @Labels.label? (arm bs).toExecutable.labels n = none := by
        cases h : @Labels.label? (arm bs).toExecutable.labels n with
        | none => rfl
        | some a => exact absurd (Kraken.label?_eq_some_mem h) (by rw [fill_labels hf]; exact hn)
      rw [e1, e2]
  generalize hA : q0.toExecutable.labels = A at this ⊢
  generalize hB : (arm bs).toExecutable.labels = B at this ⊢
  cases A; cases B
  exact congrArg _ (funext this)

/-- **A step of `q0` is a step of `bs.flatten`**, or nothing starts there and the step does nothing. -/
theorem fill_step (hf : Filled q0 bs) (h4 : Four bs.flatten) {Rd Wr} {s : AData} {v : Int64} {post}
    (h : letI := fillWf bs hf h4; stepA Rd Wr (ExecIn q0) q0.toExecutable ⟨s, v⟩ post) :
    post ⟨s, v⟩ ∨ stepA Rd Wr (ExecIn (arm bs)) (arm bs).toExecutable ⟨s, v⟩ post := by
  letI := fillWf bs hf h4
  rcases dirs_at q0 v with hs | ⟨m, d, hd, hz, rfl⟩
  · exact .inl (stepA_stuck hs h)
  right
  have h := (stepA_iff hd hz).mp h
  have hlt := (List.getElem?_eq_some_iff.mp hd).1
  obtain ⟨b, hb⟩ := hf.get hd
  have hex : ∀ x, ExecIn q0 x → ExecIn (arm bs) x := by
    rintro x ⟨i, y, hy, rfl⟩
    have hi := (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨b, hb⟩ := hf.get hy
    rcases hf.cell i _ b hy hb with rfl | ⟨⟨c, h, _⟩, _⟩
    · refine ⟨idx bs i, y, flatten_get (j := 0) hb rfl, ?_⟩
      have a1 := fill_at hf h4 (Nat.le_of_lt hi)
      have a2 := fill_at hf h4 (show i + 1 ≤ _ from hi)
      rw [show idx bs (i + 1) = idx bs i + 1 from idx_succ hb] at a2
      exact congr (congrArg Std.Rco.mk a1) a2
    · cases h
  rcases hf.cell m _ b hd hb with rfl | ⟨⟨c, rfl, hc⟩, h2, _⟩
  · have hq := flatten_get (j := 0) hb rfl
    have hz' : 0 < l.size (idx bs m) := by
      rw [(one_size (q0 := q0) hb).resolve_right (fun h => h hd)]; exact hz
    have e1 : q0.toExecutable.addrOf m = (arm bs).toExecutable.addrOf (idx bs m) :=
      fill_addr hf h4 (Nat.le_of_lt hlt)
    have e2 : q0.toExecutable.addrOf (m + 1) = (arm bs).toExecutable.addrOf (idx bs m + 1) := by
      rw [← show idx bs (m + 1) = idx bs m + 1 from idx_succ hb]; exact fill_addr hf h4 hlt
    rw [e1] at h ⊢
    refine (stepA_iff (q := arm bs) hq hz').mpr ?_
    rw [e2, fill_same hf h4] at h
    exact allP_mono hex (fun _ h => h) h
  · have : c.isEmpty = false := by
      have := List.length_pos_iff.mpr h2
      exact beq_false_of_ne (by omega)
    simp [Kraken.AArch64.Directive.interp, this, AllP] at h

end

end X86Arm
