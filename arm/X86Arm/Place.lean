import X86Arm.Run

/-!
# The two x86-64 placements that belong to an AArch64 placement

One x86-64 instruction becomes several AArch64 instructions, and a program can compute with return addresses. So the
x86-64 placement is chosen from the AArch64 one: a directive starts where its block of AArch64 directives starts, if
no flag is live there. Where a flag is live, no x86-64 address may stand for the AArch64 one (a computed jump to it would
find flags that the AArch64 code does not keep). There the directive is moved by `c` bytes, 1 in one placement and 2 in
the other: an address where a directive starts in both placements is then one where no flag is live.
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Sized Label Labels label! ZeroSizePrefix)

/-! ## The blocks -/

/-- The live flags at the `k`-th directive. -/
def liveAt (p : List (Live × XDir)) (k : Nat) : Live := headLive (p.drop k)

theorem liveAt_get {p : List (Live × XDir)} {k : Nat} {f d} (h : p[k]? = some (f, d)) : liveAt p k = f := by
  obtain ⟨hk, h⟩ := List.getElem?_eq_some_iff.mp h
  rw [liveAt, List.drop_eq_getElem_cons hk, h]; rfl

theorem liveAt_end {p : List (Live × XDir)} {k : Nat} (h : p.length ≤ k) : liveAt p k = .none := by
  rw [liveAt, List.drop_eq_nil_of_le h]; rfl

theorem trBlocks_get {L : LabelLive} {p : List (Live × XDir)} {bs} (h : trBlocks L p = some bs) :
    bs.length = p.length ∧ ∀ (k : Nat) f d, p[k]? = some (f, d) →
      ∃ b, bs[k]? = some b ∧ trDir L f (liveAt p (k + 1)) d = some b := by
  induction p generalizing bs with
  | nil => cases h; exact ⟨rfl, by simp⟩
  | cons x p ih =>
    obtain ⟨f, d⟩ := x
    unfold trBlocks at h
    split at h
    · rename_i b bs' h1 h2
      cases h
      obtain ⟨h3, h4⟩ := ih h2
      refine ⟨by simp [h3], fun k f' d' hk => ?_⟩
      cases k with
      | zero => simp at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨b, rfl, h1⟩
      | succ k => simpa [liveAt] using h4 k f' d' (by simpa using hk)
    · cases h

/-- Where the `k`-th block starts. -/
def idx (bs : List (List ADir)) (k : Nat) : Nat := ((bs.take k).map List.length).sum

theorem idx_succ {bs : List (List ADir)} {k : Nat} {b} (h : bs[k]? = some b) : idx bs (k + 1) = idx bs k + b.length := by
  simp [idx, List.take_add_one, h]

theorem flatten_get {bs : List (List ADir)} {k j : Nat} {b x} (h : bs[k]? = some b) (hj : b[j]? = some x) :
    bs.flatten[idx bs k + j]? = some x := by
  induction bs generalizing k with
  | nil => simp at h
  | cons c bs ih =>
    have hlt : ∀ {l : List ADir} {j x}, l[j]? = some x → j < l.length := fun h => (List.getElem?_eq_some_iff.mp h).1
    cases k with
    | zero =>
      simp at h; subst h
      simp only [idx, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons]
      rw [List.getElem?_append_left (hlt hj)]; exact hj
    | succ k =>
      have := ih (k := k) (by simpa using h)
      simp only [idx, List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons] at this ⊢
      rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact this

/-- What the block of a directive looks like. -/
inductive Shape (f live : Live) : XDir → List ADir → Prop
  | instr {i b} : b ≠ [] → (∀ x ∈ b, ∃ y, x = .instr y) → Shape f live (.instr i) b
  | label {l} : f = live → Shape f live (.label l) [.label l]
  | bytes {c} : f = .none → live = .none → Shape f live (.byteArray c) [.byteArray c]
  | word {n e e'} : f = .none → live = .none → Shape f live (.word n e) [.word n e']
  | align {a} : f = .none → live = .none → Shape f live (.align a none) [.align a none]

theorem trDir_shape {L : LabelLive} {f live d b} (h : trDir L f live d = some b) : Shape f live d b := by
  unfold trDir at h
  split at h
  · split at h
    · rename_i h1; cases h; exact .label h1.2.symm
    · cases h
  · split at h
    · rename_i h1; cases h; exact .bytes h1.1 h1.2
    · cases h
  · split at h
    · rename_i h1
      obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .word h1.1 h1.2
    · cases h
  · split at h
    · rename_i h1; cases h; exact .align h1.2.1 h1.2.2
    · cases h
  · split at h
    · split at h
      · split at h
        · cases h; exact .instr (by simp) (by simp [ins])
        · cases h
      · cases h
    · split at h
      · split at h
        · cases h; exact .instr (by simp) (by simp [ins])
        · cases h
      · cases h
    · split at h
      · split at h
        · cases h; exact .instr (by simp) (by simp [ins])
        · cases h
      · cases h
    · cases h; exact .instr (by simp) (by simp [ins])
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨c, _, h⟩ := h
      split at h
      · cases h
      · rename_i hc
        cases h
        exact .instr (by simpa using hc) (by simp)
  · cases h

/-! ## The placements -/

section
variable {L : LabelLive} {p : List (Live × XDir)} {bs : List (List ADir)}

/-- The x86-64 program. -/
abbrev prog (p : List (Live × XDir)) : XProg := p.map Prod.snd

theorem prog_get {k : Nat} {d} (h : (prog p)[k]? = some d) : ∃ f, p[k]? = some (f, d) := by
  simp only [prog, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨f, d'⟩, h1, rfl⟩ := h
  exact ⟨f, h1⟩

variable (p bs) in
/-- How far from the start the block of the `k`-th directive is. -/
def off [Layout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten] (k : Nat) : Nat :=
  (Program.toExecutable (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten).sizeBefore (idx bs k)

/-- `c` where a flag is live. -/
def shift (c : Nat) (f : Live) : Nat := if f = .none then 0 else c

variable (p bs) in
/-- How far from the start the `k`-th directive is in the x86-64 placement. -/
def pos [Layout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten] (c k : Nat) : Nat :=
  off bs k + shift c (liveAt p k)

variable (p bs) in
@[instance_reducible]
def place [l : Layout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten] (c : Nat) : Layout (prog p) where
  start := l.start
  instrSize k := max 1 (pos p bs c (k + 1) - pos p bs c k)
  instrSize_pos _ := by omega
  alignSize k := pos p bs c (k + 1) - pos p bs c k

/-- Every instruction has four bytes. -/
def Four (q : AProg) [l : Layout q] : Prop := ∀ (i : Nat) (x : AInstr), q[i]? = some (.instr x) → l.instrSize i = 4

variable [l : WellFormedLayout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten]

/-- The size of a block. -/
theorem off_succ (h4 : Four bs.flatten) (h : trBlocks L p = some bs) {k : Nat} {f d} (hk : p[k]? = some (f, d)) :
    (∃ i n, d = .instr i ∧ 0 < n ∧ off bs (k + 1) = off bs k + 4 * n) ∨
    (∃ n, d = .label n ∧ f = liveAt p (k + 1) ∧ off bs (k + 1) = off bs k) ∨
    f = .none ∧ liveAt p (k + 1) = .none ∧ off bs k ≤ off bs (k + 1) ∧
      ((∃ c, d = .byteArray c ∧ off bs (k + 1) = off bs k + c.size) ∨
       (∃ n e, d = .word n e ∧ off bs (k + 1) = off bs k + n) ∨ (∃ a, d = .align a none)) := by
  obtain ⟨b, hb, ht⟩ := (trBlocks_get h).2 k f d hk
  have one (x : ADir) (hx : b = [x]) : off bs (k + 1) = off bs k + l.size (idx bs k) := by
    subst hx
    rw [off, off, idx_succ hb]
    exact size_eq _ (flatten_get (j := 0) hb rfl)
  have sz (x : ADir) (hx : b = [x]) : (bs.flatten : AProg)[idx bs k]? = some x := by
    subst hx; exact flatten_get (j := 0) hb rfl
  cases trDir_shape ht with
  | instr h0 hi =>
    refine .inl ⟨_, b.length, rfl, List.length_pos_iff.mpr h0, ?_⟩
    rw [off, off, idx_succ hb]
    have key : ∀ n, n ≤ b.length → (Program.toExecutable (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr)
        bs.flatten).sizeBefore (idx bs k + n) = (Program.toExecutable (Instr := AInstr)
        (Const := Kraken.AArch64.ConstExpr) bs.flatten).sizeBefore (idx bs k) + 4 * n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        obtain ⟨x, hx⟩ : ∃ x, b[n]? = some x := ⟨_, List.getElem?_eq_getElem hn⟩
        obtain ⟨y, rfl⟩ := hi x (List.mem_of_getElem? hx)
        have hq := flatten_get hb hx
        have := size_eq (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten hq
        rw [← Nat.add_assoc, this, ih (by omega)]
        have : l.size (idx bs k + n) = 4 := by
          unfold Layout.size
          rw [hq]
          exact h4 _ _ hq
        omega
    exact key _ (Nat.le_refl _)
  | label hf =>
    refine .inr (.inl ⟨_, rfl, hf, ?_⟩)
    rw [one _ rfl]; unfold Layout.size; rw [sz _ rfl]; rfl
  | bytes h1 h2 =>
    have e := one _ rfl
    unfold Layout.size at e; rw [sz _ rfl] at e
    have e : off bs (k + 1) = off bs k + _ := e
    exact .inr (.inr ⟨h1, h2, by omega, .inl ⟨_, rfl, e⟩⟩)
  | word h1 h2 =>
    have e := one _ rfl
    unfold Layout.size at e; rw [sz _ rfl] at e
    have e : off bs (k + 1) = off bs k + _ := e
    exact .inr (.inr ⟨h1, h2, by omega, .inr (.inl ⟨_, _, rfl, e⟩)⟩)
  | align h1 h2 =>
    have e := one _ rfl
    exact .inr (.inr ⟨h1, h2, by omega, .inr (.inr ⟨_, rfl⟩)⟩)

theorem shift_le (c : Nat) (f : Live) : shift c f ≤ c := by unfold shift; split <;> omega

theorem shift_none (c : Nat) : shift c .none = 0 := if_pos rfl

/-- The size of a directive in the placement. -/
theorem place_size (h4 : Four bs.flatten) (h : trBlocks L p = some bs) {c : Nat} (hc : c ≤ 2) {k : Nat} {f d}
    (hk : p[k]? = some (f, d)) : pos p bs c (k + 1) = pos p bs c k + (place p bs c).size k := by
  have hd : (prog p)[k]? = some d := by simp [prog, hk]
  have s1 := shift_le c (liveAt p k)
  have s2 := shift_le c (liveAt p (k + 1))
  have hf := liveAt_get hk
  unfold Layout.size
  rw [hd]
  rcases off_succ h4 h hk with ⟨i, n, rfl, hn, e⟩ | ⟨n, rfl, h1, e⟩ | ⟨h1, h2, e, ⟨b, rfl, e'⟩ | ⟨n, x, rfl, e'⟩ | ⟨a, rfl⟩⟩
  · show _ = _ + max 1 (pos p bs c (k + 1) - pos p bs c k)
    unfold pos; omega
  · show _ = _ + 0
    unfold pos; rw [e, hf, h1]; rfl
  · show _ = _ + b.size
    unfold pos; rw [e', hf, h1, h2, shift_none]; omega
  · show _ = _ + n
    unfold pos; rw [e', hf, h1, h2, shift_none]; omega
  · show _ = _ + (pos p bs c (k + 1) - pos p bs c k)
    unfold pos; rw [hf, h1, h2, shift_none]; omega

theorem place_before (h4 : Four bs.flatten) (h : trBlocks L p = some bs) (h0 : headLive p = .none) {c : Nat}
    (hc : c ≤ 2) {k : Nat} (hk : k ≤ p.length) :
    (letI := place p bs c; (prog p).toExecutable.sizeBefore k) = pos p bs c k := by
  letI := place p bs c
  induction k with
  | zero =>
    show 0 = _
    have : liveAt p 0 = .none := h0
    unfold pos
    rw [this, shift_none]
    rfl
  | succ k ih =>
    obtain ⟨x, hx⟩ : ∃ x, p[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    show (prog p).toExecutable.sizeBefore (k + 1) = _
    rw [size_eq (prog p) (d := x.2) (by simp [prog, hx]), place_size h4 h hc hx]
    exact congrArg (· + _) (ih (by omega))

theorem idx_end : idx bs bs.length = bs.flatten.length := by simp [idx, List.length_flatten]

theorem labels_eq (h : trBlocks L p = some bs) :
    Program.labels (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten = Program.labels (prog p) := by
  clear l
  induction p generalizing bs with
  | nil => cases h; rfl
  | cons x p ih =>
    obtain ⟨f, d⟩ := x
    unfold trBlocks at h
    split at h
    · rename_i b bs' h1 h2
      cases h
      have e := ih h2
      unfold Program.labels at e ⊢
      simp only [List.flatten_cons, List.filterMap_append, prog, List.map_cons, List.filterMap_cons] at e ⊢
      rw [e]
      cases trDir_shape h1 with
      | instr _ hi =>
        rw [List.filterMap_eq_nil_iff.mpr fun a ha => by obtain ⟨y, rfl⟩ := hi a ha; rfl]
        rfl
      | _ => rfl
    · cases h

/-- **The placement is well formed.** -/
@[instance_reducible]
def placeWf (h4 : Four bs.flatten) (h : trBlocks L p = some bs) (h0 : headLive p = .none) (c : Nat) (hc : c ≤ 2) :
    WellFormedLayout (prog p) :=
  { place p bs c with
    no_overflow := by
      letI := place p bs c
      show Program.size (prog p) < _
      have h1 : Program.size (prog p) = (prog p).toExecutable.sizeBefore p.length := by
        rw [← Program.map_size_toExecutable_eq, Kraken.Executable.sizeBefore, List.take_of_length_le]
        simp [Layout.apply]
      have h2 : (prog p).toExecutable.sizeBefore p.length = _ := place_before h4 h h0 hc (Nat.le_refl _)
      rw [h1, h2, pos, liveAt_end (Nat.le_refl _), shift_none]
      have h3 := (Program.toExecutable (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr)
        bs.flatten).sizeBefore_le (idx bs p.length)
      rw [Program.map_size_toExecutable_eq] at h3
      exact Nat.lt_of_le_of_lt h3 l.no_overflow
    unique_labels := labels_eq h ▸ l.unique_labels }

/-! ## Which directives share an address -/

/-- Nothing lies between the `j`-th directive and the next. -/
def Zero (p : List (Live × XDir)) (bs : List (List ADir))
    [Layout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten] (j : Nat) : Prop :=
  off bs (j + 1) = off bs j ∧ liveAt p (j + 1) = liveAt p j

theorem pos_step (h4 : Four bs.flatten) (h : trBlocks L p = some bs) {c : Nat} (hc : c ≤ 2) {k : Nat} (hk : k < p.length) :
    pos p bs c k ≤ pos p bs c (k + 1) ∧ (pos p bs c (k + 1) = pos p bs c k ↔ Zero p bs k) := by
  obtain ⟨x, hx⟩ : ∃ x, p[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
  have s1 := shift_le c (liveAt p k)
  have s2 := shift_le c (liveAt p (k + 1))
  have hf := liveAt_get hx
  unfold Zero pos
  rcases off_succ h4 h hx with ⟨i, n, _, hn, e⟩ | ⟨n, _, h1, e⟩ | ⟨h1, h2, e, _⟩
  · refine ⟨by omega, ?_, ?_⟩ <;> intro h <;> omega
  · rw [e, hf, h1]; simp
  · rw [hf, h1, h2, shift_none]; simp; omega

theorem pos_mono (h4 : Four bs.flatten) (h : trBlocks L p = some bs) {c : Nat} (hc : c ≤ 2) {j k : Nat} (hj : j ≤ k)
    (hk : k ≤ p.length) : pos p bs c j ≤ pos p bs c k := by
  induction k with
  | zero => rw [Nat.le_zero.mp hj]; exact Nat.le_refl _
  | succ k ih =>
    by_cases e : j = k + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (pos_step h4 h hc hk).1

/-- The first directive of positive size from `k` on. -/
theorem first_sized (h4 : Four bs.flatten) (h : trBlocks L p = some bs) {c : Nat} (hc : c ≤ 2) {k m : Nat}
    (hk : k ≤ p.length) (hm : m < p.length) (he : pos p bs c k = pos p bs c m)
    (hs : pos p bs c m < pos p bs c (m + 1)) :
    k ≤ m ∧ (∀ j, k ≤ j → j < m → Zero p bs j) ∧ ¬ Zero p bs m := by
  have h1 : k ≤ m := by
    apply Classical.byContradiction
    intro h1
    have := pos_mono h4 h hc (show m + 1 ≤ k by omega) hk
    omega
  refine ⟨h1, fun j h2 h3 => ?_, fun hz => ?_⟩
  · have a1 := pos_mono h4 h hc h2 (by omega)
    have a2 := pos_mono h4 h hc (show j + 1 ≤ m from h3) (by omega)
    have a3 := pos_step h4 h hc (show j < p.length by omega)
    exact a3.2.mp (by omega)
  · have := (pos_step h4 h hc hm).2.mpr hz
    omega

theorem zeros {k m : Nat} (hkm : k ≤ m) (h : ∀ j, k ≤ j → j < m → Zero p bs j) :
    off bs m = off bs k ∧ liveAt p m = liveAt p k := by
  induction m with
  | zero => rw [Nat.le_zero.mp hkm]; exact ⟨rfl, rfl⟩
  | succ m ih =>
    by_cases e : k = m + 1
    · rw [e]; exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := ih (by omega) fun j a b => h j a (by omega)
      obtain ⟨h3, h4⟩ := h m (by omega) (by omega)
      exact ⟨h3.trans h1, h4.trans h2⟩

/-- From the same directive, both placements reach the same directive of positive size. -/
theorem same_sized (h4 : Four bs.flatten) (h : trBlocks L p = some bs) {k m n : Nat}
    (hk : k ≤ p.length) (hm : m < p.length) (hn : n < p.length)
    (h1 : pos p bs 1 k = pos p bs 1 m) (s1 : pos p bs 1 m < pos p bs 1 (m + 1))
    (h2 : pos p bs 2 k = pos p bs 2 n) (s2 : pos p bs 2 n < pos p bs 2 (n + 1)) :
    m = n ∧ off bs m = off bs k ∧ liveAt p m = liveAt p k := by
  obtain ⟨a1, a2, a3⟩ := first_sized h4 h (by omega) hk hm h1 s1
  obtain ⟨b1, b2, b3⟩ := first_sized h4 h (by omega) hk hn h2 s2
  refine ⟨?_, zeros a1 a2⟩
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact a3 (b2 m a1 hlt)
  · exact b3 (a2 n b1 hlt)

/-- After a directive with a live flag comes an instruction. -/
theorem gap (h4 : Four bs.flatten) (h : trBlocks L p = some bs) {k j : Nat} (hf : liveAt p k ≠ .none) (hj : j ≤ p.length) :
    off bs j ≤ off bs k ∨ off bs k + 4 ≤ off bs j := by
  have mono {a b : Nat} (hab : a ≤ b) (hb : b ≤ p.length) : off bs a ≤ off bs b := by
    have := pos_mono h4 h (c := 0) (by omega) hab hb
    simpa [pos, shift] using this
  by_cases hjk : j ≤ k
  · by_cases hk : k ≤ p.length
    · exact .inl (mono hjk hk)
    · exact absurd (liveAt_end (by omega)) hf
  · obtain ⟨n, rfl⟩ : ∃ n, j = k + 1 + n := ⟨j - (k + 1), by omega⟩
    clear hjk
    induction n generalizing k with
    | zero =>
      obtain ⟨x, hx⟩ : ∃ x, p[k]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rcases off_succ h4 h hx with ⟨i, n, _, hn, e⟩ | ⟨n, _, h1, e⟩ | ⟨h1, h2, e, _⟩
      · right; show _ ≤ off bs (k + 1); omega
      · left; show off bs (k + 1) ≤ _; omega
      · exact absurd ((liveAt_get hx).trans h1) hf
    | succ n ih =>
      obtain ⟨x, hx⟩ : ∃ x, p[k]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rcases off_succ h4 h hx with ⟨i, m, _, hn, e⟩ | ⟨m, _, h1, e⟩ | ⟨h1, h2, e, _⟩
      · have := mono (show k + 1 ≤ k + 1 + (n + 1) by omega) hj
        right; omega
      · have := ih (k := k + 1) (by rw [← h1, ← liveAt_get hx]; exact hf) (by omega)
        rw [show k + 1 + 1 + n = k + 1 + (n + 1) by omega, e] at this
        exact this
      · exact absurd ((liveAt_get hx).trans h1) hf

/-- **An address that both placements know is one without live flags.** -/
theorem meet (h4 : Four bs.flatten) (h : trBlocks L p = some bs) {m n : Nat} (hm : m ≤ p.length) (hn : n ≤ p.length)
    (he : pos p bs 1 m = pos p bs 2 n) : liveAt p m = .none ∧ liveAt p n = .none ∧ off bs m = off bs n := by
  have g1 := fun hf => gap h4 h (k := m) (j := n) hf hn
  have g2 := fun hf => gap h4 h (k := n) (j := m) hf hm
  unfold pos shift at he
  by_cases h1 : liveAt p m = .none <;> by_cases h2 : liveAt p n = .none
  · simp only [h1, h2, if_true] at he; exact ⟨h1, h2, by omega⟩
  · have := g2 h2; simp only [h1, h2, if_true, if_false] at he; omega
  · have := g1 h1; simp only [h1, h2, if_true, if_false] at he; omega
  · have := g1 h1; have := g2 h2; simp only [h1, h2, if_false] at he; omega

/-- Both placements have the same directive of positive size at an address that both know. -/
theorem meet_sized (h4 : Four bs.flatten) (h : trBlocks L p = some bs) {m n : Nat} (hm : m < p.length)
    (hn : n < p.length) (s1 : pos p bs 1 m < pos p bs 1 (m + 1)) (s2 : pos p bs 2 n < pos p bs 2 (n + 1))
    (he : pos p bs 1 m = pos p bs 2 n) : m = n ∧ liveAt p m = .none := by
  obtain ⟨h1, h2, h3⟩ := meet h4 h (Nat.le_of_lt hm) (Nat.le_of_lt hn) he
  refine ⟨(same_sized h4 h (Nat.le_of_lt hn) hm hn ?_ s1 rfl s2).1, h1⟩
  unfold pos; rw [h1, h2, h3]

end

end X86Arm
