import X86Arm.Program
import X86WP.Heap.Bytes

/-!
# The program in memory, on both sides

In both x86-64 placements the data of the x86-64 text is, byte for byte and address for address, the data of the
AArch64 program (`text_image`), and the bytes of its code are bytes of the AArch64 program (`codeSet_own`).
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Sized Label Labels label!)
open X86WP.Heap X86WP.Heap.SepProp ConLecheX86.Check

/-! ## Lists of directives -/

theorem imageFrom_append [Labels] (addr : Nat → Int64) (a b : List ADir) (i : Nat) :
    imageFrom addr (a ++ b) i = (imageFrom addr a i ∗ imageFrom addr b (i + a.length)) := by
  induction a generalizing i with
  | nil => simp [imageFrom, emp_sepConj]
  | cons d a ih =>
    simp only [List.cons_append, imageFrom, ih, sepConj_assoc, List.length_cons]
    rw [show i + (a.length + 1) = i + 1 + a.length by omega]

theorem ximage_append [Labels] (addr : Nat → Int64) (a b : List XDir) (i : Nat) :
    ConLecheX86.Check.imageFrom addr (a ++ b) i =
      (ConLecheX86.Check.imageFrom addr a i ∗ ConLecheX86.Check.imageFrom addr b (i + a.length)) := by
  induction a generalizing i with
  | nil => simp [ConLecheX86.Check.imageFrom, emp_sepConj]
  | cons d a ih =>
    simp only [List.cons_append, ConLecheX86.Check.imageFrom, ih, sepConj_assoc, List.length_cons]
    rw [show i + (a.length + 1) = i + 1 + a.length by omega]

theorem ximage_shift [Labels] (addr : Nat → Int64) (k : Nat) (a : List XDir) (i : Nat) :
    ConLecheX86.Check.imageFrom (fun j => addr (k + j)) a i = ConLecheX86.Check.imageFrom addr a (k + i) := by
  induction a generalizing i with
  | nil => rfl
  | cons d a ih => simp only [ConLecheX86.Check.imageFrom, ih]; rfl

/-- Directives without data. -/
theorem ximage_none [Labels] (addr : Nat → Int64) (a : List XDir)
    (h : ∀ d ∈ a, ∀ v, ConLecheX86.Check.dirImage d v = []) (i : Nat) :
    ConLecheX86.Check.imageFrom addr a i = emp := by
  induction a generalizing i with
  | nil => rfl
  | cons d a ih =>
    simp only [ConLecheX86.Check.imageFrom, h d List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd),
      pointsToBytesRO, emp_sepConj]

theorem image_none [Labels] (addr : Nat → Int64) (a : List ADir) (h : ∀ d ∈ a, ∀ v, dirImage d v = []) (i : Nat) :
    imageFrom addr a i = emp := by
  induction a generalizing i with
  | nil => rfl
  | cons d a ih =>
    simp only [imageFrom, h d List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd),
      pointsToBytesRO, emp_sepConj]

theorem flatten_drop {bs : List (List ADir)} {k : Nat} : bs.flatten.drop (idx bs k) = (bs.drop k).flatten := by
  induction bs generalizing k with
  | nil => simp
  | cons b bs ih =>
    cases k with
    | zero => simp [idx]
    | succ k =>
      have : idx (b :: bs) (k + 1) = b.length + idx bs k := by simp [idx]
      rw [this, List.flatten_cons, List.drop_append, List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left, ih]
      rfl

/-- Every directive of the first `n` blocks lies in one of them. -/
theorem flatten_split {bs : List (List ADir)} {n j : Nat} (hj : j < idx bs n) :
    ∃ k b i, k < n ∧ bs[k]? = some b ∧ i < b.length ∧ j = idx bs k + i := by
  induction n with
  | zero => simp [idx] at hj
  | succ n ih =>
    by_cases h : j < idx bs n
    · obtain ⟨k, b, i, h1, h2⟩ := ih h
      exact ⟨k, b, i, by omega, h2⟩
    · cases hb : bs[n]? with
      | none => simp [idx, List.take_add_one, hb] at hj h; omega
      | some b =>
        rw [idx_succ hb] at hj
        exact ⟨n, b, j - idx bs n, by omega, hb, by omega, by omega⟩

section
variable {L : LabelLive} {p : List (Live × XDir)} {bs : List (List ADir)}
variable [l : WellFormedLayout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten]

/-! ## The data -/

/-- One directive and its block: no data, or the same data at the same address. -/
theorem block_image {l1 l3 : Labels} (h : trBlocks L p = some bs) {k : Nat} {f d} (hk : p[k]? = some (f, d)) {b}
    (hb : bs[k]? = some b) :
    ((∀ v, @ConLecheX86.Check.dirImage l1 d v = []) ∧ ∀ x ∈ b, ∀ v, @dirImage l3 x v = []) ∨
    ∃ x, b = [x] ∧ liveAt p k = .none ∧ ∀ v, @ConLecheX86.Check.dirImage l1 d v = @dirImage l3 x v := by
  obtain ⟨b', hb', ht⟩ := (trBlocks_get h).2 k f d hk
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  have hf := liveAt_get hk
  cases trDir_shape ht with
  | instr _ hi =>
    refine .inl ⟨fun _ => rfl, fun x hx v => ?_⟩
    obtain ⟨y, rfl⟩ := hi x hx
    rfl
  | label => exact .inl ⟨fun _ => rfl, by simp [dirImage]⟩
  | align => exact .inl ⟨fun _ => rfl, by simp [dirImage]⟩
  | bytes h1 => exact .inr ⟨_, rfl, hf.trans h1, fun _ => rfl⟩
  | word h1 _ h2 =>
    refine .inr ⟨_, rfl, hf.trans h1, fun v => ?_⟩
    unfold trConst at h2
    split at h2
    · cases h2; rfl
    · cases h2

/-- The data of the whole x86-64 program is the data of the AArch64 program. -/
theorem whole_image (h : trBlocks L p = some bs) (c : Nat) {l1 : Labels} {addr : Nat → Int64}
    (ha : ∀ i, i < p.length → addr i = ax p bs c i) {k : Nat} (hk : k ≤ p.length) :
    letI l3 := (arm bs).toExecutable.labels
    @ConLecheX86.Check.imageFrom l1 addr ((prog p).drop k) k =
      @imageFrom l3 (arm bs).toExecutable.addrOf (bs.flatten.drop (idx bs k)) (idx bs k) := by
  obtain ⟨n, hn⟩ : ∃ n, p.length = k + n := ⟨p.length - k, by omega⟩
  letI l3 := (arm bs).toExecutable.labels
  have hlen := (trBlocks_get h).1
  induction n generalizing k with
  | zero =>
    rw [List.drop_eq_nil_of_le (by simp; omega), flatten_drop, List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ n ih =>
    have hlt : k < p.length := by omega
    have hk' : p[k]? = some (p[k].1, p[k].2) := List.getElem?_eq_getElem hlt
    have hb : bs[k]? = some bs[k] := List.getElem?_eq_getElem (by omega)
    have e1 : (prog p).drop k = p[k].2 :: (prog p).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; simp [prog]
    have e2 : bs.flatten.drop (idx bs k) = bs[k] ++ bs.flatten.drop (idx bs (k + 1)) := by
      rw [flatten_drop, flatten_drop, List.drop_eq_getElem_cons (by omega), List.flatten_cons]
    rw [e1, e2, imageFrom_append, ← idx_succ hb, ← ih (by omega) (by omega)]
    simp only [ConLecheX86.Check.imageFrom]
    congr 1
    rw [ha k hlt]
    rcases block_image (l1 := l1) (l3 := l3) h hk' hb with ⟨h1, h2⟩ | ⟨x, h1, h2, h3⟩
    · rw [h1, image_none _ _ h2]; rfl
    · rw [h1, ax_clean h2, h3]
      simp only [imageFrom, sepConj_emp]
      rfl

omit l in
/-- After the last instruction no flag is live. -/
theorem tail_clean (h : trBlocks L p = some bs) {k : Nat}
    (hd : ∀ j d, k ≤ j → (prog p)[j]? = some d → ∀ i, d ≠ .instr i) : liveAt p k = .none := by
  by_cases hk : p.length ≤ k
  · exact liveAt_end hk
  obtain ⟨n, hn⟩ : ∃ n, p.length = k + n := ⟨p.length - k, by omega⟩
  clear hk
  induction n generalizing k with
  | zero => exact liveAt_end (by omega)
  | succ n ih =>
    have hk' : p[k]? = some (p[k].1, p[k].2) := List.getElem?_eq_getElem (by omega)
    obtain ⟨b, hb, ht⟩ := (trBlocks_get h).2 k _ _ hk'
    have hn := hd k p[k].2 (Nat.le_refl _) (by simp [prog, hk'])
    rw [liveAt_get hk']
    generalize p[k].1 = f at *
    generalize p[k].2 = d at *
    cases trDir_shape ht with
    | instr => exact absurd rfl (hn _)
    | label h1 => exact h1.trans (ih (fun j d hj => hd j d (by omega)) (by omega))
    | _ h1 => exact h1

/-! ## The bytes -/

theorem find_directive (q : AProg) [l : Layout q] {n : Nat} : ∀ {j : Nat}, n < q.toExecutable.sizeBefore j →
    ∃ i d, i < j ∧ q[i]? = some d ∧ q.toExecutable.sizeBefore i ≤ n ∧ n < q.toExecutable.sizeBefore i + l.size i
  | 0, h => by simp [Kraken.Executable.sizeBefore] at h
  | j + 1, h => by
    by_cases hj : n < q.toExecutable.sizeBefore j
    · obtain ⟨i, d, h1, h2⟩ := find_directive q hj
      exact ⟨i, d, by omega, h2⟩
    · cases hd : q[j]? with
      | some d => exact ⟨j, d, by omega, hd, by omega, by rw [← size_eq q hd]; exact h⟩
      | none =>
        have : q.toExecutable.sizeBefore (j + 1) = q.toExecutable.sizeBefore j := by
          have hl : q.length ≤ j := List.getElem?_eq_none_iff.mp hd
          have hl' : (q.toExecutable.program).length ≤ j := by
            apply List.getElem?_eq_none_iff.mp; rw [Layout.apply_getElem?, hd]; rfl
          unfold Kraken.Executable.sizeBefore
          rw [List.take_of_length_le hl', List.take_of_length_le (by omega)]
        omega

theorem idx_mono {bs : List (List ADir)} {j k : Nat} (h : j ≤ k) : idx bs j ≤ idx bs k := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ k ih =>
    by_cases e : j = k + 1
    · rw [e]; exact Nat.le_refl _
    · refine Nat.le_trans (ih (by omega)) ?_
      cases hb : bs[k]? with
      | some b => rw [idx_succ hb]; omega
      | none => simp [idx, List.take_add_one, hb]

theorem inBlock_at (a : Int64) (n m r : Nat) (hr : r < m) (x : Nat) (hx : x = (a.toBitVec.toNat + (n + r)) % 2 ^ 64) :
    V2.InBlock (a + .ofNat n).toBitVec m x := by
  refine ⟨r, hr, ?_⟩
  subst hx
  rw [Int64.toBitVec_add, BitVec.toNat_add]
  have : (Int64.ofNat n).toBitVec.toNat = n % 2 ^ 64 := by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  rw [this]
  omega

/-- The directives from `m` up to `n`, if none of them is an alignment and no flag is live at either end. -/
theorem codeSet_own (h : trBlocks L p = some bs) {c m n : Nat} (hn : n ≤ p.length)
    (hc : ∀ j d, m ≤ j → j < n → (prog p)[j]? = some d → ∀ a, d ≠ .align a none) (hm : liveAt p m = .none)
    (he : liveAt p n = .none) {x : Nat}
    (hx : V2.InBlock (ax p bs c m).toBitVec (pos p bs c n - pos p bs c m) x) : OwnSet (arm bs) x := by
  obtain ⟨r, hr, rfl⟩ := hx
  rw [pos, pos, he, hm, shift_none] at hr
  obtain ⟨j, d, h1, h2, h3, h4⟩ := find_directive (arm bs) (n := off bs m + r) (j := idx bs n) (by
    show _ < off bs n; omega)
  obtain ⟨k, b, i, g1, g2, g3, g4⟩ := flatten_split h1
  have hk' : p[k]? = some (p[k].1, p[k].2) := List.getElem?_eq_getElem (by omega)
  obtain ⟨b', g5, g6⟩ := (trBlocks_get h).2 k _ _ hk'
  obtain rfl := Option.some.inj (g2.symm.trans g5)
  have g7 := flatten_get g2 (List.getElem?_eq_getElem g3)
  rw [← g4] at g7
  have hd : d = b[i] := Option.some.inj (h2.symm.trans g7)
  have hmk : m ≤ k := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have e1 : idx bs (k + 1) ≤ idx bs m := idx_mono (by omega)
    rw [idx_succ g2] at e1
    have e2 : (arm bs).toExecutable.sizeBefore (j + 1) ≤ off bs m :=
      Kraken.Executable.sizeBefore_mono _ (by omega)
    rw [size_eq (arm bs) h2] at e2
    exact absurd (Nat.lt_of_lt_of_le h4 e2) (by omega)
  refine ⟨j, d, h2, ?_, ?_⟩
  · have hna := hc k p[k].2 hmk g1 (by simp [prog, hk'])
    rintro a rfl
    generalize p[k].1 = f at *
    generalize p[k].2 = d' at *
    cases trDir_shape g6 with
    | instr _ hi =>
      obtain ⟨y, hy⟩ := hi _ (List.getElem_mem g3)
      rw [← hd] at hy; cases hy
    | align => exact hna _ rfl
    | _ => simp at hd
  · rw [ax_clean hm, aa]
    refine inBlock_at l.start _ _ (off bs m + r - (arm bs).toExecutable.sizeBefore j) (by omega) _ ?_
    rw [Nat.add_sub_cancel' h3, Int64.toBitVec_add, BitVec.toNat_add, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    omega

/-- The addresses of the x86-64 data are addresses of the AArch64 data. -/
theorem imageSet_mem (h : trBlocks L p = some bs) (c : Nat) {l1 : Labels} {k : Nat} {d : XDir}
    (hd : (prog p)[k]? = some d) {x : Nat}
    (hx : V2.InBlock (ax p bs c k).toBitVec (@ConLecheX86.Check.dirImage l1 d (ax p bs c k)).length x) :
    ImageSet (arm bs) x := by
  obtain ⟨f, hk⟩ := prog_get hd
  obtain ⟨b, hb, _⟩ := (trBlocks_get h).2 k f d hk
  rcases block_image (l1 := l1) (l3 := (arm bs).toExecutable.labels) h hk hb with ⟨h1, _⟩ | ⟨y, rfl, h2, h3⟩
  · rw [h1] at hx
    obtain ⟨i, hi, _⟩ := hx
    simp at hi
  · rw [ax_clean h2, h3] at hx
    exact ⟨idx bs k, y, flatten_get (j := 0) hb rfl, hx⟩

end

end X86Arm
