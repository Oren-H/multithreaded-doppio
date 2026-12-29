import X86Arm.Process

/-!
# The process of the whole program

`process_arm`: whatever is proved of every run of the x86-64 process, at every placement of the x86-64 program, about
the exit status and the input, holds of every run of the AArch64 process.
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Sized Label Labels label! ZeroSizePrefix)
open Kraken.X64 (Host)
open ConLecheX86.Start (OsCall Input kernel sysStep entry OsEntries Exited)
open ConLecheX86.Check X86WP.Heap

theorem arm_dirImage_size {q : AProg} [l : Layout q] {k : Nat} {d : ADir} (hd : q[k]? = some d) {L : Labels} (a : Int64) :
    (@dirImage L d a).length ≤ l.size k := by
  unfold Layout.size
  rw [hd]
  cases d with
  | byteArray c =>
    show (c.data.toList.map _).length ≤ c.size
    rw [List.length_map, Array.length_toList]; exact Nat.le_refl _
  | word n e =>
    show ((Int.toBytes n _).map _).length ≤ n
    rw [List.length_map, Int.toBytes_length]; exact Nat.le_refl _
  | _ => exact Nat.zero_le _

/-! ## The routines in the x86-64 program -/

/-- Where the routine for `c` is in `holes`. -/
def holeAt : OsCall → Nat
  | .openat => 0 | .read => 2 | .mmap => 4 | .madvise => 6 | .write => 8 | .exit => 10

theorem holes_get (c : OsCall) :
    holes[holeAt c]? = some (.label c.name) ∧ holes[holeAt c + 1]? = some (.byteArray (blank 68)) := by
  cases c <;> exact ⟨rfl, rfl⟩

/-- The routines have an address each, and Kraken's step does not run there. -/
theorem os_entries [H : Host] {start rest : XProg} (h : Host.prog = start ++ (holes ++ rest)) : OsEntries := by
  have g1 (c : OsCall) : Host.prog[start.length + holeAt c]? = some (.label c.name) := by
    rw [h, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp (holes_get c).1).1]
    exact (holes_get c).1
  have g2 (c : OsCall) : Host.prog[start.length + holeAt c + 1]? = some (.byteArray (blank 68)) := by
    rw [h, List.getElem?_append_right (by omega), Nat.add_assoc, Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp (holes_get c).2).1]
    exact (holes_get c).2
  have sz (c : OsCall) : Host.layout.size (start.length + holeAt c + 1) = 68 := by
    unfold Layout.size; rw [g2 c]; rfl
  have e (c : OsCall) : entry c = Host.addrOf (start.length + holeAt c + 1) := label_next (g1 c)
  refine ⟨fun c c' he => ?_, fun c d post hs => ?_⟩
  · rw [e, e] at he
    have he := Host.sizeBefore_eq_of_addrOf_eq he
    have key : ∀ {c c' : OsCall}, holeAt c < holeAt c' → Host.exe.sizeBefore (start.length + holeAt c + 1) ≠
        Host.exe.sizeBefore (start.length + holeAt c' + 1) := by
      intro c c' hlt he
      have s1 : Host.exe.sizeBefore (start.length + holeAt c + 1 + 1) = _ + _ := size_eq Host.prog (g2 c)
      have s2 : Host.exe.sizeBefore (start.length + holeAt c + 1 + 1) ≤
        Host.exe.sizeBefore (start.length + holeAt c' + 1) := Kraken.Executable.sizeBefore_mono _ (by omega)
      have s3 := sz c
      rw [s1, s3] at s2
      have s2 : Host.exe.sizeBefore (start.length + holeAt c + 1) + 68 ≤ _ := s2
      omega
    have : holeAt c = holeAt c' := by
      rcases Nat.lt_trichotomy (holeAt c) (holeAt c') with h | h | h
      · exact absurd he (key h)
      · exact h
      · exact absurd he.symm (key h)
    revert this; cases c <;> cases c' <;> simp [holeAt]
  · rw [e] at hs
    have := stepX_at (p := Host.prog) (Rd := fun _ => True) (Wr := fun _ => True) (Ex := fun _ => True) (g2 c)
      (by have := sz c; exact this ▸ (by decide)) (all_allP hs)
    simp [Kraken.X64.Directive.interp, blank, ByteArray.isEmpty, ByteArray.size, AllP] at this

section
variable {L : LabelLive} {p : List (Live × XDir)} {A Z : List (List ADir)} {start sro code ro : XProg}
variable [l : WellFormedLayout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) (cells A Z).flatten]

variable (A Z) in
/-- The program that runs. -/
abbrev final : AProg := (cells A Z).flatten

variable (A Z) in
/-- The placement of what `translate` made, with data in the place of the routines. -/
@[reducible] def mid (h4 : Four (final A Z)) : WellFormedLayout (arm (blocks A Z)) :=
  fillWf (cells A Z) (filled_cells A Z) h4

omit l in
theorem idx_start (r : Nat) : idx (blocks A Z) (A.length + armHoles.length + r) =
    A.flatten.length + armHoles.length + idx Z r := by
  unfold idx blocks
  rw [Nat.add_assoc, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.take_append,
    List.take_of_length_le (by simp), List.length_map, Nat.add_sub_cancel_left]
  have : ∀ l : AProg, (List.map List.length (l.map ([·]))).sum = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, List.length_nil]; omega
  simp only [List.map_append, List.sum_append, this, List.length_flatten]
  omega

omit l in
/-- What is not a routine is as `translate` made it. -/
theorem cells_get {i : Nat} (hi : A.flatten.length + armHoles.length ≤ i) {x : ADir}
    (h : (arm (blocks A Z))[i]? = some x) : (cells A Z)[i]? = some [x] := by
  have e1 : (arm (blocks A Z)) = A.flatten ++ (armHoles ++ Z.flatten) := by
    simp only [arm, blocks, List.flatten_append, flatten_single]
  have e2 : filled.length = armHoles.length := (filled_parts _ osBlocks_ok).len
  rw [e1, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at h
  rw [cells, List.getElem?_append_right (by rw [List.length_map]; omega), List.getElem?_append_right (by rw [List.length_map]; omega),
    List.getElem?_map, List.length_map, e2, h]
  rfl

variable (W : Whole L p A Z start sro code ro) (h4 : Four (final A Z))

/-- The x86-64 placement with the shift `c`. -/
@[reducible] def Whole.host (c : Nat) (hc : c ≤ 2) : Host :=
  letI := mid A Z h4
  X86Arm.host (fill_four (filled_cells A Z) h4) W.tr W.head c hc

theorem Whole.addr {c : Nat} (hc : c ≤ 2) {k : Nat} (hk : k ≤ p.length) :
    letI := mid A Z h4
    @Host.addrOf (W.host h4 c hc) k = ax p (blocks A Z) c k :=
  letI := mid A Z h4
  ax_eq (fill_four (filled_cells A Z) h4) W.tr W.head hc hk

/-- **The data of the checker and of the start code**: the same bytes, at the same address, in the program that runs. -/
theorem Whole.data {c : Nat} (hc : c ≤ 2) {k : Nat} {d : XDir} (hd : (prog p)[k]? = some d)
    (hk : start.length + armHoles.length ≤ k) {l1 : Labels} :
    letI := W.host h4 c hc
    (∀ v, @ConLecheX86.Check.dirImage l1 d v = []) ∨ ∃ (i : Nat) (x : ADir), (final A Z)[i]? = some x ∧
      (final A Z).toExecutable.addrOf i = Host.addrOf k ∧
      ∀ v, @ConLecheX86.Check.dirImage l1 d v = @dirImage (final A Z).toExecutable.labels x v := by
  letI := mid A Z h4
  obtain ⟨f, hp⟩ := prog_get hd
  have hlt := (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨b, hb, _⟩ := (trBlocks_get W.tr).2 k f d hp
  rcases block_image (l1 := l1) (l3 := (final A Z).toExecutable.labels) W.tr hp hb with ⟨h1, _⟩ | ⟨x, rfl, h2, h3⟩
  · exact .inl h1
  · refine .inr ?_
    have g1 : (arm (blocks A Z))[idx (blocks A Z) k]? = some x := flatten_get (j := 0) hb rfl
    have g0 : A.flatten.length + armHoles.length ≤ idx (blocks A Z) k := by
      obtain ⟨r, rfl⟩ : ∃ r, k = A.length + armHoles.length + r := ⟨k - (A.length + armHoles.length), by have := W.len; omega⟩
      rw [idx_start]; omega
    have g2 := cells_get g0 g1
    refine ⟨idx (cells A Z) (idx (blocks A Z) k), x, flatten_get (j := 0) g2 rfl, ?_, h3⟩
    rw [W.addr h4 hc (Nat.le_of_lt hlt), ax_clean h2]
    exact (fill_at (filled_cells A Z) h4 (Nat.le_of_lt (List.getElem?_eq_some_iff.mp g1).1)).symm

theorem Whole.bytes {c : Nat} (hc : c ≤ 2) {k : Nat} {d : XDir} (hd : (prog p)[k]? = some d)
    (hk : start.length + armHoles.length ≤ k) {l1 : Labels} {m : DataMem} (hm : DataIn (final A Z) m) :
    letI := W.host h4 c hc
    BytesAt m (Host.addrOf k).toBitVec (@ConLecheX86.Check.dirImage l1 d (Host.addrOf k)) := by
  letI := W.host h4 c hc
  intro j b hj
  rcases W.data h4 hc hd hk (l1 := l1) with h | ⟨i, x, h1, h2, h3⟩
  · rw [h] at hj; simp at hj
  · rw [h3, ← h2] at hj
    rw [← h2]; exact hm i x h1 j b hj

theorem Whole.cells_own {c : Nat} (hc : c ≤ 2) {lo hi : Nat} (hlo : start.length + armHoles.length ≤ lo) {h : Heap}
    (hh : @CellsOf (W.host h4 c hc) lo hi h) {x : BitVec 64} {u} (hx : h.phys x = some u) :
    OwnSet (final A Z) x.toNat := by
  letI := W.host h4 c hc
  obtain ⟨k, d, n, k1, _, k2, k3, rfl⟩ := hh.2 x u hx
  rcases W.data h4 hc k2 (by omega) (l1 := Host.exe.labels) with h | ⟨i, x, h1, h2, h3⟩
  · have := h (Host.addrOf k)
    have k3 : n < (@ConLecheX86.Check.dirImage Host.exe.labels d (Host.addrOf k)).length := k3
    rw [this] at k3; simp at k3
  · have k3 : n < (@ConLecheX86.Check.dirImage Host.exe.labels d (Host.addrOf k)).length := k3
    rw [h3] at k3
    have := arm_dirImage_size h1 (L := (final A Z).toExecutable.labels) (Host.addrOf k)
    refine ⟨i, x, h1, ?_, n, by omega, ?_⟩
    · rintro a rfl; simp [dirImage] at k3
    · rw [h2, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The bytes of what `translate` made are bytes of the program that runs. -/
theorem own_final {x : Nat} (h : letI := mid A Z h4; OwnSet (arm (blocks A Z)) x) : OwnSet (final A Z) x := by
  letI := mid A Z h4
  have hf := filled_cells A Z
  obtain ⟨i, d, hd, hna, r, hr, rfl⟩ := h
  have hlt := (List.getElem?_eq_some_iff.mp hd).1
  obtain ⟨b, hb⟩ := hf.get hd
  have ha := fill_at hf h4 (Nat.le_of_lt hlt)
  have hs := fill_size hf h4 hd
  rw [ha]
  have hr : r < (fillLayout (arm (blocks A Z)) (cells A Z)).size i := hr
  obtain ⟨j, d', h1, h2, h3, h5⟩ := find_directive (final A Z) (n := off (cells A Z) i + r)
    (j := idx (cells A Z) (i + 1)) (by show _ < off (cells A Z) (i + 1); omega)
  rw [idx_succ hb] at h1
  have hij : idx (cells A Z) i ≤ j := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have e2 : (final A Z).toExecutable.sizeBefore (j + 1) ≤ off (cells A Z) i :=
      Kraken.Executable.sizeBefore_mono _ (by omega)
    rw [size_eq (final A Z) h2] at e2
    exact absurd (Nat.lt_of_lt_of_le h5 e2) (by omega)
  have hbj : b[j - idx (cells A Z) i]? = some d' := by
    have hl : j - idx (cells A Z) i < b.length := by omega
    have := flatten_get hb (List.getElem?_eq_getElem hl)
    rw [Nat.add_sub_cancel' hij] at this
    rw [List.getElem?_eq_getElem hl]; exact this.symm.trans h2
  refine ⟨j, d', h2, ?_, ?_⟩
  · rintro a rfl
    rcases hf.cell i d b hd hb with rfl | ⟨_, _, hi⟩
    · have := List.mem_of_getElem? hbj
      simp only [List.mem_singleton] at this
      exact hna a this.symm
    · rcases hi _ (List.mem_of_getElem? hbj) with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · have hr' : off (cells A Z) i + r - (final A Z).toExecutable.sizeBefore j < l.size j := by omega
    refine inBlock_at l.start _ _ _ hr' _ ?_
    rw [Nat.add_sub_cancel' h3]
    show ((l.start + Int64.ofNat (off (cells A Z) i)).toBitVec.toNat + r) % _ = _
    rw [Int64.toBitVec_add, BitVec.toNat_add, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    omega

/-! ## The two placements -/

omit l in
theorem align_clean {bs : List (List ADir)} (h : trBlocks L p = some bs) {k a : Nat}
    (hk : (prog p)[k]? = some (.align a none)) : liveAt p k = .none ∧ liveAt p (k + 1) = .none := by
  obtain ⟨f, hp⟩ := prog_get hk
  obtain ⟨b, _, ht⟩ := (trBlocks_get h).2 k _ _ hp
  cases trDir_shape ht with
  | align h1 h2 => exact ⟨(liveAt_get hp).trans h1, h2⟩

/-- Eight bytes below the stack pointer. -/
def Below (sp x : BitVec 64) : Prop := (x - (sp - 8#64)).toNat < 8

/-- **What the theorem about the start code asks of a placement `H`**: the checker's text `code` and `ro` is in it, its
data is in the memory `m` and not below the stack pointer `sp`, its instructions are bytes of the program. -/
structure Placed (H : Host) (image : Nat → Prop) (code ro : XProg) (m : DataMem) (sp : BitVec 64) (k0 k1 : Nat) :
    Prop where
  entries : OsEntries
  inCode : Code code k0
  inRo : Code ro k1
  own : ∀ x, V2.CodeSet code k0 x → image x
  data : ∃ himg, (textImage code ro k0 k1).holds himg ∧ himg.KMatches m ∧ ∀ x, Below sp x → himg.phys x = none

theorem Whole.placed {c : Nat} (hc : c ≤ 2) (hcode : ∀ d ∈ code, ∀ a, d ≠ .align a none) {m : DataMem}
    (hm : DataIn (final A Z) m) {sp : BitVec 64} (hsp : ∀ x, Below sp x → ¬ OwnSet (final A Z) x.toNat) :
    ∃ k0 k1, Placed (W.host h4 c hc) (OwnSet (final A Z)) code ro m sp k0 k1 := by
  letI l0 := mid A Z h4
  letI H := W.host h4 c hc
  let U : XProg := start ++ (holes ++ (gap1 ++ sro))
  have hlen : armHoles.length = holes.length := rfl
  have hU : start.length + holes.length ≤ U.length := by
    simp only [U, List.length_append]; omega
  have e0 : Host.prog = U ++ (gap1 ++ (code ++ (gap1 ++ ro))) := by
    show prog p = _; rw [W.eq]; simp [U, restText]
  have hplen : p.length = U.length + (1 + (code.length + (1 + ro.length))) := by
    have e0 : prog p = U ++ (gap1 ++ (code ++ (gap1 ++ ro))) := e0
    have := congrArg List.length e0
    simp only [prog, List.length_map, List.length_append, gap1, List.length_cons, List.length_nil] at this
    omega
  have ga : (prog p)[U.length]? = some (.align gapDir none) := by
    show Host.prog[_]? = _
    rw [e0, List.getElem?_append_right (Nat.le_refl _)]; simp [gap1]
  have gb : (prog p)[U.length + 1 + code.length]? = some (.align gapDir none) := by
    show Host.prog[_]? = _
    rw [e0, List.getElem?_append_right (by omega), List.getElem?_append_right (by simp [gap1]; omega),
      List.getElem?_append_right (by simp [gap1]; omega)]
    simp [gap1, show U.length + 1 + code.length - U.length - 1 - code.length = 0 by omega]
  have gc (j : Nat) (d : XDir) (hj : code[j]? = some d) : (prog p)[U.length + 1 + j]? = some d := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    show Host.prog[_]? = _
    rw [e0, List.getElem?_append_right (by omega), List.getElem?_append_right (by simp [gap1]; omega),
      List.getElem?_append_left (by simp [gap1]; omega)]
    simpa [gap1, show U.length + 1 + j - U.length - 1 = j by omega] using hj
  have gr (j : Nat) (d : XDir) (hj : ro[j]? = some d) : (prog p)[U.length + 1 + code.length + 1 + j]? = some d := by
    show Host.prog[_]? = _
    rw [e0, List.getElem?_append_right (by omega), List.getElem?_append_right (by simp [gap1]; omega),
      List.getElem?_append_right (by simp [gap1]; omega), List.getElem?_append_right (by simp [gap1]; omega)]
    simpa [gap1, show U.length + 1 + code.length + 1 + j - U.length - 1 - code.length - 1 = j by omega] using hj
  refine ⟨U.length + 1, U.length + 1 + code.length + 1, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact os_entries (start := start) (rest := gap1 ++ (sro ++ (gap1 ++ (code ++ (gap1 ++ ro))))) W.eq
  · show code <+: Host.prog.drop _
    rw [e0, ← List.append_assoc, show U.length + 1 = (U ++ gap1).length by simp [gap1], List.drop_left]
    exact List.prefix_append _ _
  · show ro <+: Host.prog.drop _
    rw [e0, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      show U.length + 1 + code.length + 1 = (U ++ gap1 ++ code ++ gap1).length by simp [gap1]; omega, List.drop_left]
    exact List.prefix_refl _
  · intro x hx
    refine own_final h4 (codeSet_own W.tr (c := c) (m := U.length + 1) (n := U.length + 1 + code.length) (by omega) ?_
      (align_clean W.tr ga).2 (align_clean W.tr gb).1 ?_)
    · intro j d h1 h2 hd a
      have hj : code[j - (U.length + 1)]? = some code[j - (U.length + 1)] := List.getElem?_eq_getElem (by omega)
      have := gc _ _ hj
      rw [Nat.add_sub_cancel' h1, hd] at this
      rw [Option.some.inj this]
      exact hcode _ (List.getElem_mem _) a
    · unfold V2.CodeSet at hx
      have a1 : Host.addrOf (U.length + 1) = ax p (blocks A Z) c (U.length + 1) := W.addr h4 hc (by omega)
      have b1 : Host.exe.sizeBefore (U.length + 1) = pos p (blocks A Z) c (U.length + 1) :=
        place_before (fill_four (filled_cells A Z) h4) W.tr W.head hc (by omega)
      have b2 : Host.exe.sizeBefore (U.length + 1 + code.length) = pos p (blocks A Z) c (U.length + 1 + code.length) :=
        place_before (fill_four (filled_cells A Z) h4) W.tr W.head hc (by omega)
      rw [a1, b1, b2] at hx
      exact hx
  · obtain ⟨h1, p1, c1, k1⟩ := image_heap (m := m) (U.length + 1) code 0 fun j d hj =>
      ⟨gc j d hj, W.bytes h4 hc (gc j d hj) (by omega) hm⟩
    obtain ⟨h2, p2, c2, k2⟩ := image_heap (m := m) (U.length + 1 + code.length + 1) ro 0 fun j d hj =>
      ⟨gr j d hj, W.bytes h4 hc (gr j d hj) (by omega) hm⟩
    refine ⟨h1.union h2, ⟨h1, h2, c1.disjoint c2 (by omega), rfl, p1, p2⟩, kmatches_union k1 k2, fun x hx => ?_⟩
    have n1 : h1.phys x = none := by
      cases e : h1.phys x with
      | none => rfl
      | some u => exact absurd (W.cells_own h4 hc (by omega) c1 e) (hsp x hx)
    have n2 : h2.phys x = none := by
      cases e : h2.phys x with
      | none => rfl
      | some u => exact absurd (W.cells_own h4 hc (by omega) c2 e) (hsp x hx)
    show (h1.phys x).or (h2.phys x) = none
    rw [n1, n2]; rfl

end

/-! ## The theorem -/

/-- The state of the x86-64 process that belongs to the state `t` in which the kernel starts the AArch64 process. -/
def started (t : AData) : XData := view { t with regs := { t.regs with X4 := t.regs.SP } }

/-- **The AArch64 process does what the x86-64 process does.** Let every run of the x86-64 process from its start,
at every placement of its program, come to `os_exit` with `Q` of the exit status and the input. Then every run of the
process of the program that `translateWhole` makes, from the state `p` in which the kernel starts it, comes to its exit
with `Q` of the exit status and the input. -/
theorem process_arm {live : Nat → Live} {L : LabelLive} {start sro code ro : XProg} {q : AProg}
    (hq : translateWhole live L start sro code ro = some q) (hcode : ∀ d ∈ code, ∀ a, d ≠ .align a none)
    [l : WellFormedLayout q] (h4 : Four q) {args : List (List UInt8)} {p0 : Proc} (he : Entry q args p0)
    {Q : UInt64 → Option Input → Prop}
    (hx : ∀ (H : Host) (k0 k1 : Nat), Host.prog = start ++ restText sro code ro →
      Placed H (OwnSet q) code ro p0.m.data.dmem p0.m.data.regs.SP.toBitVec k0 k1 →
      Eventually (sysStep (OwnSet q)) (fun x => Exited x ∧ Q x.m.data.regs.rdi x.input)
        ⟨⟨started p0.m.data, Host.addrOf 0⟩, none⟩) :
    Eventually (procStep q (OwnSet q)) (fun p => AtExit q p ∧ Q p.m.data.regs.X0 p.input) p0 := by
  obtain ⟨p, A, Z, W, rfl⟩ := translateWhole_split hq
  letI l0 := mid A Z h4
  have h4' : Four (arm (blocks A Z)) := fill_four (filled_cells A Z) h4
  have hos (c : OsCall) : c.name ∈ Program.labels (prog p) := by
    refine mem_labels (i := start.length + holeAt c) ?_
    rw [W.eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, restText,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp (holes_get c).1).1]
    exact (holes_get c).1
  have h0 : (prog p)[0]? = some (.label "_start") := by
    rw [W.eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp W.first).1]; exact W.first
  have hs (c : OsCall) : Sits (cells A Z).flatten c.name (routine c) :=
    sits_part A Z (b := (c.name, routine c)) (List.mem_append_left _ (List.mem_map.mpr
      ⟨c, by cases c <;> simp [calls], rfl⟩))
  obtain ⟨⟨t, v⟩, input⟩ := p0
  obtain ⟨hpc, hal, hargs, hst, hdata, hin⟩ := he
  dsimp only at hpc hal hargs hst hdata hin hx
  subst hin
  obtain ⟨i, ei, hi⟩ := sits_part A Z (b := ("_arm_start", armStart)) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  obtain rfl : v = _ := hpc.trans ei
  refine start_run hi t none (block_run (filled_cells A Z) h4 hs ?_ |> fun h => eventually_trans _ _ _ _ h fun _ h => h)
  let t1 : AData := { t with regs := { t.regs with X4 := t.regs.SP } }
  have run (c : Nat) (hc : c ≤ 2) : letI := W.host h4 c hc
      Eventually (sysStep (OwnSet (cells A Z).flatten)) (fun x => Exited x ∧ Q x.m.data.regs.rdi x.input)
        ⟨⟨started t, Host.addrOf 0⟩, none⟩ := by
    obtain ⟨k0, k1, hp⟩ := W.placed h4 hc hcode hdata (fun x hx => (hst x hx).2)
    exact hx (W.host h4 c hc) k0 k1 W.eq hp
  have adr (c : Nat) (hc : c ≤ 2) : (letI := W.host h4 c hc; Host.addrOf 0) =
      (letI := placeWf h4' W.tr W.head c hc; @Labels.label! (prog p).toExecutable.labels "_start") :=
    (letI := placeWf h4' W.tr W.head c hc; (label_addr (prog p) h0).symm)
  have ha : At p (blocks A Z) .none
      (letI := W.host h4 1 (by omega); Host.addrOf 0) (letI := W.host h4 2 (by omega); Host.addrOf 0)
      (@Labels.label! (cells A Z).flatten.toExecutable.labels "_start") := by
    rw [adr 1, adr 2, ← fill_same (filled_cells A Z) h4]
    obtain ⟨g, hg, ha⟩ := label_at h4' W.tr W.head W.entry
    have e : g = .none := by simpa using hg
    exact e ▸ ha
  refine eventually_weaken _ _ _ _ ?_ (runs_os h4' W.tr W.head W.os hos (run 1 (by omega)) (run 2 (by omega)) ha
    (rel_view t1))
  rintro ⟨⟨d, w⟩, input⟩ ⟨g, s, v1, v2, ha', hr, hp⟩
  have ent := LabAt.clean (fun n f hn => label_at h4' W.tr W.head hn) (W.os .exit)
  have hf : g = .none := by
    dsimp only at ha'
    rcases ha' with ⟨k, hk⟩ | _
    · refine Classical.byContradiction fun hf => ?_
      rcases hp with ⟨hp, _⟩ | ⟨hp, _⟩
      · exact live_not_label h4' W.tr W.head (W.os .exit) (hos _) hk hf (.inl rfl) hp
      · exact live_not_label h4' W.tr W.head (W.os .exit) (hos _) hk hf (.inr rfl) hp
    · rfl
  subst hf
  obtain ⟨e1, e2⟩ := ha'.clean
  dsimp only at e1 e2
  subst e1
  subst e2
  obtain ⟨j, ej, hj⟩ := hs .exit
  have hw : v2 = (cells A Z).flatten.toExecutable.addrOf j := by
    rw [← ej, ← fill_same (filled_cells A Z) h4]
    rcases hp with ⟨hp, _⟩ | ⟨hp, _⟩
    · exact hp.trans ent.1
    · exact hp.trans ent.2
  have hQ : Q d.regs.X7 input := by
    have : d.regs.X7 = s.regs.rdi := congrArg Kraken.X64.Reg64s.rdi (view_of_rel hr).1
    rw [this]; exact hp.elim And.right And.right
  subst hw
  refine eventually_weaken _ _ _ _ ?_ (exit_run hj d input)
  rintro ⟨m, input'⟩ ⟨h1, h2, h3⟩
  refine ⟨h1, ?_⟩
  dsimp only at h2 h3 ⊢
  rw [h2, h3]
  exact hQ

end X86Arm
