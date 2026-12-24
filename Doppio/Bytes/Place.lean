module

public import Doppio.Bytes.Meaning
public import Kraken.X64.Monotonicity
public import Kraken.X64.OmniSemantics

open Kraken.X64

/-!
# A placement of Kraken from the bytes of a binary

`Holds L s o ds o'` (`Doppio/Bytes/Walk.lean`) says that the directives `ds` are what a section holds. The statement
about the checker's text is about a placement of Kraken: a program with a layout (`Kraken/Layout.lean`), in which each
instruction has a size and each directive an address. This file joins the two. Nothing here is trusted: it is the
proof that the binary's own placement is one of the placements of that statement.

* `instrSizeAt`: the size the layout gives an instruction: the length of what `decode` reads at its place.
* `seg_addr`: in a program that holds `ds` at the index `K`, with those sizes and with `ds` laid over a section
  from the address of `K`, the directive `i` of `ds` is at the address of its offset in the section.
* `seg_label`: a label of `ds` is, in the labels `L` of `Holds`, at the address the layout gives it.
* `seg_instr`: at the address of an instruction of `ds`, Kraken's step of the program runs what `decode` reads
  from the section there (`Decoded.interp`, with no label).
-/

public section

namespace Doppio.Bytes

open Kraken (Labels label? label! Layout WellFormedLayout)
open ConLecheX86.Check (dirImage)

/-! ## The address of an offset -/

theorem Section.at_add (s : Section) (o n : Nat) : s.at (o + n) = s.at o + Int64.ofNat n := by
  simp only [Section.at, ← Nat.add_assoc, Int64.ofNat_add]

/-! ## A walk, cut at a directive -/

section Walk

variable [Labels] (s : Section)

/-- A walk over `ds` passes the offset before its directive `i`. -/
theorem walk_take {ds : Program} {o o' : Nat} (h : walk s o ds = some o') (i : Nat) :
    ∃ oi, walk s o (ds.take i) = some oi ∧ walk s oi (ds.drop i) = some o' := by
  have e : walk s o (ds.take i ++ ds.drop i) = some o' := by rw [List.take_append_drop]; exact h
  rw [walk_append] at e
  exact Option.bind_eq_some_iff.mp e

/-- A walk over `ds` takes its directive `i` with `step`. -/
theorem walk_at {ds : Program} {o o' : Nat} (h : walk s o ds = some o') {i : Nat} {d : Directive}
    (hd : ds[i]? = some d) :
    ∃ oi oi', walk s o (ds.take i) = some oi ∧ step s oi d = some oi' ∧
      walk s o (ds.take (i + 1)) = some oi' := by
  obtain ⟨oi, h1, h2⟩ := walk_take s h i
  have hlt : i < ds.length := (List.getElem?_eq_some_iff.mp hd).1
  have hdrop : ds.drop i = d :: ds.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hd)
  rw [hdrop] at h2
  have h3 : (step s oi d).bind (fun o' => walk s o' (ds.drop (i + 1))) = some o' := h2
  obtain ⟨oi', h4, -⟩ := Option.bind_eq_some_iff.mp h3
  refine ⟨oi, oi', h1, h4, ?_⟩
  have e : ds.take (i + 1) = ds.take i ++ [d] := by
    rw [List.take_add_one, hd]; rfl
  rw [e, walk_append, h1]
  show (step s oi d).bind (fun o' => some o') = some oi'
  rw [h4]; rfl

/-- What `step` says of a label. -/
theorem step_label {o o' : Nat} {l : Kraken.Label} (h : step s o (.label l) = some o') :
    o' = o ∧ label? l = some (s.at o) := by
  simp only [step] at h
  split at h
  · rename_i hl
    exact ⟨(Option.some.inj h).symm, hl⟩
  · exact nomatch h

/-- What `step` says of an instruction. -/
theorem step_instr {o o' : Nat} {i : Instr} (h : step s o (.instr i) = some o') :
    ∃ d n, decode (s.bytes o 15) = some (d, n) ∧ resolve ⟨s.at o, s.at (o + n)⟩ i = some d ∧ o' = o + n := by
  simp only [step] at h
  split at h
  · rename_i d n hdec
    split at h
    · rename_i hres
      exact ⟨d, n, hdec, hres, (Option.some.inj h).symm⟩
    · exact nomatch h
  · exact nomatch h

/-- What `step` says of a byte array. -/
theorem step_byteArray {o o' : Nat} {arr : ByteArray} (h : step s o (.byteArray arr) = some o') :
    o' = o + arr.size ∧
      (s.bytes o arr.size).map (BitVec.ofNat 8) = dirImage (.byteArray arr) (s.at o) := by
  have hl : (dirImage (.byteArray arr) (s.at o)).length = arr.size := by
    show (arr.data.toList.map (·.toBitVec)).length = arr.size
    rw [List.length_map, Array.length_toList]
    rfl
  simp only [step] at h
  split at h
  · rename_i himg
    rw [hl] at himg h
    exact ⟨(Option.some.inj h).symm, himg⟩
  · exact nomatch h

/-- What `step` says of a data word. -/
theorem step_word {o o' : Nat} {n : Nat} {e : ConstExpr} (h : step s o (.word n e) = some o') :
    o' = o + n ∧ (s.bytes o n).map (BitVec.ofNat 8) = dirImage (.word n e) (s.at o) := by
  have hl : (dirImage (.word n e) (s.at o)).length = n := by
    show ((Int.toBytes n _).map (·.toBitVec)).length = n
    rw [List.length_map, Int.toBytes_length]
  simp only [step] at h
  split at h
  · rename_i himg
    rw [hl] at himg h
    exact ⟨(Option.some.inj h).symm, himg⟩
  · exact nomatch h

/-- **The size of the instruction at the index `i` of `ds`**, when `ds` is laid over the section from `o`: the
length of what `decode` reads at the offset the walk has reached (1 where there is no such instruction). -/
@[expose] def instrSizeAt (o : Nat) (ds : Program) (i : Nat) : Nat :=
  match walk s o (ds.take i) with
  | some oi =>
    match decode (s.bytes oi 15) with
    | some (_, n) => n
    | none => 1
  | none => 1

theorem instrSizeAt_pos (o : Nat) (ds : Program) (i : Nat) : 0 < instrSizeAt s o ds i := by
  unfold instrSizeAt
  split
  · split
    · rename_i h
      exact (decode_pos h).1
    · exact Nat.one_pos
  · exact Nat.one_pos

/-- `step` does not go back. -/
theorem step_le {o o' : Nat} {d : Directive} (h : step s o d = some o') : o ≤ o' := by
  cases d with
  | instr i => obtain ⟨_, n, -, -, rfl⟩ := step_instr s h; exact Nat.le_add_right _ _
  | label l => exact Nat.le_of_eq (step_label s h).1.symm
  | byteArray arr => exact (step_byteArray s h).1 ▸ Nat.le_add_right _ _
  | word n e => exact (step_word s h).1 ▸ Nat.le_add_right _ _
  | align _ _ => simp [step] at h
  | nop _ => simp [step] at h
  | nops _ => simp [step] at h

/-- A walk does not go back. -/
theorem walk_le : ∀ {ds : Program} {o o' : Nat}, walk s o ds = some o' → o ≤ o'
  | [], _, _, h => Nat.le_of_eq (Option.some.inj h)
  | d :: ds, o, o', h => by
    have h' : (step s o d).bind (fun o₁ => walk s o₁ ds) = some o' := h
    obtain ⟨o₁, h1, h2⟩ := Option.bind_eq_some_iff.mp h'
    exact Nat.le_trans (step_le s h1) (walk_le h2)

/-- A label of the directives of a walk is, in the labels of the walk, at the address of an offset between the
two ends of the walk. -/
theorem walk_label : ∀ {ds : Program} {o o' : Nat}, walk s o ds = some o' →
    ∀ {l : Kraken.Label}, l ∈ Kraken.Program.labels ds → ∃ a, o ≤ a ∧ a ≤ o' ∧ label? l = some (s.at a)
  | [], _, _, _, _, hl => nomatch hl
  | d :: ds, o, o', h, l, hl => by
    have h' : (step s o d).bind (fun o₁ => walk s o₁ ds) = some o' := h
    obtain ⟨o₁, h1, h2⟩ := Option.bind_eq_some_iff.mp h'
    have le1 := step_le s h1
    have tail : l ∈ Kraken.Program.labels ds → ∃ a, o ≤ a ∧ a ≤ o' ∧ label? l = some (s.at a) := fun hl' => by
      obtain ⟨a, ha1, ha2, ha3⟩ := walk_label h2 hl'
      exact ⟨a, Nat.le_trans le1 ha1, ha2, ha3⟩
    cases d with
    | label l' =>
      have hl' : l = l' ∨ l ∈ Kraken.Program.labels ds := by
        simpa [Kraken.Program.labels, List.filterMap_cons] using hl
      rcases hl' with rfl | hl'
      · exact ⟨o, Nat.le_refl _, Nat.le_trans le1 (walk_le s h2), (step_label s h1).2⟩
      · exact tail hl'
    | instr i => exact tail (by simpa [Kraken.Program.labels, List.filterMap_cons] using hl)
    | byteArray arr => exact tail (by simpa [Kraken.Program.labels, List.filterMap_cons] using hl)
    | word n e => exact tail (by simpa [Kraken.Program.labels, List.filterMap_cons] using hl)
    | align _ _ => simp [step] at h1
    | nop _ => simp [step] at h1
    | nops _ => simp [step] at h1

end Walk

/-! ## A part of a program laid over a section -/

/-- **`ds` is a part of `prog` that the section `s` holds**: `ds` sits in `prog` from the index `K`; the layout
gives each of its instructions the size of the instruction's bytes; and laid over `s` from the offset `o`, `ds` is
what `s` holds up to the offset `o'` (`Holds`), with the labels `L`. -/
structure Seg (L : Labels) (prog : Program) (l : Layout prog) (s : Section) (K o : Nat) (ds : Program) (o' : Nat) :
    Prop where
  sits : ∀ i, i < ds.length → prog[K + i]? = ds[i]?
  sizes : ∀ i inst, ds[i]? = some (.instr inst) → l.instrSize (K + i) = @instrSizeAt L s o ds i
  holds : @walk L s o ds = some o'

namespace Seg

variable {L : Labels} {prog : Program} {l : Layout prog} {s : Section} {K o o' : Nat} {ds : Program}

/-- The size the layout gives the directive `i` of the part is the number of bytes `step` takes for it. -/
theorem size_at (h : Seg L prog l s K o ds o') {i : Nat} {d : Directive} {oi oi' : Nat}
    (hd : ds[i]? = some d) (h1 : @walk L s o (ds.take i) = some oi) (h2 : @step L s oi d = some oi') :
    l.size (K + i) = oi' - oi ∧ oi ≤ oi' := by
  have hlt : i < ds.length := (List.getElem?_eq_some_iff.mp hd).1
  have hp : prog[K + i]? = some d := (h.sits i hlt).trans hd
  unfold Layout.size
  rw [hp]
  cases d with
  | instr inst =>
    obtain ⟨dd, n, hdec, -, rfl⟩ := @step_instr L s _ _ _ h2
    show l.instrSize (K + i) = _ ∧ _
    rw [h.sizes i inst hd]
    unfold instrSizeAt
    rw [h1]
    simp only [hdec]
    omega
  | label lbl =>
    obtain ⟨rfl, -⟩ := @step_label L s _ _ _ h2
    exact ⟨by simp, Nat.le_refl _⟩
  | byteArray arr =>
    obtain ⟨rfl, -⟩ := @step_byteArray L s _ _ _ h2
    exact ⟨by simp, Nat.le_add_right _ _⟩
  | word n e =>
    obtain ⟨rfl, -⟩ := @step_word L s _ _ _ _ h2
    exact ⟨by simp, Nat.le_add_right _ _⟩
  | align _ _ => simp [step] at h2
  | nop _ => simp [step] at h2
  | nops _ => simp [step] at h2

/-- The bytes before the directive `i` of the part are the bytes the walk has passed. -/
theorem sizeBefore (h : Seg L prog l s K o ds o') :
    ∀ i, i ≤ ds.length → ∃ oi, @walk L s o (ds.take i) = some oi ∧ o ≤ oi ∧
      prog.toExecutable.sizeBefore (K + i) = prog.toExecutable.sizeBefore K + (oi - o) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨o, rfl, Nat.le_refl _, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨oi, h1, hle, hsz⟩ := ih (by omega)
    have hlt : i < ds.length := by omega
    have hd : ds[i]? = some ds[i] := List.getElem?_eq_getElem hlt
    obtain ⟨oi₂, oi', h1', h2, h3⟩ := @walk_at L s _ _ _ h.holds _ _ hd
    obtain rfl : oi₂ = oi := Option.some.inj (h1'.symm.trans h1)
    obtain ⟨hsize, hle'⟩ := h.size_at hd h1 h2
    have hc : prog.toExecutable.program[K + i]? = some { directive := ds[i], size := l.size (K + i) } := by
      rw [Layout.apply_getElem?, (h.sits i hlt).trans hd]; rfl
    refine ⟨oi', h3, by omega, ?_⟩
    rw [← Nat.add_assoc, Kraken.Executable.sizeBefore_succ _ hc, hsz]
    show _ + _ + l.size (K + i) = _
    rw [hsize]
    omega

/-- The address of the directive `i` of the part is the address of its offset in the section. -/
theorem addr (h : Seg L prog l s K o ds o') (hK : prog.toExecutable.addrOf K = s.at o) {i oi : Nat}
    (hi : i ≤ ds.length) (h1 : @walk L s o (ds.take i) = some oi) :
    prog.toExecutable.addrOf (K + i) = s.at oi := by
  obtain ⟨oi₂, h1', hle, hsz⟩ := h.sizeBefore i hi
  obtain rfl : oi₂ = oi := Option.some.inj (h1'.symm.trans h1)
  have e : oi₂ = o + (oi₂ - o) := by omega
  rw [e, Section.at_add, ← hK]
  simp only [Kraken.Executable.addrOf, hsz, Int64.ofNat_add, Int64.add_assoc]

/-- The part ends at the offset `o'`. -/
theorem total (h : Seg L prog l s K o ds o') :
    o ≤ o' ∧ prog.toExecutable.sizeBefore (K + ds.length) = prog.toExecutable.sizeBefore K + (o' - o) := by
  obtain ⟨oi, h1, hle, hsz⟩ := h.sizeBefore ds.length (Nat.le_refl _)
  rw [List.take_length] at h1
  obtain rfl : oi = o' := Option.some.inj (h1.symm.trans h.holds)
  exact ⟨hle, hsz⟩

/-- A label of the part is, in the labels `L`, at the address the layout gives it. -/
theorem label (h : Seg L prog l s K o ds o') (hK : prog.toExecutable.addrOf K = s.at o) {i : Nat}
    {lbl : Kraken.Label} (hd : ds[i]? = some (.label lbl)) :
    L.label? lbl = some (prog.toExecutable.addrOf (K + i)) := by
  have hlt : i < ds.length := (List.getElem?_eq_some_iff.mp hd).1
  obtain ⟨oi, oi', h1, h2, -⟩ := @walk_at L s _ _ _ h.holds _ _ hd
  rw [h.addr hK (Nat.le_of_lt hlt) h1]
  exact (@step_label L s _ _ _ h2).2

end Seg

/-! ## What `resolve` gives names no label -/

section NoLabels

variable [Labels] (p : Std.Rco Int64)

theorem numAddr_usedLabels (a : AddrExpr) : (numAddr p a).usedLabels = [] := rfl

theorem numRM_usedLabels {w : Width} (o : RegOrMem w) : (numRM p o).usedLabels = [] := by
  cases o <;> rfl

theorem numOperand_usedLabels {w : Width} (o : Operand w) : (numOperand p o).usedLabels = [] := by
  cases o with
  | regOrMem m => exact numRM_usedLabels p m
  | imm v => rfl

theorem numCount_usedLabels (c : ShiftCountExpr) : (numCount p c).usedLabels = [] := by
  cases c <;> rfl

/-- An operation with every constant as a number names no label. -/
theorem numOperation_usedLabels {w : Width} (op op' : Operation w) (h : numOperation p op = some op') :
    op'.usedLabels = [] := by
  cases op
  case jmp t => cases t <;> cases h; rfl
  case call t => cases t <;> cases h; rfl
  case imul d s1 s2 =>
    cases h
    cases d <;>
      simp [Operation.usedLabels, numRM_usedLabels, numOperand_usedLabels, Option.elim]
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (cases h
       simp [Operation.usedLabels, numRM_usedLabels, numOperand_usedLabels, numCount_usedLabels])

end NoLabels

/-- An instruction as the one directive of a list: Kraken's `Directives.interp` runs it at `[pc, pc + n)`. -/
theorem interp_single {L : Labels} (i : Instr) (n : Nat) (s : MachineData) (pc : Int64)
    (r : Int64 → MachineData → Effects) :
    @Directives.interp L [{ directive := .instr i, size := n }] s pc r =
      @Instr.interp L i s ⟨pc, pc + .ofNat n⟩ (fun m => r (pc + .ofNat n) m) r := rfl

/-- **What `resolve` gives runs the same with any labels**: it names none. -/
theorem resolve_labels {L : Labels} {p : Std.Rco Int64} {i : Instr} {d : Decoded} (h : @resolve L p i = some d)
    (L₁ L₂ : Labels) (s : MachineData) (pc : Int64) (n : Nat) (r : Int64 → MachineData → Effects) :
    @Decoded.interp L₁ d s ⟨pc, pc + .ofNat n⟩ (fun m => r (pc + .ofNat n) m) r =
      @Decoded.interp L₂ d s ⟨pc, pc + .ofNat n⟩ (fun m => r (pc + .ofNat n) m) r := by
  cases d with
  | jcc cc rel => rfl
  | syscall => rfl
  | instr i' =>
    have hu : i'.usedLabels = [] := by
      cases i with
      | avx a w op => simp [resolve] at h
      | regular a w op =>
        simp only [resolve] at h
        split at h
        · split at h
          · split at h <;> simp at h
          · cases hop : @numOperation L p _ op with
            | none => simp [hop] at h
            | some op' =>
              simp only [hop, Option.map_some, Option.some.injEq, Decoded.instr.injEq] at h
              subst h
              exact @numOperation_usedLabels L p _ op op' hop
        · simp at h
    let E : Labels := ⟨fun _ => none⟩
    have hE (L' : Labels) : E ⊆ L' := fun l a ha => nomatch ha
    have e (L' : Labels) :
        @Instr.interp E i' s ⟨pc, pc + .ofNat n⟩ (fun m => r (pc + .ofNat n) m) r =
          @Instr.interp L' i' s ⟨pc, pc + .ofNat n⟩ (fun m => r (pc + .ofNat n) m) r := by
      rw [← interp_single, ← interp_single]
      refine Directives.interp_mono (hE L') _ ?_ s pc r
      intro c hc lbl hl
      rw [List.mem_singleton.mp hc] at hl
      exact absurd (hu ▸ hl : lbl ∈ []) List.not_mem_nil
    show @Instr.interp L₁ i' _ _ _ _ = @Instr.interp L₂ i' _ _ _ _
    rw [← e L₁, ← e L₂]

/-! ## Kraken's step at an instruction of a part -/

/-- **At the address of an instruction of a part, Kraken's step of the program runs what `decode` reads from the
section there.** The instruction `i` of the part sits at the offset `oi`; `decode` reads `dd`, of `n` bytes,
inside the part; and Kraken's step of the program, at that address, is `Decoded.interp` of `dd` at
`[at oi, at (oi + n))`, with any labels `L'` (`dd` names none). The labels of the program are among `L`, and the
instruction's own labels are labels of the program. -/
theorem Seg.instr {L : Labels} {prog : Program} [W : WellFormedLayout prog] {s : Section} {K o o' : Nat}
    {ds : Program} (h : Seg L prog W.toLayout s K o ds o') (hK : prog.toExecutable.addrOf K = s.at o)
    (hsub : prog.toExecutable.labels ⊆ L) {i : Nat} {inst : Instr} (hd : ds[i]? = some (.instr inst))
    (hused : ∀ lbl ∈ inst.usedLabels, (prog.toExecutable.labels.label? lbl).isSome) :
    ∃ oi dd n, decode (s.bytes oi 15) = some (dd, n) ∧ oi + n ≤ o' ∧
      prog.toExecutable.addrOf (K + i) = s.at oi ∧
      ∀ (L' : Labels) (data : MachineData) (ret : MachineState → Effects),
        Executable.step prog.toExecutable ⟨data, s.at oi⟩ ret =
          @Decoded.interp L' dd data ⟨s.at oi, s.at (oi + n)⟩ (fun m => ret ⟨m, s.at (oi + n)⟩)
            (fun a m => ret ⟨m, a⟩) := by
  have hlt : i < ds.length := (List.getElem?_eq_some_iff.mp hd).1
  obtain ⟨oi, oi', h1, h2, h3⟩ := @walk_at L s _ _ _ h.holds _ _ hd
  obtain ⟨dd, n, hdec, hres, rfl⟩ := @step_instr L s _ _ _ h2
  have haddr : prog.toExecutable.addrOf (K + i) = s.at oi := h.addr hK (Nat.le_of_lt hlt) h1
  obtain ⟨hsize, -⟩ := h.size_at hd h1 h2
  have hn : 0 < n := (decode_pos hdec).1
  have hsize' : W.toLayout.size (K + i) = n := by rw [hsize]; omega
  have hp : prog[K + i]? = some (.instr inst) := (h.sits i hlt).trans hd
  have hle : oi + n ≤ o' := by
    obtain ⟨o₂, h4, h5⟩ := @walk_take L s _ _ _ h.holds (i + 1)
    obtain rfl : o₂ = oi + n := Option.some.inj (h4.symm.trans h3)
    exact @walk_le L s _ _ _ h5
  refine ⟨oi, dd, n, hdec, hle, haddr, fun L' data ret => ?_⟩
  unfold Executable.step
  dsimp only
  rw [← haddr, Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf prog hp (by rw [hsize']; exact hn)),
    Directives.interp_mono hsub _ (fun c hc lbl hl => by
      rw [List.mem_singleton.mp hc] at hl; exact hused lbl hl),
    hsize', interp_single, haddr, Section.at_add]
  have hres' : @resolve L ⟨s.at oi, s.at oi + Int64.ofNat n⟩ inst = some dd := by
    rw [← Section.at_add]; exact hres
  exact (@resolve_meaning L _ inst dd hres' data _ _).symm.trans
    (resolve_labels hres' L L' data (s.at oi) n (fun pc m => ret ⟨m, pc⟩))

end Doppio.Bytes
