module

public import Doppio.Bytes.PlaceRun
public import Doppio.Bytes.PlaceImage

open Kraken.X64

/-!
# The placement of a binary of several parts

A binary has several parts: the start code and the routines of the system calls in `.text`, the tables of the start
code, the checker's code, the checker's tables. This file places any number of them.

* `Part`: the directives that a section holds between two offsets.
* `chainProg p0 ps`: the program of the placement: the directives of the first part, and for every further part
  the bytes between it and the part before as one block of data, then its directives. `chainLayout`: an
  instruction has the size of its bytes.
* `Chain`: what is known of the parts: each is what its section holds (`Holds`), they lie one after the other,
  no label is defined twice, the instructions name labels of the parts only, and a part with an instruction lies
  in a code section.
* `Chain.wfl`: the placement is one of Kraken's; `Chain.parts`: every part sits in it at the addresses the binary
  has it at (`PartAt`); `Chain.placed`: a run of it is a run of the bytes (`Placed`).

Nothing here is trusted.
-/

public section

namespace Doppio.Bytes

open Kraken (Labels label? label! Layout WellFormedLayout)
open ConLecheX86.Check
open Doppio.Machine

/-- The bytes between two parts, as one block of data. -/
@[expose] def gapDir (n : Nat) : Directive := .byteArray ⟨Array.replicate n 0⟩

theorem sizeBefore_zero (e : Executable) : e.sizeBefore 0 = 0 := by
  simp [Kraken.Executable.sizeBefore]

theorem size_eq_sizeBefore (p : Program) [l : Layout p] :
    Kraken.Program.size p = p.toExecutable.sizeBefore p.length := by
  rw [← Kraken.Program.map_size_toExecutable_eq, Kraken.Executable.sizeBefore, List.take_of_length_le]
  simp [Layout.apply]

/-- **A part of a binary**: the directives `ds`, which the section `s` holds from the offset `o` to the offset
`o'`. -/
structure Part where
  s : Section
  o : Nat
  ds : Program
  o' : Nat

/-- The address of the first byte of a part. -/
@[expose] def Part.lo (p : Part) : Nat := p.s.addr + p.o

/-- The address after the last byte of a part. -/
@[expose] def Part.hi (p : Part) : Nat := p.s.addr + p.o'

/-- **The program after a part that ends at the address `a`**: for every further part, the bytes between as one
block of data, then the part's directives. -/
@[expose] def chain (a : Nat) : List Part → Program
  | [] => []
  | p :: ps => gapDir (p.lo - a) :: (p.ds ++ chain p.hi ps)

/-- The size of an instruction at the index `i` of a chain: the size of its bytes in its part. -/
@[expose] def chainSize (L : Labels) : List Part → Nat → Nat
  | [], _ => 1
  | _ :: _, 0 => 1
  | p :: ps, i + 1 => if i < p.ds.length then @instrSizeAt L p.s p.o p.ds i else chainSize L ps (i - p.ds.length)

theorem chainSize_pos (L : Labels) : ∀ (ps : List Part) (i : Nat), 0 < chainSize L ps i
  | [], _ => Nat.one_pos
  | _ :: _, 0 => Nat.one_pos
  | p :: ps, i + 1 => by
    rw [chainSize]
    split
    · exact @instrSizeAt_pos L p.s p.o p.ds i
    · exact chainSize_pos L ps _

/-- The address at which a chain of parts ends. -/
@[expose] def chainEnd (a : Nat) : List Part → Nat
  | [] => a
  | p :: ps => chainEnd p.hi ps

/-- **The parts lie one after the other**: each begins at or after the end of the one before. -/
@[expose] def Ordered (a : Nat) : List Part → Prop
  | [] => True
  | p :: ps => a ≤ p.lo ∧ Ordered p.hi ps

/-- **The part `p` is placed in the program at the index `K`**: its directives sit there with the sizes of their
bytes, and the layout puts the first at the address the binary has it at. -/
structure PartAt (L : Labels) (prog : Program) (l : Layout prog) (p : Part) (K : Nat) : Prop where
  seg : Seg L prog l p.s K p.o p.ds p.o'
  addr : prog.toExecutable.addrOf K = p.s.at p.o

/-- **A chain of parts in a program**: when the chain sits in the program from the index `K`, where the layout
has passed the bytes up to the address `a`, every part of the chain is placed, every directive from `K` on is a
block between two parts or a directive of a part, and the chain ends at the address `chainEnd a ps`. -/
theorem chain_parts {L : Labels} {prog : Program} (l : Layout prog) {base : Nat}
    (hstart : l.start = Int64.ofNat base) :
    ∀ (ps : List Part) (K a : Nat),
      (∀ i, prog[K + i]? = (chain a ps)[i]?) →
      (∀ i, l.instrSize (K + i) = chainSize L ps i) →
      prog.toExecutable.sizeBefore K = a - base → base ≤ a →
      Ordered a ps → (∀ p ∈ ps, Holds L p.s p.o p.ds p.o') →
      (∀ p ∈ ps, ∃ Kp, PartAt L prog l p Kp) ∧
      (∀ k d, prog[k]? = some d → K ≤ k →
        (∃ n, d = gapDir n) ∨ ∃ p ∈ ps, ∃ Kp, PartAt L prog l p Kp ∧ Kp ≤ k ∧ k < Kp + p.ds.length) ∧
      prog.toExecutable.sizeBefore (K + (chain a ps).length) = chainEnd a ps - base ∧ a ≤ chainEnd a ps := by
  intro ps
  induction ps with
  | nil =>
    intro K a hprog _ hK _ _ _
    refine ⟨fun p hp => (nomatch hp), fun k d hd hk => ?_, by simpa [chain, chainEnd] using hK, Nat.le_refl _⟩
    have h := hprog (k - K)
    rw [show K + (k - K) = k by omega, hd] at h
    simp [chain] at h
  | cons p ps ih =>
    intro K a hprog hsize hK hbase hord hholds
    obtain ⟨hap, hord'⟩ := hord
    have hH : Holds L p.s p.o p.ds p.o' := hholds p List.mem_cons_self
    have hgap : prog[K]? = some (gapDir (p.lo - a)) := by
      have h := hprog 0
      rw [Nat.add_zero] at h
      rw [h, chain, List.getElem?_cons_zero]
    have hsz1 : prog.toExecutable.sizeBefore (K + 1) = p.lo - base := by
      have hc : prog.toExecutable.program[K]? = some { directive := gapDir (p.lo - a), size := l.size K } := by
        rw [Layout.apply_getElem?, hgap]; rfl
      have hs : l.size K = p.lo - a := by
        unfold Layout.size
        rw [hgap]
        show (Array.replicate (p.lo - a) (0 : UInt8)).size = _
        exact Array.size_replicate
      rw [Kraken.Executable.sizeBefore_succ _ hc, hK]
      show a - base + l.size K = _
      rw [hs]
      omega
    have hseg : Seg L prog l p.s (K + 1) p.o p.ds p.o' :=
      ⟨fun i hi => by
          have h := hprog (i + 1)
          rw [show K + (i + 1) = K + 1 + i by omega] at h
          rw [h, chain, List.getElem?_cons_succ, List.getElem?_append_left hi],
        fun i inst hd => by
          have hi : i < p.ds.length := (List.getElem?_eq_some_iff.mp hd).1
          have h := hsize (i + 1)
          rw [show K + (i + 1) = K + 1 + i by omega] at h
          rw [h, chainSize, ite_eq_left hi],
        hH⟩
    have haddr : prog.toExecutable.addrOf (K + 1) = p.s.at p.o := by
      show l.start + Int64.ofNat (prog.toExecutable.sizeBefore (K + 1)) = _
      rw [hstart, hsz1, ← Int64.ofNat_add, Section.at]
      congr 1
      unfold Part.lo at *
      omega
    have htot := hseg.total
    have hsz2 : prog.toExecutable.sizeBefore (K + 1 + p.ds.length) = p.hi - base := by
      rw [htot.2, hsz1]
      unfold Part.lo Part.hi at *
      omega
    have hlohi : p.lo ≤ p.hi := by
      unfold Part.lo Part.hi
      omega
    obtain ⟨hparts, hcases, hend, hle⟩ := ih (K + 1 + p.ds.length) p.hi
      (fun i => by
        have h := hprog (p.ds.length + i + 1)
        rw [show K + (p.ds.length + i + 1) = K + 1 + p.ds.length + i by omega] at h
        rw [h, chain, List.getElem?_cons_succ, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left])
      (fun i => by
        have h := hsize (p.ds.length + i + 1)
        rw [show K + (p.ds.length + i + 1) = K + 1 + p.ds.length + i by omega] at h
        rw [h, chainSize, ite_eq_right (by omega), Nat.add_sub_cancel_left])
      hsz2 (by omega) hord' (fun q hq => hholds q (List.mem_cons_of_mem _ hq))
    refine ⟨fun q hq => ?_, fun k d hd hk => ?_, ?_, by show a ≤ chainEnd p.hi ps; omega⟩
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨K + 1, hseg, haddr⟩
      · exact hparts q hq'
    · by_cases h0 : k = K
      · subst h0
        rw [hgap] at hd
        exact .inl ⟨_, (Option.some.inj hd).symm⟩
      · by_cases h1 : k < K + 1 + p.ds.length
        · exact .inr ⟨p, List.mem_cons_self, K + 1, ⟨hseg, haddr⟩, by omega, h1⟩
        · rcases hcases k d hd (by omega) with hg | ⟨q, hq, Kq, hqa, h2, h3⟩
          · exact .inl hg
          · exact .inr ⟨q, List.mem_cons_of_mem _ hq, Kq, hqa, h2, h3⟩
    · have hl : (chain a (p :: ps)).length = 1 + p.ds.length + (chain p.hi ps).length := by
        rw [chain, List.length_cons, List.length_append]
        omega
      rw [hl, show K + (1 + p.ds.length + (chain p.hi ps).length) =
        K + 1 + p.ds.length + (chain p.hi ps).length by omega]
      exact hend

/-- The labels of a chain are the labels of its parts. -/
theorem chain_labels (a : Nat) (ps : List Part) :
    Kraken.Program.labels (chain a ps) = ps.flatMap fun p => Kraken.Program.labels p.ds := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    have h := ih p.hi
    simp only [Kraken.Program.labels] at h ⊢
    simp [chain, gapDir, List.filterMap_append, h]

/-! ## The whole program -/

/-- **The program of a binary**: the first part, then the chain of the further parts. -/
@[expose] def chainProg (p0 : Part) (ps : List Part) : Program := p0.ds ++ chain p0.hi ps

/-- **Its layout**: it starts at the address of the first part, and an instruction has the size of its bytes. -/
@[expose, instance_reducible] def chainLayout (L : Labels) (p0 : Part) (ps : List Part) :
    Layout (chainProg p0 ps) where
  start := Int64.ofNat p0.lo
  instrSize i := chainSize L (p0 :: ps) (i + 1)
  instrSize_pos _ := chainSize_pos L _ _
  alignSize _ := 0

/-- The labels of the parts. -/
@[expose] def partLabels (ps : List Part) : List Kraken.Label := ps.flatMap fun p => Kraken.Program.labels p.ds

/-- **What is known of the parts of a binary.** -/
structure Chain (L : Labels) (secs : List Section) (p0 : Part) (ps : List Part) : Prop where
  /-- Every part is what its section holds. -/
  holds : ∀ p ∈ p0 :: ps, Holds L p.s p.o p.ds p.o'
  /-- The parts lie one after the other. -/
  order : Ordered p0.hi ps
  /-- The last part ends below `2 ^ 64`. -/
  fits : chainEnd p0.hi ps < 2 ^ 64
  /-- No label is defined twice. -/
  nodup : (partLabels (p0 :: ps)).Nodup
  /-- Every label an instruction names is a label of a part. -/
  closed : ∀ p ∈ p0 :: ps, ∀ inst : Instr, (.instr inst : Directive) ∈ p.ds → ∀ l ∈ inst.usedLabels,
    l ∈ partLabels (p0 :: ps)
  /-- A part holds no instruction, or it lies in a code section of `secs`. -/
  code : ∀ p ∈ p0 :: ps, (∀ d ∈ p.ds, isInstrDir d = false) ∨ (p.s ∈ secs ∧ p.o' ≤ p.s.size)

namespace Chain

variable {L : Labels} {secs : List Section} {p0 : Part} {ps : List Part} (C : Chain L secs p0 ps)
include C

/-- The first part is a part of the program that its section holds. -/
theorem seg0 : Seg L (chainProg p0 ps) (chainLayout L p0 ps) p0.s 0 p0.o p0.ds p0.o' :=
  ⟨fun i hi => by rw [Nat.zero_add]; exact List.getElem?_append_left hi,
    fun i inst hd => by
      have hi : i < p0.ds.length := (List.getElem?_eq_some_iff.mp hd).1
      rw [Nat.zero_add]
      show chainSize L (p0 :: ps) (i + 1) = _
      rw [chainSize, ite_eq_left hi],
    C.holds p0 List.mem_cons_self⟩

omit C in
theorem addr0 :
    letI := chainLayout L p0 ps
    (chainProg p0 ps).toExecutable.addrOf 0 = p0.s.at p0.o := by
  rw [Kraken.Executable.addrOf_zero]
  rfl

/-- The first part is placed at the index 0. -/
theorem part0 : PartAt L (chainProg p0 ps) (chainLayout L p0 ps) p0 0 := ⟨C.seg0, addr0⟩

theorem lohi0 : p0.lo ≤ p0.hi := by
  have h := C.seg0.total.1
  unfold Part.lo Part.hi
  omega

theorem size0 :
    letI := chainLayout L p0 ps
    (chainProg p0 ps).toExecutable.sizeBefore p0.ds.length = p0.hi - p0.lo := by
  have h := C.seg0.total
  rw [Nat.zero_add, sizeBefore_zero, Nat.zero_add] at h
  unfold Part.lo Part.hi
  omega

/-- What `chain_parts` gives of the parts after the first. -/
theorem rest :
    (∀ p ∈ ps, ∃ Kp, PartAt L (chainProg p0 ps) (chainLayout L p0 ps) p Kp) ∧
    (∀ k d, (chainProg p0 ps)[k]? = some d → p0.ds.length ≤ k →
      (∃ n, d = gapDir n) ∨
        ∃ p ∈ ps, ∃ Kp, PartAt L (chainProg p0 ps) (chainLayout L p0 ps) p Kp ∧ Kp ≤ k ∧ k < Kp + p.ds.length) ∧
    (letI := chainLayout L p0 ps
     (chainProg p0 ps).toExecutable.sizeBefore (p0.ds.length + (chain p0.hi ps).length)) =
      chainEnd p0.hi ps - p0.lo ∧ p0.hi ≤ chainEnd p0.hi ps :=
  chain_parts (chainLayout L p0 ps) (base := p0.lo) rfl ps p0.ds.length p0.hi
    (fun i => by rw [chainProg, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left])
    (fun i => by
      show chainSize L (p0 :: ps) (p0.ds.length + i + 1) = _
      rw [chainSize, ite_eq_right (by omega), Nat.add_sub_cancel_left])
    C.size0 C.lohi0 C.order (fun p hp => C.holds p (List.mem_cons_of_mem _ hp))

/-- **Every part is placed in the program.** -/
theorem parts {p : Part} (hp : p ∈ p0 :: ps) :
    ∃ Kp, PartAt L (chainProg p0 ps) (chainLayout L p0 ps) p Kp := by
  rcases List.mem_cons.mp hp with rfl | hp'
  · exact ⟨0, C.part0⟩
  · exact C.rest.1 p hp'

/-- **A directive of the program is a block between two parts or a directive of a part.** -/
theorem index_cases {k : Nat} {d : Directive} (hd : (chainProg p0 ps)[k]? = some d) :
    (∃ n, d = gapDir n) ∨
      ∃ p ∈ p0 :: ps, ∃ Kp, PartAt L (chainProg p0 ps) (chainLayout L p0 ps) p Kp ∧ Kp ≤ k ∧
        k < Kp + p.ds.length := by
  by_cases h : k < p0.ds.length
  · exact .inr ⟨p0, List.mem_cons_self, 0, C.part0, Nat.zero_le _, by omega⟩
  · rcases C.rest.2.1 k d hd (by omega) with hg | ⟨q, hq, Kq, hqa, h2, h3⟩
    · exact .inl hg
    · exact .inr ⟨q, List.mem_cons_of_mem _ hq, Kq, hqa, h2, h3⟩

theorem no_overflow :
    letI := chainLayout L p0 ps
    Kraken.Program.size (chainProg p0 ps) < 2 ^ 64 := by
  letI := chainLayout L p0 ps
  have hf := C.fits
  have hl : (chainProg p0 ps).length = p0.ds.length + (chain p0.hi ps).length := by
    rw [chainProg, List.length_append]
  rw [size_eq_sizeBefore, hl, C.rest.2.2.1]
  omega

omit C in
theorem labels_eq : Kraken.Program.labels (chainProg p0 ps) = partLabels (p0 :: ps) := by
  have h := chain_labels p0.hi ps
  simp only [Kraken.Program.labels] at h ⊢
  simp [chainProg, partLabels, Kraken.Program.labels, List.filterMap_append, h]

theorem nodup' : (Kraken.Program.labels (chainProg p0 ps)).Nodup := by
  rw [labels_eq]
  exact C.nodup

/-- **The placement.** -/
@[expose, instance_reducible] def wfl : WellFormedLayout (chainProg p0 ps) :=
  { chainLayout L p0 ps with no_overflow := C.no_overflow, unique_labels := C.nodup' }

/-- The labels of the placement are among the labels `L`: each is at the address `L` gives it. -/
theorem sub :
    letI := C.wfl
    (chainProg p0 ps).toExecutable.labels ⊆ L := by
  letI := C.wfl
  intro lbl a ha
  have hmem : lbl ∈ Kraken.Program.labels (chainProg p0 ps) := Kraken.label?_eq_some_mem ha
  have hex : ∃ x, x ∈ chainProg p0 ps ∧ x.isLabel lbl = true := by
    obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp hmem
    refine ⟨d, hd, ?_⟩
    cases d with
    | label l => simp only [Option.some.injEq] at hdl; simp [Kraken.Directive.isLabel, hdl]
    | instr _ => exact nomatch hdl
    | byteArray _ => exact nomatch hdl
    | word _ _ => exact nomatch hdl
    | align _ _ => exact nomatch hdl
    | nop _ => exact nomatch hdl
    | nops _ => exact nomatch hdl
  have hk := List.findIdx?_eq_some_of_exists hex
  rw [Kraken.label?_eq_some_addrOf hk] at ha
  obtain rfl := Option.some.inj ha
  obtain ⟨hklt, hkl, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  have hd : (chainProg p0 ps)[(chainProg p0 ps).findIdx (·.isLabel lbl)]? = some (.label lbl) := by
    rw [List.getElem?_eq_getElem hklt]
    exact congrArg some (Kraken.Directive.isLabel_iff.mp hkl)
  rcases C.index_cases hd with ⟨n, hg⟩ | ⟨p, -, Kp, hpa, h1, h2⟩
  · exact nomatch hg
  · obtain ⟨i, hi⟩ : ∃ i, (chainProg p0 ps).findIdx (·.isLabel lbl) = Kp + i := ⟨_, (Nat.add_sub_cancel' h1).symm⟩
    rw [hi] at hd ⊢
    have hlt : i < p.ds.length := by omega
    exact hpa.seg.label hpa.addr ((hpa.seg.sits i hlt).symm.trans hd)

/-- **The placement is over the code sections `secs`**: a run of it is a run of the bytes. -/
theorem placed :
    letI := C.wfl
    Placed L (chainProg p0 ps) secs := by
  letI := C.wfl
  refine ⟨C.sub, fun k d hk => ?_, fun k inst hk => ?_⟩
  · rcases C.index_cases hk with ⟨n, rfl⟩ | ⟨p, -, Kp, hpa, h1, h2⟩
    · rfl
    · obtain ⟨i, rfl⟩ : ∃ i, k = Kp + i := ⟨_, (Nat.add_sub_cancel' h1).symm⟩
      have hlt : i < p.ds.length := by omega
      obtain ⟨_, _, -, h, -⟩ := @walk_at L p.s _ _ _ hpa.seg.holds _ _ ((hpa.seg.sits i hlt).symm.trans hk)
      exact @step_isFill L _ _ _ _ h
  rcases C.index_cases hk with ⟨n, hg⟩ | ⟨p, hp, Kp, hpa, h1, h2⟩
  · exact nomatch hg
  · obtain ⟨i, rfl⟩ : ∃ i, k = Kp + i := ⟨_, (Nat.add_sub_cancel' h1).symm⟩
    have hlt : i < p.ds.length := by omega
    have hd : p.ds[i]? = some (.instr inst) := (hpa.seg.sits i hlt).symm.trans hk
    have hmem : (.instr inst : Directive) ∈ p.ds := List.mem_of_getElem? hd
    refine ⟨fun lbl hl => ?_, ?_⟩
    · apply Kraken.label?_isSome_of_mem
      rw [labels_eq]
      exact C.closed p hp inst hmem lbl hl
    · rcases C.code p hp with hno | ⟨hs, hle⟩
      · exact nomatch hno _ hmem
      · exact ⟨p.s, hs, Kp, p.o, p.ds, p.o', hpa.seg, hpa.addr, hle, h1, h2⟩

end Chain

/-! ## A part in a placement -/

namespace PartAt

variable {L : Labels} {prog : Program} {l : Layout prog} {p : Part} {K : Nat}

/-- The directives of a placed part sit in the program at its index. -/
theorem isInfix (h : PartAt L prog l p K) : p.ds.IsInfixAt prog K :=
  List.isInfixAt_iff_getElem?.mpr fun i hi => (h.seg.sits i hi).trans (List.getElem?_eq_getElem hi)

/-- The bytes of a placed part. -/
theorem size (h : PartAt L prog l p K) :
    prog.toExecutable.sizeBefore (K + p.ds.length) - prog.toExecutable.sizeBefore K = p.o' - p.o := by
  rw [h.seg.total.2]
  omega

end PartAt

end Doppio.Bytes
