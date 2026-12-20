module

public import Leap.Bytes.PlaceRun
public import Leap.Bytes.PlaceImage

/-!
# The placement of a checker: its code section and its table section

A checker in a binary is two sections: its code and its tables. `TwoParts` collects what is known of them: the
two sections hold the two parts of the text (`Holds`, the theorems of `Leap/Bytes/Theorems.lean`), the text is
closed (a part of what the theorems of `Challenge.lean` state), the code holds no data and the tables hold numbers
and no instruction, and the table section lies after the code section.

From that this file builds a placement of Kraken (`TwoParts.host`): the program is the code, then the bytes
between the two sections as one block of data, then the tables; an instruction has the size of its bytes. It
proves that this is a placement in which each directive sits at the address the binary has it at (`addr0`,
`addr1`), that its labels are the binary's symbols (`placed`), and so that a run of it is a run of the bytes
(`Placed`). Nothing here is trusted.
-/

public section

namespace Leap.Bytes

open Kraken (Labels label? label! Layout WellFormedLayout)
open ConLecheX86.Check
open Leap.Machine

/-- **What is known of the two sections of a checker.** -/
structure TwoParts (L : Labels) (tx rd : Section) (code ro : Program) : Prop where
  /-- The code section holds the code. -/
  text : Holds L tx 0 code tx.size
  /-- The table section holds the tables. -/
  tables : Holds L rd 0 ro rd.size
  /-- The text is closed. -/
  closed : ConLecheX86.Check.ClosedText code ro
  /-- The code holds instructions and labels only. -/
  codeDirs : ∀ d ∈ code, isCodeDir d = true
  /-- The tables hold labels and numbers only, none longer than a chunk. -/
  tableDirs : ∀ d ∈ ro, isTableDir d = true
  /-- The chunks of the table section are numbers of `chunkBytes` bytes. -/
  wf : rd.WF
  /-- The table section lies after the code section. -/
  order : tx.addr + tx.size ≤ rd.addr
  /-- The table section ends below `2 ^ 64`. -/
  fits : rd.addr + rd.size < 2 ^ 64

/-- The bytes between the two sections, as one block of data. -/
@[expose] def gapDir (n : Nat) : Directive := .byteArray ⟨Array.replicate n 0⟩

/-- **The program of the placement**: the code, the bytes between the two sections, the tables. -/
@[expose] def twoProg (tx rd : Section) (code ro : Program) : Program :=
  code ++ gapDir (rd.addr - (tx.addr + tx.size)) :: ro

/-- **The layout of the placement**: it starts at the address of the code section, and an instruction has the
size of its bytes. -/
@[expose, instance_reducible] def twoLayout (L : Labels) (tx rd : Section) (code ro : Program) :
    Layout (twoProg tx rd code ro) where
  start := Int64.ofNat tx.addr
  instrSize i := @instrSizeAt L tx 0 code i
  instrSize_pos i := @instrSizeAt_pos L tx 0 code i

theorem sizeBefore_zero (e : Executable) : e.sizeBefore 0 = 0 := by
  simp [Kraken.Executable.sizeBefore]

theorem size_eq_sizeBefore (p : Program) [l : Layout p] :
    Kraken.Program.size p = p.toExecutable.sizeBefore p.length := by
  rw [← Kraken.Program.map_size_toExecutable_eq, Kraken.Executable.sizeBefore, List.take_of_length_le]
  simp [Layout.apply]

namespace TwoParts

variable {L : Labels} {tx rd : Section} {code ro : Program} (T : TwoParts L tx rd code ro)
include T

/-- The code is a part of the program that the code section holds. -/
theorem segT : Seg L (twoProg tx rd code ro) (twoLayout L tx rd code ro) tx 0 0 code tx.size :=
  ⟨fun i hi => by rw [Nat.zero_add]; exact List.getElem?_append_left hi,
    fun i inst _ => by rw [Nat.zero_add]; rfl, T.text⟩

/-- The tables are a part of the program that the table section holds. -/
theorem segR :
    Seg L (twoProg tx rd code ro) (twoLayout L tx rd code ro) rd (code.length + 1) 0 ro rd.size :=
  ⟨fun i hi => (by
      rw [twoProg, List.getElem?_append_right (by omega),
        show code.length + 1 + i - code.length = i + 1 by omega, List.getElem?_cons_succ]),
    fun i inst hd => (nomatch T.tableDirs _ (List.mem_of_getElem? hd)), T.tables⟩

omit T in
theorem addr0 :
    letI := twoLayout L tx rd code ro
    (twoProg tx rd code ro).toExecutable.addrOf 0 = tx.at 0 := by
  rw [Kraken.Executable.addrOf_zero]
  rfl

theorem sizeCode :
    letI := twoLayout L tx rd code ro
    (twoProg tx rd code ro).toExecutable.sizeBefore code.length = tx.size := by
  have h := T.segT.total.2
  rw [Nat.zero_add, sizeBefore_zero, Nat.zero_add, Nat.sub_zero] at h
  exact h

omit T in
theorem gap_at : (twoProg tx rd code ro)[code.length]? = some (gapDir (rd.addr - (tx.addr + tx.size))) := by
  rw [twoProg, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

theorem sizeGap :
    letI := twoLayout L tx rd code ro
    (twoProg tx rd code ro).toExecutable.sizeBefore (code.length + 1) = rd.addr - tx.addr := by
  letI := twoLayout L tx rd code ro
  have hc : (twoProg tx rd code ro).toExecutable.program[code.length]? =
      some { directive := gapDir (rd.addr - (tx.addr + tx.size)),
             size := (twoLayout L tx rd code ro).size code.length } := by
    rw [Layout.apply_getElem?, gap_at]; rfl
  have hs : (twoLayout L tx rd code ro).size code.length = rd.addr - (tx.addr + tx.size) := by
    unfold Layout.size
    rw [gap_at]
    show (Array.replicate (rd.addr - (tx.addr + tx.size)) (0 : UInt8)).size = _
    exact Array.size_replicate
  have ho := T.order
  rw [Kraken.Executable.sizeBefore_succ _ hc, T.sizeCode]
  show tx.size + (twoLayout L tx rd code ro).size code.length = _
  rw [hs]
  omega

theorem addr1 :
    letI := twoLayout L tx rd code ro
    (twoProg tx rd code ro).toExecutable.addrOf (code.length + 1) = rd.at 0 := by
  letI := twoLayout L tx rd code ro
  have ho := T.order
  show Int64.ofNat tx.addr + Int64.ofNat ((twoProg tx rd code ro).toExecutable.sizeBefore (code.length + 1)) = _
  rw [T.sizeGap, ← Int64.ofNat_add, Section.at]
  congr 1
  omega

theorem sizeAll :
    letI := twoLayout L tx rd code ro
    (twoProg tx rd code ro).toExecutable.sizeBefore (code.length + 1 + ro.length) =
      rd.addr - tx.addr + rd.size := by
  have h := T.segR.total.2
  rw [T.sizeGap, Nat.sub_zero] at h
  exact h

theorem no_overflow :
    letI := twoLayout L tx rd code ro
    Kraken.Program.size (twoProg tx rd code ro) < 2 ^ 64 := by
  letI := twoLayout L tx rd code ro
  have hf := T.fits
  have hl : (twoProg tx rd code ro).length = code.length + 1 + ro.length := by
    simp [twoProg]; omega
  rw [size_eq_sizeBefore, hl, T.sizeAll]
  omega

omit T in
theorem labels_eq :
    Kraken.Program.labels (twoProg tx rd code ro) = Kraken.Program.labels (code ++ ro) := by
  simp [Kraken.Program.labels, twoProg, gapDir, List.filterMap_append]

theorem nodup : (Kraken.Program.labels (twoProg tx rd code ro)).Nodup := by
  rw [labels_eq]
  exact T.closed.labelsNodup

/-- **The placement.** -/
@[expose, instance_reducible] def wfl : WellFormedLayout (twoProg tx rd code ro) :=
  { twoLayout L tx rd code ro with no_overflow := T.no_overflow, unique_labels := T.nodup }

omit T in
/-- An index of the program is an index of the code, the index of the bytes between, or an index of the
tables. -/
theorem index_cases {k : Nat} {d : Directive} (hd : (twoProg tx rd code ro)[k]? = some d) :
    (k < code.length ∧ code[k]? = some d) ∨ (k = code.length ∧ d = gapDir (rd.addr - (tx.addr + tx.size))) ∨
      ∃ i, k = code.length + 1 + i ∧ ro[i]? = some d := by
  by_cases h1 : k < code.length
  · exact .inl ⟨h1, (List.getElem?_append_left h1).symm.trans hd⟩
  · by_cases h2 : k = code.length
    · subst h2
      rw [gap_at] at hd
      exact .inr (.inl ⟨rfl, (Option.some.inj hd).symm⟩)
    · refine .inr (.inr ⟨k - (code.length + 1), by omega, ?_⟩)
      rw [twoProg, List.getElem?_append_right (by omega)] at hd
      rw [show k - code.length = (k - (code.length + 1)) + 1 by omega, List.getElem?_cons_succ] at hd
      exact hd

/-- The labels of the placement are among the labels `L`: each is at the address `L` gives it. -/
theorem sub :
    letI := T.wfl
    (twoProg tx rd code ro).toExecutable.labels ⊆ L := by
  letI := T.wfl
  intro lbl a ha
  have hmem : lbl ∈ Kraken.Program.labels (twoProg tx rd code ro) := Kraken.label?_eq_some_mem ha
  have hex : ∃ x, x ∈ twoProg tx rd code ro ∧ x.isLabel lbl = true := by
    obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp hmem
    refine ⟨d, hd, ?_⟩
    cases d with
    | label l => simp only [Option.some.injEq] at hdl; simp [Kraken.Directive.isLabel, hdl]
    | instr _ => exact nomatch hdl
    | byteArray _ => exact nomatch hdl
    | word _ _ => exact nomatch hdl
  have hk := List.findIdx?_eq_some_of_exists hex
  rw [Kraken.label?_eq_some_addrOf hk] at ha
  obtain rfl := Option.some.inj ha
  obtain ⟨hklt, hkl, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  have hd : (twoProg tx rd code ro)[(twoProg tx rd code ro).findIdx (·.isLabel lbl)]? = some (.label lbl) := by
    rw [List.getElem?_eq_getElem hklt]
    exact congrArg some (Kraken.Directive.isLabel_iff.mp hkl)
  rcases index_cases hd with ⟨h1, hc⟩ | ⟨-, hg⟩ | ⟨i, hi, hr⟩
  · have := T.segT.label addr0 hc
    rw [Nat.zero_add] at this
    exact this
  · exact nomatch hg
  · have := T.segR.label T.addr1 hr
    rw [← hi] at this
    exact this

/-- **The placement is over the code section**: a run of it is a run of the bytes. -/
theorem placed :
    letI := T.wfl
    Placed L (twoProg tx rd code ro) [tx] := by
  letI := T.wfl
  refine ⟨T.sub, fun k inst hk => ?_⟩
  rcases index_cases hk with ⟨h1, hc⟩ | ⟨-, hg⟩ | ⟨i, -, hr⟩
  · refine ⟨fun lbl hl => ?_, tx, List.mem_singleton.mpr rfl, 0, 0, code, tx.size, T.segT, addr0,
      Nat.le_refl _, Nat.zero_le _, by omega⟩
    apply Kraken.label?_isSome_of_mem
    rw [labels_eq]
    apply T.closed.labelsClosed
    exact List.mem_flatMap.mpr ⟨.instr inst, List.mem_append_left _ (List.mem_of_getElem? hc), hl⟩
  · exact nomatch hg
  · exact nomatch T.tableDirs _ (List.mem_of_getElem? hr)

end TwoParts

end Leap.Bytes
