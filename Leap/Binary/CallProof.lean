module

public import Leap.Binary.Call
public import Leap.Bytes.PlaceTwo

/-!
# From the statements of a program to the statements of the bytes

`Leap/Statement/Strong.lean` states a call of a Kraken program at every placement. `Leap/Binary/Call.lean`
states a call of the bytes of a binary. This file proves the second from the first, for a checker whose two
sections hold its two parts (`TwoParts`): the placement that `Leap/Bytes/PlaceTwo.lean` builds from the bytes is
one of the placements of the first statement, its memory, its addresses and its entries are the binary's, and a
run of it is a run of the bytes.

* `TwoParts.accept`: `Strong.AcceptStatementWith Claim code ro` gives `Image.AcceptStatement Claim entry`.
* `TwoParts.twoStep`: `Strong.TwoStepStatementWith Claim code ro` gives `Image.TwoStepStatement Claim parse fold`.

Nothing here is trusted.
-/

public section

namespace Leap.Bytes.TwoParts

open Kraken (Labels label? label! Layout WellFormedLayout)
open ConLecheX86.Check
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap
open Leap.Machine

variable {L : Labels} {tx rd : Section} {code ro : Program} (T : TwoParts L tx rd code ro)
include T

/-- **The placement as a host of Kraken.** -/
@[expose, instance_reducible] def host : Host := ⟨twoProg tx rd code ro, T.wfl⟩

omit T in
theorem emp_sepConj (P : SepProp) : (emp ∗ P : SepProp) = P := by
  apply SepProp.ext
  funext h
  apply propext
  constructor
  · rintro ⟨h₁, h₂, -, rfl, e1, e2⟩
    have e1' : h₁ = Heap.empty := e1
    subst e1'
    exact e2
  · intro e
    exact ⟨Heap.empty, h, ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩, rfl, rfl, e⟩

/-- The code sits at the index 0 of the placement. -/
theorem code_at : @Code T.host code 0 :=
  List.isInfixAt_iff_getElem?.mpr fun i hi => by
    rw [Nat.zero_add]
    exact (List.getElem?_append_left hi).trans (List.getElem?_eq_getElem hi)

/-- The tables sit after the code and the bytes between. -/
theorem ro_at : @Code T.host ro (code.length + 1) :=
  List.isInfixAt_iff_getElem?.mpr fun i hi => (T.segR.sits i hi).trans (List.getElem?_eq_getElem hi)

/-- **The image of the text in the placement is the table section in memory.** -/
theorem image_eq : @textImage T.host code ro 0 (code.length + 1) = Loaded rd := by
  letI := T.host
  unfold textImage
  rw [@image_none (@instLabelsOfHost T.host) _ code 0 T.codeDirs]
  have h := T.segR.image T.addr1 T.wf T.fits T.tableDirs (@instLabelsOfHost T.host)
  rw [emp_sepConj]
  exact h

/-- The addresses of the text's image are addresses of the table section. -/
theorem imageSet_sub {x : Nat} (h : @V2.ImageSet T.host code ro 0 (code.length + 1) x) :
    V2.InBlock (BitVec.ofNat 64 rd.addr) rd.size x := by
  letI := T.host
  rcases h with ⟨i, d, hd, hb⟩ | ⟨i, d, hd, hb⟩
  · dsimp only at hb
    have hc := T.codeDirs d (List.mem_of_getElem? hd)
    have hl : (@dirImage (@instLabelsOfHost T.host) d (Host.addrOf (0 + i))).length = 0 := by
      cases d with
      | instr _ => rfl
      | label _ => rfl
      | byteArray _ => exact nomatch hc
      | word _ _ => exact nomatch hc
    rw [hl] at hb
    obtain ⟨j, hj, -⟩ := hb
    exact absurd hj (Nat.not_lt_zero _)
  · dsimp only at hb
    have hlt : i < ro.length := (List.getElem?_eq_some_iff.mp hd).1
    obtain ⟨oi, oi', h1, h2, h3⟩ := @walk_at L rd _ _ _ T.tables _ _ hd
    have haddr : Host.addrOf (code.length + 1 + i) = rd.at oi := T.segR.addr T.addr1 (Nat.le_of_lt hlt) h1
    have himg := step_image (@instLabelsOfHost T.host) rd T.wf (T.tableDirs d (List.mem_of_getElem? hd)) h2
    have hle : oi ≤ oi' := @step_le L rd _ _ _ h2
    have hle' : oi' ≤ rd.size := by
      obtain ⟨o₂, h4, h5⟩ := @walk_take L rd _ _ _ T.tables (i + 1)
      obtain rfl : o₂ = oi' := Option.some.inj (h4.symm.trans h3)
      exact @walk_le L rd _ _ _ h5
    have hf := T.fits
    rw [haddr, himg, range_length, at_toBitVec] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    refine ⟨oi + j, by omega, ?_⟩
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : rd.addr + oi < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rd.addr < 2 ^ 64)]
    congr 1
    omega

/-- The bytes of the code in the placement are the bytes of the code section. -/
theorem code_size :
    (@Host.exe T.host).sizeBefore (0 + code.length) - (@Host.exe T.host).sizeBefore 0 = tx.size := by
  have h := T.sizeCode
  rw [Nat.zero_add, show (@Host.exe T.host).sizeBefore 0 = 0 from sizeBefore_zero _, Nat.sub_zero]
  exact h

omit T in
theorem addrOf_zero (T : TwoParts L tx rd code ro) : @Host.addrOf T.host 0 = tx.at 0 := addr0

/-- An instruction's span inside the code of the placement is a span of the code section. -/
theorem execIn_sub {p : Std.Rco Int64} (h : @V2.ExecIn T.host code 0 p) : InCode [tx] p := by
  obtain ⟨off, len, hle, hpos, hlo, hup⟩ := h
  rw [T.code_size] at hle
  rw [T.addrOf_zero] at hlo
  refine ⟨tx, List.mem_singleton.mpr rfl, off, len, hle, by omega, ?_, ?_⟩
  · rw [hlo, ← Section.at_add, Nat.zero_add]
  · rw [hup, hlo, ← Section.at_add, ← Section.at_add, Nat.zero_add]

/-- The code section's addresses, as the statement of the program names them. -/
theorem codeSet_iff (x : Nat) : @V2.CodeSet T.host code 0 x ↔ V2.InBlock (BitVec.ofNat 64 tx.addr) tx.size x := by
  unfold V2.CodeSet
  rw [T.code_size, T.addrOf_zero, at_toBitVec, Nat.add_zero]

/-- A return address outside the code section is outside the text of the placement. -/
theorem outside {ra : Int64} (h : ¬ ∃ off, off < tx.size ∧ ra = tx.at off) : @ReturnOutside T.host code 0 ra := by
  rintro ⟨off, hlt, rfl⟩
  rw [T.code_size] at hlt
  refine h ⟨off, hlt, ?_⟩
  rw [T.addrOf_zero, ← Section.at_add, Nat.zero_add]

/-- A label of the text is, in the placement, at the address `L` gives it. -/
theorem label_eq {lbl : Kraken.Label} {v : Int64} (hmem : lbl ∈ Kraken.Program.labels code)
    (hL : L.label? lbl = some v) : @Kraken.Labels.label! (@instLabelsOfHost T.host) lbl = v := by
  letI := T.wfl
  have hm : lbl ∈ Kraken.Program.labels (twoProg tx rd code ro) := by
    rw [labels_eq]
    simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append]
    exact .inl hmem
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Kraken.label?_isSome_of_mem (p := twoProg tx rd code ro) hm)
  have := T.sub lbl a ha
  rw [hL] at this
  obtain rfl := Option.some.inj this
  exact Kraken.Labels.label!_of_label? ha

/-! ## The memory of a call -/

theorem pre_eq (a : Strong.CallArgs) :
    @Strong.callPre T.host code ro 0 (code.length + 1) a = (⟨tx, rd⟩ : Image).pre a := by
  unfold Strong.callPre Image.pre
  rw [T.image_eq]

theorem post_eq (a : Strong.CallArgs) :
    @Strong.callPost T.host code ro 0 (code.length + 1) a = (⟨tx, rd⟩ : Image).post a := by
  unfold Strong.callPost Image.post
  rw [T.image_eq]

theorem postParse_eq (a : Strong.CallArgs) (w : List (BitVec 8)) :
    @Strong.callPostParse T.host code ro 0 (code.length + 1) a w = (⟨tx, rd⟩ : Image).postParse a w := by
  unfold Strong.callPostParse Image.postParse
  rw [T.image_eq]

theorem preFold_eq (a : Strong.CallArgs) (w : List (BitVec 8)) :
    @Strong.callPreFold T.host code ro 0 (code.length + 1) a w = (⟨tx, rd⟩ : Image).preFold a w := by
  unfold Strong.callPreFold Image.preFold
  rw [T.image_eq]

theorem postFold_eq (a : Strong.CallArgs) :
    @Strong.callPostFold T.host code ro 0 (code.length + 1) a = (⟨tx, rd⟩ : Image).postFold a := by
  unfold Strong.callPostFold Image.postFold
  rw [T.image_eq]

theorem apart {a : Strong.CallArgs} {t : MachineData} (h : (⟨tx, rd⟩ : Image).Apart a t) :
    @Strong.CodeApart T.host code 0 a t :=
  fun x hw hc => h x hw ((T.codeSet_iff x).mp hc)

theorem read_sub {a : Strong.CallArgs} {t : MachineData} (x : Nat)
    (h : @Strong.ReadSet T.host code ro 0 (code.length + 1) a t x) : (⟨tx, rd⟩ : Image).readSet a t x := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (T.imageSet_sub h))

theorem readFold_sub {a : Strong.CallArgs} {t : MachineData} (x : Nat)
    (h : @Strong.ReadSetFold T.host code ro 0 (code.length + 1) a t x) : (⟨tx, rd⟩ : Image).readSetFold a t x := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (T.imageSet_sub h)

theorem returned_eq (Claim : Strong.CallArgs → BitVec 64 → Prop) (a : Strong.CallArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    @Strong.ReturnedWith T.host Claim code ro 0 (code.length + 1) a R ra t =
      (⟨tx, rd⟩ : Image).Returned Claim a R ra t := by
  funext st
  unfold Strong.ReturnedWith Image.Returned
  rw [T.post_eq]

theorem returnedParse_eq (P : Strong.CallArgs → List (BitVec 8) → Prop) (a : Strong.CallArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    @Strong.ReturnedParse T.host P code ro 0 (code.length + 1) a R ra t =
      (⟨tx, rd⟩ : Image).ReturnedParse P a R ra t := by
  funext st
  unfold Strong.ReturnedParse Image.ReturnedParse
  simp only [T.postParse_eq]

theorem returnedFold_eq (Claim : Strong.CallArgs → BitVec 64 → Prop) (a : Strong.CallArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    @Strong.ReturnedFold T.host Claim code ro 0 (code.length + 1) a R ra t =
      (⟨tx, rd⟩ : Image).ReturnedFold Claim a R ra t := by
  funext st
  unfold Strong.ReturnedFold Image.ReturnedFold
  rw [T.postFold_eq]

/-! ## The statements -/

/-- **One call: the statement of the program gives the statement of the bytes.** `entry` is the offset of the
entry `cl_check` in the code section, by the labels `L`. -/
theorem accept {Claim : Strong.CallArgs → BitVec 64 → Prop} {entry : Nat}
    (hentry : L.label? ENTRY = some (tx.at entry)) (h : Strong.AcceptStatementWith Claim code ro) :
    (⟨tx, rd⟩ : Image).AcceptStatement Claim entry := by
  letI := T.wfl
  obtain ⟨-, hG, hF⟩ := h
  intro h64 a R ra t hcall hin hapart
  have hcall' : Call STACK_ROOM (Satisfies (@Strong.callPre T.host code ro 0 (code.length + 1) a ∗ R)) ra t := by
    rw [T.pre_eq]; exact hcall
  have hlab := T.label_eq T.closed.entryLabel hentry
  refine ⟨?_, fun hout => ?_⟩
  · have h1 := @hG h64 T.host 0 (code.length + 1) T.code_at T.ro_at a R ra t hcall' hin (T.apart hapart)
    dsimp only [Strong.CheckConcl] at h1
    rw [hlab, T.returned_eq] at h1
    exact T.placed.eventually T.read_sub (fun _ hw => hw) (fun _ => T.execIn_sub) h1
  · have h1 := @hF h64 T.host 0 (code.length + 1) T.code_at T.ro_at a R ra t hcall' hin (T.apart hapart)
      (T.outside hout)
    rw [hlab, T.returned_eq] at h1
    exact T.placed.firstReach T.read_sub (fun _ hw => hw) (fun _ => T.execIn_sub) h1

/-- **Two calls: the statement of the program gives the statement of the bytes.** -/
theorem twoStep {Claim : Strong.CallArgs → BitVec 64 → Prop} {parse fold : Nat}
    (hparse : L.label? V2.PARSE_ENTRY = some (tx.at parse)) (hfold : L.label? V2.FOLD_ENTRY = some (tx.at fold))
    (h : Strong.TwoStepStatementWith Claim code ro) : (⟨tx, rd⟩ : Image).TwoStepStatement Claim parse fold := by
  letI := T.wfl
  obtain ⟨-, hp, hf, hG, hF⟩ := h
  intro h64
  have hlp := T.label_eq hp hparse
  have hlf := T.label_eq hf hfold
  constructor
  · obtain ⟨P, h1, h2⟩ := @hG h64 T.host 0 (code.length + 1) T.code_at T.ro_at
    refine ⟨P, fun a R ra t hc => ?_, fun a w R ra t hP hc => ?_⟩
    · obtain ⟨hcall, hin, hapart⟩ := hc
      have h3 := h1 a R ra t (by rw [T.pre_eq]; exact hcall) hin (T.apart hapart)
      dsimp only [Strong.ParseConcl] at h3
      rw [hlp, T.returnedParse_eq] at h3
      exact T.placed.eventually T.read_sub (fun _ hw => hw) (fun _ => T.execIn_sub) h3
    · obtain ⟨hlen, hcall, hin, hapart⟩ := hc
      have h3 := h2 a w R ra t hP hlen (by rw [T.preFold_eq]; exact hcall) hin (T.apart hapart)
      dsimp only [Strong.FoldConcl] at h3
      rw [hlf, T.returnedFold_eq] at h3
      exact T.placed.eventually T.readFold_sub (fun _ hw => hw) (fun _ => T.execIn_sub) h3
  · obtain ⟨P, h1, h2⟩ := @hF h64 T.host 0 (code.length + 1) T.code_at T.ro_at
    refine ⟨P, fun a R ra t hc hout => ?_, fun a w R ra t hP hc hout => ?_⟩
    · obtain ⟨hcall, hin, hapart⟩ := hc
      have h3 := h1 a R ra t (by rw [T.pre_eq]; exact hcall) hin (T.apart hapart) (T.outside hout)
      rw [hlp, T.returnedParse_eq] at h3
      exact T.placed.firstReach T.read_sub (fun _ hw => hw) (fun _ => T.execIn_sub) h3
    · obtain ⟨hlen, hcall, hin, hapart⟩ := hc
      have h3 := h2 a w R ra t hP hlen (by rw [T.preFold_eq]; exact hcall) hin (T.apart hapart) (T.outside hout)
      rw [hlf, T.returnedFold_eq] at h3
      exact T.placed.firstReach T.readFold_sub (fun _ hw => hw) (fun _ => T.execIn_sub) h3

end Leap.Bytes.TwoParts
