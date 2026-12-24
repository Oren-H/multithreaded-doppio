module

public import Doppio.Start.Mem
public import Doppio.Statement.TwoCalls
public import Kraken.X64.SysV
import all Kraken.Separation

open Kraken.X64

/-!
# The memory a call of the checker is handed

The statements of the checker say what memory a call is handed with the heap predicates of
`ConLecheStatement/TwoCalls.lean` (`callPre`, `callPreFold`). This module builds those predicates from byte facts about
Kraken's memory:

* `roBlock`, `rwBlock`: the heap of a block of read-only (owned) cells, in closed form; `holds_roBlock`,
  `holds_rwBlock`: it is the heap of `pointsToBytesRO` (`pointsToBytes`); `holds_ro_unique`, `holds_rw_unique`,
  `textImage_unique`: these predicates hold of one heap only.
* `satisfies_callPre`, `satisfies_callPreFold`: a memory that has the input's bytes, the work region's bytes and the
  text's image, each apart from the others, satisfies the memory of a call.
* `call_mem`: after the call instruction has pushed the return address, the memory is the return cell and a rest
  that satisfies what the rest satisfied before, as Kraken's `Call` wants it.
-/

@[expose] public section

namespace ConLecheX86.Start

open X86WP.Heap ConLecheX86.Check
open Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap

/-- The heap of read-only cells with the bytes `bs` at `a`. -/
def roBlock (a : BitVec 64) (bs : List (BitVec 8)) : Heap :=
  { phys := fun x => (bs[(x - a).toNat]?).map HeapCell.ro }

/-- The heap of owned cells with the bytes `bs` at `a`. -/
def rwBlock (a : BitVec 64) (bs : List (BitVec 8)) : Heap :=
  { phys := fun x => (bs[(x - a).toNat]?).map HeapCell.rw }

theorem sub_succ {a x : BitVec 64} (h : x ≠ a) : (x - a).toNat = (x - (a + 1#64)).toNat + 1 := by
  bv_omega

theorem sub_self_succ (x : BitVec 64) : (x - (x + 1#64)).toNat = 2 ^ 64 - 1 := by
  bv_omega

theorem holds_roBlock (bs : List (BitVec 8)) :
    ∀ a : BitVec 64, bs.length ≤ 2 ^ 64 → (pointsToBytesRO a bs).holds (roBlock a bs) := by
  induction bs with
  | nil => intro a _; rfl
  | cons b bs ih =>
    intro a hl
    have hl' : bs.length < 2 ^ 64 := by simp only [List.length_cons] at hl; omega
    refine ⟨Heap.singletonRO a b, roBlock (a + 1#64) bs, ⟨?_, fun _ => Or.inl rfl⟩, ?_, rfl, ih _ (by omega)⟩
    · intro x
      by_cases hx : x = a
      · subst hx
        refine Or.inr (Or.inl ?_)
        show (bs[(x - (x + 1#64)).toNat]?).map HeapCell.ro = none
        rw [sub_self_succ, List.getElem?_eq_none (by omega)]
        rfl
      · refine Or.inl ?_
        show (if x = a then some (HeapCell.ro b) else none) = none
        simp only [hx, ↓reduceIte]
    · apply Heap.ext
      · funext x
        show ((b :: bs)[(x - a).toNat]?).map HeapCell.ro =
          (if x = a then some (HeapCell.ro b) else none).or ((bs[(x - (a + 1#64)).toNat]?).map HeapCell.ro)
        by_cases hx : x = a
        · subst hx
          simp
        · simp only [hx, ↓reduceIte, Option.none_or]
          rw [sub_succ hx, List.getElem?_cons_succ]
      · rfl

theorem holds_rwBlock (bs : List (BitVec 8)) :
    ∀ a : BitVec 64, bs.length ≤ 2 ^ 64 → (pointsToBytes a bs).holds (rwBlock a bs) := by
  induction bs with
  | nil => intro a _; rfl
  | cons b bs ih =>
    intro a hl
    have hl' : bs.length < 2 ^ 64 := by simp only [List.length_cons] at hl; omega
    refine ⟨Heap.singleton a b, rwBlock (a + 1#64) bs, ⟨?_, fun _ => Or.inl rfl⟩, ?_, rfl, ih _ (by omega)⟩
    · intro x
      by_cases hx : x = a
      · subst hx
        refine Or.inr (Or.inl ?_)
        show (bs[(x - (x + 1#64)).toNat]?).map HeapCell.rw = none
        rw [sub_self_succ, List.getElem?_eq_none (by omega)]
        rfl
      · refine Or.inl ?_
        show (if x = a then some (HeapCell.rw b) else none) = none
        simp only [hx, ↓reduceIte]
    · apply Heap.ext
      · funext x
        show ((b :: bs)[(x - a).toNat]?).map HeapCell.rw =
          (if x = a then some (HeapCell.rw b) else none).or ((bs[(x - (a + 1#64)).toNat]?).map HeapCell.rw)
        by_cases hx : x = a
        · subst hx
          simp
        · simp only [hx, ↓reduceIte, Option.none_or]
          rw [sub_succ hx, List.getElem?_cons_succ]
      · rfl

theorem holds_ro_unique (bs : List (BitVec 8)) :
    ∀ (a : BitVec 64) (h h' : Heap), (pointsToBytesRO a bs).holds h → (pointsToBytesRO a bs).holds h' → h = h' := by
  induction bs with
  | nil => intro a h h' e e'; exact e.trans e'.symm
  | cons b bs ih =>
    rintro a h h' ⟨h1, h2, -, rfl, e1, e2⟩ ⟨h1', h2', -, rfl, e1', e2'⟩
    rw [show h1 = h1' from e1.trans e1'.symm, ih _ _ _ e2 e2']

theorem holds_rw_unique (bs : List (BitVec 8)) :
    ∀ (a : BitVec 64) (h h' : Heap), (pointsToBytes a bs).holds h → (pointsToBytes a bs).holds h' → h = h' := by
  induction bs with
  | nil => intro a h h' e e'; exact e.trans e'.symm
  | cons b bs ih =>
    rintro a h h' ⟨h1, h2, -, rfl, e1, e2⟩ ⟨h1', h2', -, rfl, e1', e2'⟩
    rw [show h1 = h1' from e1.trans e1'.symm, ih _ _ _ e2 e2']

theorem imageFrom_unique [Kraken.Labels] (addr : Nat → Int64) (ds : List Directive) :
    ∀ (i : Nat) (h h' : Heap), (imageFrom addr ds i).holds h → (imageFrom addr ds i).holds h' → h = h' := by
  induction ds with
  | nil => intro i h h' e e'; exact e.trans e'.symm
  | cons d ds ih =>
    rintro i h h' ⟨h1, h2, -, rfl, e1, e2⟩ ⟨h1', h2', -, rfl, e1', e2'⟩
    rw [holds_ro_unique _ _ _ _ e1 e1', ih _ _ _ e2 e2']

/-- The text's image holds of one heap only. -/
theorem textImage_unique [Host] {code ro : Program} {k0 k1 : Nat} {h h' : Heap}
    (e : (textImage code ro k0 k1).holds h) (e' : (textImage code ro k0 k1).holds h') : h = h' := by
  obtain ⟨h1, h2, -, rfl, e1, e2⟩ := e
  obtain ⟨h1', h2', -, rfl, e1', e2'⟩ := e'
  rw [imageFrom_unique _ _ _ _ _ e1 e1', imageFrom_unique _ _ _ _ _ e2 e2']

theorem block_none {bs : List (BitVec 8)} {a x : BitVec 64} (f : BitVec 8 → HeapCell)
    (h : ¬ (x - a).toNat < bs.length) : (bs[(x - a).toNat]?).map f = none := by
  rw [List.getElem?_eq_none (by omega)]
  rfl

theorem block_some {bs : List (BitVec 8)} {a x : BitVec 64} {f : BitVec 8 → HeapCell} {c : HeapCell}
    (h : (bs[(x - a).toNat]?).map f = some c) :
    ∃ hi : (x - a).toNat < bs.length, c = f bs[(x - a).toNat] := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hv
  exact ⟨hi, rfl⟩

/-- A heap whose cells are in `m` and unchanged in `m'` is matched by `m'`. -/
theorem kmatches_agree {h : Heap} {m m' : DataMem} (hk : h.KMatches m)
    (ha : ∀ x c, h.phys x = some c → m'[x]? = m[x]?) : h.KMatches m' := by
  intro x c hc
  rw [get?_eq_getElem?, ha x c hc, ← get?_eq_getElem?]
  exact hk x c hc

/-- A heap with no cell in the `n` bytes at `a` is matched by the memory without them. -/
theorem satisfies_without {P : SepProp} {h : Heap} {m : DataMem} {a : BitVec 64} {n : Nat}
    (hp : P.holds h) (hk : h.KMatches m) (ho : ∀ x, (x - a).toNat < n → h.phys x = none) :
    Satisfies P (without m a n) :=
  ⟨h, hp, kmatches_agree hk fun x c hc => getElem?_without fun hx => by rw [ho x hx] at hc; cases hc⟩

/-- **The memory of a call, after the call instruction's push**: the return cell, no stack room, and the rest. -/
theorem call_mem {m : DataMem} {a : BitVec 64} {P : SepProp} (ra : Int64) (hc : Cell m a)
    (hs : Satisfies P (without m a 8)) :
    (Mem.storeInt m a 8 ra.toBitVec.toInt) =⋆ RetCell ra a ⋆ (Reserve STACK_ROOM a ⋆ Satisfies P) := by
  obtain ⟨bs, hl, hf⟩ := hc.focus
  have hst := Mem.storeInt_sep a 8 bs _ m ⟨hf, hl⟩ ra.toBitVec.toInt
  refine sep_mono (fun _ h => h) (fun m2 h2 => ?_) hst
  subst h2
  show (Owned 0 (a - BitVec.ofNat 64 0) ⋆ Satisfies P) (without m a 8)
  rw [Owned.zero, emp_sep]
  exact hs

/-- **The memory of the first call** (`Strong.callPre`, with no frame): the input's
bytes, the work region's zero bytes and the text's image, each apart from the others. -/
theorem satisfies_callPre [Host] {code ro : Program} {k0 k1 : Nat} {a : Strong.CallArgs} {himg : Heap}
    {m : DataMem} (hI : (textImage code ro k0 k1).holds himg) (hk : himg.KMatches m)
    (hin : HasAt m a.inp a.b.data.toList) (hwk : HasAt m a.work (List.replicate a.wlen 0))
    (hio : a.b.size ≤ 2 ^ 64) (hwo : a.wlen ≤ 2 ^ 64)
    (hiw : ∀ x : BitVec 64, (x - a.inp).toNat < a.b.size → ¬ (x - a.work).toNat < a.wlen)
    (hii : ∀ x : BitVec 64, (x - a.inp).toNat < a.b.size → himg.phys x = none)
    (hwi : ∀ x : BitVec 64, (x - a.work).toNat < a.wlen → himg.phys x = none) :
    ∃ h : Heap, (Strong.callPre code ro k0 k1 a ∗ emp).holds h ∧ h.KMatches m ∧
      ∀ x : BitVec 64, h.phys x ≠ none →
        (x - a.inp).toNat < a.b.size ∨ (x - a.work).toNat < a.wlen ∨ himg.phys x ≠ none := by
  have hdl : a.b.data.toList.length = a.b.size := by rw [Array.length_toList]; rfl
  have hbl : (bytesOf a.b).length = a.b.size := by rw [bytesOf, List.length_map, hdl]
  have hzl : (List.replicate a.wlen (0#8)).length = a.wlen := List.length_replicate
  have hA := holds_roBlock (bytesOf a.b) a.inp (by omega)
  have hB := holds_rwBlock (List.replicate a.wlen 0#8) a.work (by omega)
  refine ⟨((roBlock a.inp (bytesOf a.b)).union ((rwBlock a.work (List.replicate a.wlen 0#8)).union himg)).union
      Heap.empty, ⟨_, _, ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl⟩, rfl,
        ⟨_, _, ⟨?_, fun _ => Or.inl rfl⟩, rfl, hA, ⟨_, _, ⟨?_, fun _ => Or.inl rfl⟩, rfl, hB, hI⟩⟩, rfl⟩, ?_, ?_⟩
  · intro x
    by_cases hx : (x - a.inp).toNat < a.b.size
    · refine Or.inr (Or.inl ?_)
      show ((List.replicate a.wlen 0#8)[(x - a.work).toNat]?.map HeapCell.rw).or (himg.phys x) = none
      rw [block_none _ (by rw [hzl]; exact hiw x hx), hii x hx]
      rfl
    · exact Or.inl (block_none _ (by rw [hbl]; exact hx))
  · intro x
    by_cases hx : (x - a.work).toNat < a.wlen
    · exact Or.inr (Or.inl (hwi x hx))
    · exact Or.inl (block_none _ (by rw [hzl]; exact hx))
  · intro x c hc
    have hc' : ((bytesOf a.b)[(x - a.inp).toNat]?.map HeapCell.ro).or
        (((List.replicate a.wlen 0#8)[(x - a.work).toNat]?.map HeapCell.rw).or (himg.phys x)) = some c := by
      have : (((bytesOf a.b)[(x - a.inp).toNat]?.map HeapCell.ro).or
        (((List.replicate a.wlen 0#8)[(x - a.work).toNat]?.map HeapCell.rw).or (himg.phys x))).or none = some c := hc
      rwa [Option.or_none] at this
    rw [get?_eq_getElem?]
    by_cases hx : (x - a.inp).toNat < a.b.size
    · have hb : (x - a.inp).toNat < (bytesOf a.b).length := by rw [hbl]; exact hx
      rw [List.getElem?_eq_getElem hb, Option.map_some, Option.some_or] at hc'
      cases hc'
      have hh := hin (x - a.inp).toNat (by rw [hdl]; exact hx)
      rw [← eq_add_of_sub a.inp x] at hh
      rw [hh]
      simp [bytesOf, HeapCell.byte]
    · rw [block_none _ (by rw [hbl]; exact hx), Option.none_or] at hc'
      by_cases hw : (x - a.work).toNat < a.wlen
      · have hb : (x - a.work).toNat < (List.replicate a.wlen (0#8)).length := by rw [hzl]; exact hw
        rw [List.getElem?_eq_getElem hb, Option.map_some, Option.some_or] at hc'
        cases hc'
        have hh := hwk (x - a.work).toNat (by rw [List.length_replicate]; exact hw)
        rw [← eq_add_of_sub a.work x] at hh
        rw [hh]
        simp [HeapCell.byte]
      · rw [block_none _ (by rw [hzl]; exact hw), Option.none_or] at hc'
        have := hk x c hc'
        rwa [get?_eq_getElem?] at this
  · intro x hx
    by_cases h1 : (x - a.inp).toNat < a.b.size
    · exact Or.inl h1
    · by_cases h2 : (x - a.work).toNat < a.wlen
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr fun hn => hx ?_)
        show (((bytesOf a.b)[(x - a.inp).toNat]?.map HeapCell.ro).or
          (((List.replicate a.wlen 0#8)[(x - a.work).toNat]?.map HeapCell.rw).or (himg.phys x))).or none = none
        rw [block_none _ (by rw [hbl]; exact h1), block_none _ (by rw [hzl]; exact h2), hn]
        rfl

theorem kmatches_left {h1 h2 : Heap} {m : DataMem} (hk : (h1.union h2).KMatches m) : h1.KMatches m := by
  intro x c hc
  refine hk x c ?_
  show (h1.phys x).or (h2.phys x) = some c
  rw [hc, Option.some_or]

theorem kmatches_right {h1 h2 : Heap} {m : DataMem} (hd : h1.Disjoint h2) (hk : (h1.union h2).KMatches m) :
    h2.KMatches m := by
  intro x c hc
  rcases hd.1 x with h | h | ⟨b, hb1, hb2⟩
  · refine hk x c ?_
    show (h1.phys x).or (h2.phys x) = some c
    rw [h, Option.none_or, hc]
  · rw [h] at hc
    cases hc
  · rw [hb2] at hc
    cases hc
    refine hk x _ ?_
    show (h1.phys x).or (h2.phys x) = some (HeapCell.ro b)
    rw [hb1, Option.some_or]

/-- A heap matched by the second part of a memory is matched by the whole. -/
theorem kmatches_union {h : Heap} {m1 m2 : DataMem} (hk : h.KMatches m2) : h.KMatches (m1.union m2) := by
  intro x c hc
  have := hk x c hc
  rw [get?_eq_getElem?] at this ⊢
  rw [union_eq, getElem?_union, this, Option.some_or]

/-- **What a return hands back**: a heap of the returned memory's predicate, matched by the whole memory. -/
theorem ret_heap {P : SepProp} {ra : Int64} {t s : MachineData} (h : Ret STACK_ROOM (Satisfies P) ra t s) :
    ∃ hp : Heap, P.holds hp ∧ hp.KMatches s.dmem := by
  obtain ⟨-, -, -, m1, m2, hu, -, -, hm2⟩ := h
  have hm2' : (Owned 0 (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) ⋆ Satisfies P) m2 := hm2
  rw [Owned.zero, emp_sep] at hm2'
  obtain ⟨hp, hh, hk⟩ := hm2'
  exact ⟨hp, hh, hu ▸ kmatches_union hk⟩

/-- **What the first call's return says of the memory** (`Strong.callPostParse`, no frame): the work region holds
the bytes `w`, and the text's image is still there. -/
theorem parse_ret_facts [Host] {code ro : Program} {k0 k1 : Nat} {a : Strong.CallArgs} {w : List (BitVec 8)}
    {himg : Heap} {ra : Int64} {t s : MachineData} (hI : (textImage code ro k0 k1).holds himg)
    (hw : w.length ≤ 2 ^ 64)
    (h : Ret STACK_ROOM (Satisfies (Strong.callPostParse code ro k0 k1 a w ∗ emp)) ra t s) :
    (rwBlock a.work w).KMatches s.dmem ∧ himg.KMatches s.dmem := by
  obtain ⟨hp, ⟨h1, hE, -, rfl, ⟨hA, hBI, hdA, rfl, -, ⟨hB, hI', hdB, rfl, hBh, hIh⟩⟩, -⟩, hk⟩ := ret_heap h
  have hk2 := kmatches_right hdA (kmatches_left hk)
  rw [holds_rw_unique _ _ _ _ hBh (holds_rwBlock w a.work hw), textImage_unique hIh hI] at hk2
  exact ⟨kmatches_left hk2, kmatches_right (by
    rw [← holds_rw_unique _ _ _ _ hBh (holds_rwBlock w a.work hw), ← textImage_unique hIh hI]; exact hdB) hk2⟩

/-- **The memory of the second call** (`Strong.callPreFold`, with no frame): the work region's bytes and the text's
image, apart from each other. -/
theorem satisfies_callPreFold [Host] {code ro : Program} {k0 k1 : Nat} {a : Strong.CallArgs}
    {w : List (BitVec 8)} {himg : Heap} {m : DataMem} (hI : (textImage code ro k0 k1).holds himg)
    (hk : himg.KMatches m) (hwk : (rwBlock a.work w).KMatches m) (hwl : w.length = a.wlen)
    (hwo : a.wlen ≤ 2 ^ 64)
    (hwi : ∀ x : BitVec 64, (x - a.work).toNat < a.wlen → himg.phys x = none) :
    ∃ h : Heap, (Strong.callPreFold code ro k0 k1 a w ∗ emp).holds h ∧ h.KMatches m ∧
      ∀ x : BitVec 64, h.phys x ≠ none → (x - a.work).toNat < a.wlen ∨ himg.phys x ≠ none := by
  have hB := holds_rwBlock w a.work (by omega)
  refine ⟨((rwBlock a.work w).union himg).union Heap.empty,
    ⟨_, _, ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl⟩, rfl,
      ⟨_, _, ⟨?_, fun _ => Or.inl rfl⟩, rfl, hB, hI⟩, rfl⟩, ?_, ?_⟩
  · intro x
    by_cases hx : (x - a.work).toNat < a.wlen
    · exact Or.inr (Or.inl (hwi x hx))
    · exact Or.inl (block_none _ (by rw [hwl]; exact hx))
  · intro x c hc
    have hc' : ((rwBlock a.work w).phys x).or (himg.phys x) = some c := by
      have : (((rwBlock a.work w).phys x).or (himg.phys x)).or none = some c := hc
      rwa [Option.or_none] at this
    rcases hb : (rwBlock a.work w).phys x with _ | c'
    · rw [hb, Option.none_or] at hc'
      exact hk x c hc'
    · rw [hb, Option.some_or] at hc'
      cases hc'
      exact hwk x _ hb
  · intro x hx
    by_cases h2 : (x - a.work).toNat < a.wlen
    · exact Or.inl h2
    · refine Or.inr fun hn => hx ?_
      show (((w[(x - a.work).toNat]?).map HeapCell.rw).or (himg.phys x)).or none = none
      rw [block_none _ (by rw [hwl]; exact h2), hn]
      rfl

end ConLecheX86.Start
