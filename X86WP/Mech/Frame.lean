module

public import X86WP.Mech.Contract
import all X86WP.Heap.Basic
import all Kraken.Separation

open Kraken.X64

@[expose] public section

open Std Std.ExtHashMap
open Kraken.X64.Stack Kraken.X64.SysV

namespace X86WP.Mech

variable {α : Type}

/-! ## Lookups in a separating conjunction -/

/-! ## Satisfaction in a part of the memory -/

open X86WP.Heap in
/-- A heap matched by the right part of a separating conjunction of memories is matched by the whole. -/
theorem kmatches_of_sep_right {P : MemP} {m m2 : Mem 64} {h : Heap}
    (hs : ∃ m1, m = m1.union m2 ∧ P m1) (hk : h.KMatches m2) : h.KMatches m := by
  obtain ⟨m1, rfl, -⟩ := hs
  intro a c hc
  have h2 := hk a c hc
  show (m1.union m2)[a]? = _
  rw [union_eq, getElem?_union]
  rw [show m2[a]? = some (UInt8.ofBitVec c.byte) from h2, Option.some_or]

open X86WP.Heap in
/-- A memory whose right part satisfies `Q` satisfies `Q` (satisfaction is not exact). -/
theorem satisfies_of_sep_right {P : MemP} {Q : SepProp} {m : Mem 64}
    (h : m =⋆ P ⋆ SepProp.Satisfies Q) : m ⊨ Q := by
  obtain ⟨m1, m2, hu, -, hp, hh, hq, hk⟩ := h
  exact ⟨hh, hq, kmatches_of_sep_right ⟨m1, hu.symm, hp⟩ hk⟩

/-! ## The frame at an outcome -/

open X86WP.Heap in
/-- **The frame holds at every outcome.** At a return or an end of a run entered with the frame `R`, the
memory satisfies `anyHeap ∗ R`. -/
theorem Contract.Outcome.frame_sat {c : Contract α} {d : Nat} {x : α} {R : SepProp} {ra : Int64}
    {t : MachineData} {st : MachineState} (h : c.Outcome d x R ra t st) :
    st.data.dmem ⊨ SepProp.anyHeap ∗ R := by
  rcases h with ⟨_, ⟨_, _, _, hm⟩, _, _⟩ | ⟨_, hm⟩
  · rw [← sep_assoc] at hm
    exact X86WP.Heap.SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) (satisfies_of_sep_right hm)
  · exact hm

open X86WP.Heap in
/-- **The frame clause at an outcome.** With the frame `exactly hR` (exactly the cells the caller kept),
every cell of `hR` holds its byte in the memory at the outcome (a return or an end). -/
theorem Contract.Outcome.frame {c : Contract α} {d : Nat} {x : α} {hR : Heap} {ra : Int64}
    {t : MachineData} {st : MachineState} (h : c.Outcome d x (exactly hR) ra t st)
    {a : BitVec 64} {cell : HeapCell} (ha : hR.phys a = some cell) :
    st.data.dmem[a]? = some (UInt8.ofBitVec cell.byte) := by
  obtain ⟨hh, ⟨h1, h2, hd, rfl, -, rfl⟩, hk⟩ := h.frame_sat
  rcases hd.1 a with h0 | h0 | ⟨b, hb1, hb2⟩
  · have := hk a cell (by simp [Heap.union, h0, ha])
    simpa using this
  · rw [h0] at ha; cases ha
  · have := hk a (.ro b) (by simp [Heap.union, hb1])
    rw [ha] at hb2; cases hb2
    simpa using this

/-! ## The frame clause of a contract that the code meets -/

open X86WP.Heap in
/-- **The frame clause.** If the code at `entry` meets `c` with reservation `d`, then from every entry state
`t` that the convention admits with the contract's memory and the frame `exactly hR` (exactly the cells the
caller keeps), every run reaches an outcome of `c`, and at that outcome every cell of `hR` holds its byte. -/
theorem Contract.Meets.frame [XHost] {c : Contract α} {d : Nat} {entry : Int64}
    (hc : c.Meets d entry) {x : α} {ra : Int64} {t : MachineData} {hR : Heap}
    (hcall : Kraken.X64.SysV.Call d (SepProp.Satisfies (c.pre x t.noMem ∗ exactly hR)) ra t)
    (hargs : c.args x t.noMem) (hacc : c.acc x t.noMem) (hstk : StackOK d t) :
    Eventually (step1C Host.exe)
      (fun st => c.Outcome d x (exactly hR) ra t st ∧
        ∀ (a : BitVec 64) (cell : HeapCell), hR.phys a = some cell →
          st.data.dmem[a]? = some (UInt8.ofBitVec cell.byte))
      ⟨t, entry⟩ :=
  eventually_weaken _ _ _ _ (fun st h => ⟨h, fun _ _ ha => h.frame ha⟩) (hc x (exactly hR) ra t hcall hargs hacc hstk)

end X86WP.Mech
