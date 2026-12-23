module

public import X86WP.Mech.Rules
public import X86WP.Mech.Frame
public import X86WP.Heap.Bridge

open Kraken.X64

@[expose] public section

namespace X86WP.Mech

open X86WP X86WP.Heap

variable [XHost]

/-- **A call to an end, over the heap**. -/
theorem wpS_call_endH {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {a : BitVec 64}
    (htgt : ∀ m, m ⊨ P → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr a)
    (hP : P ⊢ memRegion (s.regs.get64 .rsp - 8) 8 ∗ F)
    (hend : ∀ (m : DataMem) (ra : Int64),
      (callEntry { s with dmem := m } ra).dmem ⊨ SepProp.anyHeap ∗ F →
      E (Int64.ofBitVec a) (callEntry { s with dmem := m } ra))
    (hw : WrOK (s.regs.get64 .rsp - 8) 8) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_call_end htgt (F := SepProp.Satisfies F)
    (fun m hm => sat_split_region (by decide) (SepProp.Satisfies.mono hP hm)) hw ?_
  intro m ra hm
  apply hend
  have h1 := sat_split_region (by decide) (SepProp.Satisfies.mono hP hm)
  obtain ⟨bs, hbs, hsep⟩ := Kraken.Stack.Owned.elim h1
  have h2 := Mem.storeInt_sep _ 8 bs _ m ⟨hsep, hbs⟩ ra.toBitVec.toInt
  have h3 := satisfies_of_sep_right h2
  have e : (callEntry { s with dmem := m } ra).dmem =
      Mem.storeInt m (s.regs.get64 .rsp - 8) 8 ra.toBitVec.toInt := rfl
  rw [e]
  refine SepProp.Satisfies.mono ?_ h3
  have := SepProp.sepConj_mono_left (Q := F) (SepProp.entails_anyHeap SepProp.emp)
  rw [SepProp.emp_sepConj] at this
  exact this

end X86WP.Mech
