module

public import X86WP.Operand

@[expose] public section

set_option linter.unusedSimpArgs false

open Std Std.ExtHashMap
open Kraken.Stack (Owned)

namespace X86WP

variable [XHost]

section
variable {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
  {s : MachineData} {M : DataMem → Prop}

/-! ## Data movement -/

theorem wpS_mov {asz w : Width} {dst : Dst w} {src : Operand w} {v : w.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (hv : OpRdM asz s M src v) (hw : WrM asz s M dst v s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.mov dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine hv m hm _ _ _ ?_
  exact hw m hm s.status _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

theorem wpS_movzx {asz w w' : Width} {dst : Dst w} {src : RegOrMem w'} {v : w'.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hv : RdM asz s M src v) (hw : WrM asz s M dst (v.zeroExtend w.bits) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.movzx dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine hv m hm _ _ _ ?_
  exact hw m hm s.status _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

theorem wpS_movsx {asz w w' : Width} {dst : Dst w} {src : RegOrMem w'} {v : w'.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hv : RdM asz s M src v) (hw : WrM asz s M dst (v.signExtend w.bits) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.movsx dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine hv m hm _ _ _ ?_
  exact hw m hm s.status _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `lea` at the 64-bit address size: the effective address, cut to the operand width. -/
theorem wpS_lea {w : Width} {dst : Reg w} {a : AddrExpr} {ea : BitVec 64} {s' : MachineData}
    {M' : DataMem → Prop}
    (ha : AddrEq s.regs a ea) (hw : WrM .W64 s M (.reg dst) (ea.setWidth w.bits) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular .W64 w (.lea dst a)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  have hea : ((@AddrExpr.interp _ ⟨.W64⟩ a s.regs
      ⟨Host.addrOf k, Host.addrOf (k+1)⟩).zeroExtend w.bits) = ea.setWidth w.bits := by
    rw [← ha ⟨Host.addrOf k, Host.addrOf (k+1)⟩]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, Width.bits]
    rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
  rw [hea]
  have := hw m hm s.status ⟨Host.addrOf k, Host.addrOf (k+1)⟩
    (fun s' => .done ⟨s', Host.addrOf (k+1)⟩)
    (fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)
    (fun m' hm' => Or.inl ⟨rfl, h m' hm'⟩)
  unfold MachineData.set at this
  simp only [Kraken.Effects.AllC] at this
  exact Or.imp (fun ⟨_, h2⟩ => ⟨trivial, h2⟩) id this

theorem wpS_push {asz w : Width} {src : Operand w} {v : w.type} {M' : DataMem → Prop}
    (hv : OpRdM asz s M src v)
    (hM : MemWr M (s.regs.get64 .rsp - w.bytesv) w v M')
    (hwok : WrOK (s.regs.get64 .rsp - w.bytesv) w.bytes)
    (h : wpS rest Q E { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - w.bytesv) } M') :
    wpS (.instr (.regular asz w (.push src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine hv m hm _ _ _ ?_
  obtain ⟨hsome, hM'⟩ := hM m hm
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  dsimp only
  unfold MachineData.store
  refine Kraken.Effects.AllC_require_write (by cases w <;> decide) hwok ?_
  simp only [hi, Kraken.Effects.AllC]
  exact Or.inl ⟨trivial, h _ hM'⟩

theorem wpS_pop {asz w : Width} {dst : Dst w} {v : w.type} {s' : MachineData} {M' : DataMem → Prop}
    (hM : MemRd M (s.regs.get64 .rsp) w v) (hrok : RdOK (s.regs.get64 .rsp) w.bytes)
    (hw : WrM asz { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + w.bytesv) } M dst v s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.pop dst)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  obtain ⟨i, hi, hv⟩ := hM m hm
  unfold MachineData.load
  refine Kraken.Effects.AllC_require_read (by cases w <;> decide) hrok ?_
  simp only [hi]
  rw [hv]
  exact hw m hm s.status _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-! ## Arithmetic -/

theorem wpS_add {asz w : Width} {dst : Dst w} {src : Operand w} {a b : w.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (ha : OpRdM asz s M src a) (hb : RdM asz s M dst b) (hw : WrM asz s M dst (a + b) s' M')
    (h : wpS rest Q E { s' with status := Flags.add a b } M') :
    wpS (.instr (.regular asz w (.add dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine hb m hm _ _ _ ?_
  exact hw m hm _ _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

theorem wpS_sub {asz w : Width} {dst : Dst w} {src : Operand w} {a b : w.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (ha : OpRdM asz s M src a) (hb : RdM asz s M dst b) (hw : WrM asz s M dst (b - a) s' M')
    (h : wpS rest Q E { s' with status := Flags.sub b a } M') :
    wpS (.instr (.regular asz w (.sub dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine hb m hm _ _ _ ?_
  exact hw m hm _ _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `cmp a b` sets the flags of `a - b` (Kraken's operand order: AT&T `cmp %b, %a`). -/
theorem wpS_cmp {asz w : Width} {x : RegOrMem w} {y : Operand w} {a b : w.type}
    (ha : RdM asz s M x a) (hb : OpRdM asz s M y b)
    (h : wpS rest Q E { s with status := Flags.sub a b } M) :
    wpS (.instr (.regular asz w (.cmp x y)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine hb m hm _ _ _ ?_
  simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m hm⟩

/-! ## Bitwise -/

theorem wpS_test {asz w : Width} {x : RegOrMem w} {y : Operand w} {a b : w.type}
    (ha : RdM asz s M x a) (hb : OpRdM asz s M y b)
    (h : ∀ af, wpS rest Q E { s with status := Flags.logic (a &&& b) af } M) :
    wpS (.instr (.regular asz w (.test x y)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine hb m hm _ _ _ ?_
  simp only [Kraken.Effects.AllC]; intro af; exact Or.inl ⟨trivial, h af m hm⟩

theorem wpS_and {asz w : Width} {dst : Dst w} {src : Operand w} {a b : w.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (ha : RdM asz s M dst a) (hb : OpRdM asz s M src b) (hw : WrM asz s M dst (a &&& b) s' M')
    (h : ∀ af, wpS rest Q E { s' with status := Flags.logic (a &&& b) af } M') :
    wpS (.instr (.regular asz w (.and dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine hb m hm _ _ _ ?_
  simp only [Kraken.Effects.AllC]; intro af
  exact hw m hm _ _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h af m' hm'⟩)

theorem wpS_or {asz w : Width} {dst : Dst w} {src : Operand w} {a b : w.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (ha : RdM asz s M dst a) (hb : OpRdM asz s M src b) (hw : WrM asz s M dst (a ||| b) s' M')
    (h : ∀ af, wpS rest Q E { s' with status := Flags.logic (a ||| b) af } M') :
    wpS (.instr (.regular asz w (.or dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine hb m hm _ _ _ ?_
  simp only [Kraken.Effects.AllC]; intro af
  exact hw m hm _ _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h af m' hm'⟩)

theorem wpS_xor {asz w : Width} {dst : Dst w} {src : Operand w} {a b : w.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (ha : RdM asz s M dst a) (hb : OpRdM asz s M src b) (hw : WrM asz s M dst (a ^^^ b) s' M')
    (h : ∀ af, wpS rest Q E { s' with status := Flags.logic (a ^^^ b) af } M') :
    wpS (.instr (.regular asz w (.xor dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine hb m hm _ _ _ ?_
  simp only [Kraken.Effects.AllC]; intro af
  exact hw m hm _ _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h af m' hm'⟩)

/-! ## Control flow -/

/-- An exit of a fragment: `E` holds at the address for every memory the assertion admits. -/
def ExitS (E : Int64 → MachineData → Prop) (a : Int64) (s : MachineData) (M : DataMem → Prop) :
    Prop :=
  ∀ m, M m → E a { s with dmem := m }

theorem ExitS_congr {E : Int64 → MachineData → Prop} {a a' : Int64} {s s' : MachineData}
    {M M' : DataMem → Prop} (ha : a = a') (hs : s = s') (hM : M = M') (h : ExitS E a' s' M') :
    ExitS E a s M := ha ▸ hs ▸ hM ▸ h

theorem wpS_jcc {asz w : Width} {cc : CondCode} {l : String}
    (ht : cc.interp s.status = true → ExitS E (Kraken.Labels.label! l) s M)
    (hf : cc.interp s.status = false → wpS rest Q E s M) :
    wpS (.instr (.regular asz w (.jcc cc l)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  cases hc : cc.interp s.status
  · have hc' : cc.interp ({ s with dmem := m } : MachineData).status = false := hc
    simp only [hc', Bool.false_eq_true, ↓reduceIte, Kraken.Effects.AllC]
    exact Or.inl ⟨trivial, hf hc m hm⟩
  · have hc' : cc.interp ({ s with dmem := m } : MachineData).status = true := hc
    simp only [hc', ↓reduceIte, Kraken.Effects.AllC]
    exact Or.inr (ht hc m hm)

/-- A direct jump to a label, as Kraken's parser writes it. -/
theorem wpS_jmp {asz w : Width} {l : String}
    (h : ExitS E (Kraken.Labels.label! l) s M) :
    wpS (.instr (.regular asz w (.jmp (.rel (.sub (.label l) .after_current_instruction)))) :: rest)
      Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  simp only [RelRegOrMem.interp, ConstExpr.interp!, Int64.add_sub_cancel_left,
    Int64.ofBitVec_toBitVec, Kraken.Effects.AllC]
  exact Or.inr (h m hm)

/-- An indirect jump through a register. -/
theorem wpS_jmp_reg {asz w : Width} {r : Reg64}
    (h : ExitS E (Int64.ofBitVec (s.regs.get64 r)) s M) :
    wpS (.instr (.regular asz w (.jmp (.reg (.low r .W64)))) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  simp only [RelRegOrMem.interp, Kraken.Effects.AllC]
  rw [get_low64]
  exact Or.inr (h m hm)

theorem wpS_ret {asz w : Width} {ra : BitVec 64}
    (hM : MemRd M (s.regs.get64 .rsp) .W64 ra) (hrok : RdOK (s.regs.get64 .rsp) 8)
    (h : ExitS E (Int64.ofBitVec ra) { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) } M) :
    wpS (.instr (.regular asz w .ret) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  obtain ⟨i, hi, hv⟩ := hM m hm
  unfold MachineData.load
  refine Kraken.Effects.AllC_require_read (by decide) hrok ?_
  simp only [hi]
  simp only [Width.bits] at hv
  simp only [hv, Kraken.Effects.AllC]
  exact Or.inr (h m hm)

theorem wpS_nop {asz w : Width} {n : Nat} (h : wpS rest Q E s M) :
    wpS (.instr (.regular asz w (.nop n)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  exact Or.inl ⟨trivial, h m hm⟩

theorem wpS_nopalign {asz w : Width} {n : Nat} {pad : Option Nat} (h : wpS rest Q E s M) :
    wpS (.instr (.regular asz w (.nopalign n pad)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  exact Or.inl ⟨trivial, h m hm⟩

end

end X86WP
