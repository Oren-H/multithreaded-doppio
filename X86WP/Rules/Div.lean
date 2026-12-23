module

public import X86WP.Rules.Int2
import X86WP.Attr

open Kraken.X64

@[expose] public section

set_option linter.unusedSimpArgs false

open Std Std.ExtHashMap

namespace X86WP

variable [XHost]

/-- A register write fact also gives the semantics' direct register write (`setReg`), which is what
`MachineData.set` does on a register: the bridge for the registers an operation writes implicitly. -/
theorem WrM.setReg {asz w : Width} {s : MachineData} {M : DataMem → Prop} {r : Reg w} {v : w.type}
    {s' : MachineData} {M' : DataMem → Prop} (hw : WrM asz s M (.reg r) v s' M') {m : DataMem}
    (hm : M m) (st : StatusFlags) (e : MachineData → Effects) (post : MachineState → Prop)
    (h : ∀ m', M' m' → (e { s' with dmem := m', status := st }).AllC post) :
    (e ({ s with dmem := m, status := st }.setReg r v)).AllC post :=
  hw m hm st ⟨0, 0⟩ e post h

section
variable {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
  {s : MachineData} {M : DataMem → Prop}

/-- `div` (unsigned) at a width other than 8 bits: `rax := n / d`, `rdx := n % d` for the dividend
`n = hi:lo`. -/
theorem wpS_div {asz w : Width} {src : RegOrMem w} {hi lo d : w.type} {n : Nat}
    {s₁ s₂ : MachineData} {M₁ M₂ : DataMem → Prop}
    (hw8 : w ≠ .W8)
    (hdx : s.regs.get (.low .rdx w) = hi) (hax : s.regs.get (.low .rax w) = lo)
    (hn : hi.toNat * 2 ^ w.bits + lo.toNat = n)
    (hd : RdM asz s M src d) (hd0 : d ≠ 0) (hq : n / d.toNat < 2 ^ w.bits)
    (hw1 : WrM asz s M (.reg (.low .rax w)) (BitVec.ofNat w.bits (n / d.toNat)) s₁ M₁)
    (hw2 : WrM asz s₁ M₁ (.reg (.low .rdx w)) (BitVec.ofNat w.bits (n % d.toNat)) s₂ M₂)
    (h : ∀ st : StatusFlags, wpS rest Q E { s₂ with status := st } M₂) :
    wpS (.instr (.regular asz w (.div src)) :: rest) Q E s M := by
  subst hdx hax
  intro m hm'; apply wp_one; intro k
  have hc : (d == 0 || (BitVec.ofNat w.bits (n / d.toNat)).toNat != n / d.toNat) = false := by
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hq]
    exact ⟨hd0, rfl⟩
  have key : ∀ st : StatusFlags,
      (Kraken.Effects.done ⟨{ (({ s with dmem := m }.setReg (.low .rax w)
          (BitVec.ofNat w.bits (n / d.toNat))).setReg (.low .rdx w) (BitVec.ofNat w.bits (n % d.toNat)))
          with status := st }, Host.addrOf (k+1)⟩ : Effects).AllC
        (fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data) := by
    intro st
    refine WrM.setReg hw1 hm' st (fun x => .done ⟨x.setReg (.low .rdx w) (BitVec.ofNat w.bits (n % d.toNat)),
        Host.addrOf (k+1)⟩) _ (fun m₁ hm₁ => ?_)
    refine WrM.setReg hw2 hm₁ st (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _ (fun m₂ hm₂ => ?_)
    exact Or.inl ⟨rfl, h st m₂ hm₂⟩
  cases w with
  | W8 => exact absurd rfl hw8
  | W16 | W32 | W64 =>
    simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
    refine hd m hm' _ _ _ ?_
    simp only [hn, hc, Bool.false_eq_true, ↓reduceIte]
    exact key

/-- `div` after `xor %edx, %edx` (`rdx = 0`) at a width other than 8 bits: `rax := lo / d`,
`rdx := lo % d` (`BitVec` unsigned division and remainder). -/
theorem wpS_div_hi0 {asz w : Width} {src : RegOrMem w} {lo d : w.type}
    {s₁ s₂ : MachineData} {M₁ M₂ : DataMem → Prop}
    (hw8 : w ≠ .W8)
    (hax : s.regs.get (.low .rax w) = lo) (hdx : s.regs.get (.low .rdx w) = 0)
    (hd : RdM asz s M src d) (hd0 : d ≠ 0)
    (hw1 : WrM asz s M (.reg (.low .rax w)) (lo / d) s₁ M₁)
    (hw2 : WrM asz s₁ M₁ (.reg (.low .rdx w)) (lo % d) s₂ M₂)
    (h : ∀ st : StatusFlags, wpS rest Q E { s₂ with status := st } M₂) :
    wpS (.instr (.regular asz w (.div src)) :: rest) Q E s M := by
  have hlt := lo.isLt
  have hq : lo.toNat / d.toNat < 2 ^ w.bits := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt
  have e1 : BitVec.ofNat w.bits (lo.toNat / d.toNat) = lo / d := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_udiv, Nat.mod_eq_of_lt hq]
  have e2 : BitVec.ofNat w.bits (lo.toNat % d.toNat) = lo % d := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_umod,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt)]
  exact wpS_div (n := lo.toNat) hw8 hdx hax (by simp) hd hd0 hq (by rw [e1]; exact hw1)
    (by rw [e2]; exact hw2) h

/-- `divl %r32` after `xorl %edx, %edx`. AT&T: `xorl %edx, %edx; divl %esi`. -/
theorem wpS_divl_hi0 {asz : Width} {r : Reg .W32} {lo d : BitVec 32}
    {s₁ s₂ : MachineData} {M₁ M₂ : DataMem → Prop}
    (hax : s.regs.get (.low .rax .W32) = lo) (hdx : s.regs.get (.low .rdx .W32) = 0)
    (hd : RdM asz s M (.reg r) d) (hd0 : d ≠ 0)
    (hw1 : WrM asz s M (.reg (.low .rax .W32)) (lo / d) s₁ M₁)
    (hw2 : WrM asz s₁ M₁ (.reg (.low .rdx .W32)) (lo % d) s₂ M₂)
    (h : ∀ st : StatusFlags, wpS rest Q E { s₂ with status := st } M₂) :
    wpS (.instr (.regular asz .W32 (.div (.reg r))) :: rest) Q E s M :=
  wpS_div_hi0 (by decide) hax hdx hd hd0 hw1 hw2 h

/-- `divq %r64` after `xorl %edx, %edx`. AT&T: `xorl %edx, %edx; divq %r15`. -/
theorem wpS_divq_hi0 {asz : Width} {r : Reg .W64} {lo d : BitVec 64}
    {s₁ s₂ : MachineData} {M₁ M₂ : DataMem → Prop}
    (hax : s.regs.get (.low .rax .W64) = lo) (hdx : s.regs.get (.low .rdx .W64) = 0)
    (hd : RdM asz s M (.reg r) d) (hd0 : d ≠ 0)
    (hw1 : WrM asz s M (.reg (.low .rax .W64)) (lo / d) s₁ M₁)
    (hw2 : WrM asz s₁ M₁ (.reg (.low .rdx .W64)) (lo % d) s₂ M₂)
    (h : ∀ st : StatusFlags, wpS rest Q E { s₂ with status := st } M₂) :
    wpS (.instr (.regular asz .W64 (.div (.reg r))) :: rest) Q E s M :=
  wpS_div_hi0 (by decide) hax hdx hd hd0 hw1 hw2 h

/-- `divl %r32`, any `edx`. AT&T: `divl %esi`. -/
theorem wpS_divl {asz : Width} {r : Reg .W32} {hi lo d : BitVec 32} {n : Nat}
    {s₁ s₂ : MachineData} {M₁ M₂ : DataMem → Prop}
    (hdx : s.regs.get (.low .rdx .W32) = hi) (hax : s.regs.get (.low .rax .W32) = lo)
    (hn : 2 ^ 32 * hi.toNat + lo.toNat = n)
    (hd : RdM asz s M (.reg r) d) (hd0 : d ≠ 0) (hq : n / d.toNat < 2 ^ 32)
    (hw1 : WrM asz s M (.reg (.low .rax .W32)) (BitVec.ofNat 32 (n / d.toNat)) s₁ M₁)
    (hw2 : WrM asz s₁ M₁ (.reg (.low .rdx .W32)) (BitVec.ofNat 32 (n % d.toNat)) s₂ M₂)
    (h : ∀ st : StatusFlags, wpS rest Q E { s₂ with status := st } M₂) :
    wpS (.instr (.regular asz .W32 (.div (.reg r))) :: rest) Q E s M :=
  wpS_div (by decide) hdx hax (by rw [Nat.mul_comm]; exact hn) hd hd0 hq hw1 hw2 h

/-- `divq %r64`, any `rdx`. AT&T: `divq %r15`. The dividend is stated literal first (`2 ^ 64 * hi + lo`, also
in `wpS_divl`): the kernel's `Nat.mul` recurses on its second argument, so a state field `hi * 2 ^ 64` made a
kernel comparison unfold the literal. -/
theorem wpS_divq {asz : Width} {r : Reg .W64} {hi lo d : BitVec 64} {n : Nat}
    {s₁ s₂ : MachineData} {M₁ M₂ : DataMem → Prop}
    (hdx : s.regs.get (.low .rdx .W64) = hi) (hax : s.regs.get (.low .rax .W64) = lo)
    (hn : 2 ^ 64 * hi.toNat + lo.toNat = n)
    (hd : RdM asz s M (.reg r) d) (hd0 : d ≠ 0) (hq : n / d.toNat < 2 ^ 64)
    (hw1 : WrM asz s M (.reg (.low .rax .W64)) (BitVec.ofNat 64 (n / d.toNat)) s₁ M₁)
    (hw2 : WrM asz s₁ M₁ (.reg (.low .rdx .W64)) (BitVec.ofNat 64 (n % d.toNat)) s₂ M₂)
    (h : ∀ st : StatusFlags, wpS rest Q E { s₂ with status := st } M₂) :
    wpS (.instr (.regular asz .W64 (.div (.reg r))) :: rest) Q E s M :=
  wpS_div (by decide) hdx hax (by rw [Nat.mul_comm]; exact hn) hd hd0 hq hw1 hw2 h

end

attribute [xrule] wpS_divl_hi0 wpS_divq_hi0 wpS_divl wpS_divq

end X86WP
