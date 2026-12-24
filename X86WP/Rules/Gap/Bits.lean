module

public import X86WP.Rules.Div
public meta import X86WP.Attr
public import X86WP.Attr

open Kraken.X64

@[expose] public section

namespace X86WP

variable [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
  {s : MachineData} {M : DataMem → Prop}

/-- `bsr src, dst` (Kraken's semantics): every flag but `zf` undefined; `zf` is whether the source is zero;
for a nonzero source the destination gets the index of its highest set bit, `w.bits - 1 - clz a`; for a zero
source the destination is unchanged (as Kraken defines it). -/
@[xrule] theorem wpS_bsr {asz w : Width} {dst : Reg w} {src : RegOrMem w} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src a)
    (hw : WrM asz s M (.reg dst) (BitVec.ofNat w.bits (w.bits - 1) - a.clz) s' M')
    (h0 : a = 0 → ∀ st : StatusFlags, wpS rest Q E { s with status := { st with zf := true } } M)
    (h1 : a ≠ 0 → ∀ st : StatusFlags, wpS rest Q E { s' with status := { st with zf := false } } M') :
    wpS (.instr (.regular asz w (.bsr dst src)) :: rest) Q E s M := by
  intro m hm'; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm' _ _ _ ?_
  intro st
  by_cases h : a = 0
  · have hz : (a == 0) = true := by rw [beq_iff_eq]; exact h
    simp only [hz, ↓reduceIte, Kraken.Effects.AllC]
    exact Or.inl ⟨trivial, h0 h st m hm'⟩
  · have hz : (a == 0) = false := by rw [beq_eq_false_iff_ne]; exact h
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact WrM.setReg hw hm' { st with zf := false } (fun y => .done ⟨y, Host.addrOf (k+1)⟩) _
      (fun m' hm'' => Or.inl ⟨rfl, h1 h st m' hm''⟩)

/-- The value `shrd` writes: the low 64 bits of `(b ++ a) >>> n`. -/
def shrdV (b a : BitVec 64) (n : Nat) : BitVec 64 :=
  (((b.append a) >>> n).take Width.W64.bits).setWidth Width.W64.bits

/-- `shrdq $c, %src, dst` with a count `n` (the immediate masked to 6 bits) of at least 2: `dst` gets the low
64 bits of `(src ++ dst) >>> n`; `cf` is bit `n - 1` of the old `dst`; `af` and `of` undefined. -/
@[xrule] theorem wpS_shrd_imm {asz : Width} {dst : Dst .W64} {src : Reg .W64} {c : Int64} {n : Nat}
    {a : BitVec 64} {s' : MachineData} {M' : DataMem → Prop}
    (hn : (c.toBitVec.take 8).toNat &&& shiftMask .W64 = n) (hn0 : n ≠ 0) (hn1 : n ≠ 1)
    (ha : RdM asz s M dst a)
    (hw : WrM asz s M dst (shrdV (s.regs.get src) a n) s' M')
    (h : ∀ af of, wpS rest Q E
      { s' with status := Flags.res (shrdV (s.regs.get src) a n) (a.getLsbD (n - 1)) af of } M') :
    wpS (.instr (.regular asz .W64 (.shrd dst src (.imm8 (.int64 c)))) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  simp only [Reg.interp, interpMasked_imm, hn]
  have hn64 : n ≤ 63 := by
    rw [← hn]; exact Nat.and_le_right
  have hgt : ¬ (n > Width.W64.bits) := by simp [Width.bits]; omega
  simp only [beq_iff_eq, hn0, hn1, hgt, ↓reduceIte, Kraken.Effects.AllC]
  intro af of
  refine hw m hm _ _ _ _ (fun m' hm' => ?_)
  simp only [Kraken.Effects.AllC]
  exact Or.inl ⟨trivial, h af of m' hm'⟩

end X86WP
