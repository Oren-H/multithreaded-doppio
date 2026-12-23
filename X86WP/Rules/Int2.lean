module

public import X86WP.Rules.Int
public import X86WP.Cond

open Kraken.X64

@[expose] public section

set_option linter.unusedSimpArgs false

open Std Std.ExtHashMap
open Kraken.Stack (Owned)

namespace X86WP

/-! ## Flag terms -/

namespace Flags

/-- The flags of `a + 1` (`inc`); `cf` stays. -/
def inc {w : Width} (a : w.type) (cf : Bool) : StatusFlags :=
  .from_result (a + 1) {
    cf := cf
    af := ((a + 1).take 4).unsigned != (a.take 4).unsigned + 1,
    of := (a + 1).signed != a.signed + 1 }

/-- The flags of `a - 1` (`dec`); `cf` stays. -/
def dec {w : Width} (a : w.type) (cf : Bool) : StatusFlags :=
  .from_result (a - 1) {
    cf := cf
    af := ((a - 1).take 4).unsigned != (a.take 4).unsigned - 1,
    of := (a - 1).signed != a.signed - 1 }

/-- The flags of `-b` (`neg`). -/
def neg {w : Width} (b : w.type) : StatusFlags :=
  .from_result (-b) {
    cf := b != 0
    af := (b.take 4) != 0,
    of := (-b).signed != - b.signed }

/-- The flags of `a + b + c` (`adc`, `c` the carry in). -/
def adc {w : Width} (a b : w.type) (c : Bool) : StatusFlags :=
  .from_result (a + b + BitVec.ofNat w.bits c.toNat) {
    cf := (a + b + BitVec.ofNat w.bits c.toNat).unsigned != a.unsigned + b.unsigned + (c.toNat : Int)
    af := ((a + b + BitVec.ofNat w.bits c.toNat).take 4).unsigned
      != (a.take 4).unsigned + (b.take 4).unsigned + (c.toNat : Int),
    of := (a + b + BitVec.ofNat w.bits c.toNat).signed != a.signed + b.signed + (c.toNat : Int) }

/-- The flags of `b - a - c` (`sbb`, `c` the borrow in). -/
def sbb {w : Width} (b a : w.type) (c : Bool) : StatusFlags :=
  .from_result (b - a - BitVec.ofNat w.bits c.toNat) {
    cf := (b - a - BitVec.ofNat w.bits c.toNat).unsigned != b.unsigned - a.unsigned - (c.toNat : Int)
    af := ((b - a - BitVec.ofNat w.bits c.toNat).take 4).unsigned
      != (b.take 4).unsigned - (a.take 4).unsigned - (c.toNat : Int),
    of := (b - a - BitVec.ofNat w.bits c.toNat).signed != b.signed - a.signed - (c.toNat : Int) }

/-- The flags of a result `v` with the given `cf`, `af`, `of` (`pf`, `zf`, `sf` from `v`): shifts. -/
def res {n : Nat} (v : BitVec n) (cf af of : Bool) : StatusFlags := .from_result v ⟨cf, af, of⟩

/-- The flags of a multiplication: `cf = of = c`, the others undefined (given). -/
def mul (c sf zf af pf : Bool) : StatusFlags := { cf := c, pf, af, zf, sf, of := c }

/-- The overflow flag of `dec` is the signed overflow of `a - 1`. -/
theorem dec_of {w : Width} (a : w.type) (cf : Bool) : (Flags.dec a cf).of = BitVec.ssubOverflow a 1 := by
  have h1 : BitVec.signed (1 : w.type) = 1 := by cases w <;> rfl
  rw [← X86WP.Flags.sub_of]; simp only [Flags.dec, Flags.sub, StatusFlags.from_result, h1]

/-- The overflow flag of `inc` is the signed overflow of `a + 1`. -/
theorem inc_of {w : Width} (a : w.type) (cf : Bool) : (Flags.inc a cf).of = BitVec.saddOverflow a 1 := by
  have h1 : BitVec.signed (1 : w.type) = 1 := by cases w <;> rfl
  rw [← X86WP.Flags.add_of]; simp only [Flags.inc, Flags.add, StatusFlags.from_result, h1]

theorem res_zf {n : Nat} (v : BitVec n) (cf af of : Bool) : (Flags.res v cf af of).zf = (v == 0#n) := by
  simp only [Flags.res, StatusFlags.from_result, BitVec.zero_eq]

theorem res_sf {n : Nat} (v : BitVec n) (cf af of : Bool) : (Flags.res v cf af of).sf = v.msb := by
  simp only [Flags.res, StatusFlags.from_result]

theorem res_cf {n : Nat} (v : BitVec n) (cf af of : Bool) : (Flags.res v cf af of).cf = cf := by
  simp only [Flags.res, StatusFlags.from_result]

theorem res_of {n : Nat} (v : BitVec n) (cf af of : Bool) : (Flags.res v cf af of).of = of := by
  simp only [Flags.res, StatusFlags.from_result]

theorem res_pf {n : Nat} (v : BitVec n) (cf af of : Bool) :
    (Flags.res v cf af of).pf = ((v.take 8).cpop % 2 == 0#8) := by
  simp only [Flags.res, StatusFlags.from_result, BitVec.zero_eq]

end Flags

/-! ## Shift counts -/

/-- The mask of a shift count: 6 bits for a 64-bit operand, 5 bits otherwise. -/
def shiftMask (w : Width) : Nat := match w with | .W64 => 0x3f | _ => 0x1f

theorem rotateLeft_zero {n : Nat} (x : BitVec n) : x.rotateLeft 0 = x := by
  ext i hi; simp [BitVec.getElem_rotateLeft]

theorem rotateRight_zero {n : Nat} (x : BitVec n) : x.rotateRight 0 = x := by
  ext i hi; simp [BitVec.getElem_rotateRight, hi]

/-- `bswap` on 32 bits, as Kraken writes it. -/
def bswap32 (a : BitVec 32) : BitVec 32 :=
  (a.take 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.drop 24).setWidth 32

/-- `bswap` on 64 bits, as Kraken writes it. -/
def bswap64 (a : BitVec 64) : BitVec 64 :=
  (a.take 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8
    ++ a.extractLsb' 32 8 ++ a.extractLsb' 40 8 ++ a.extractLsb' 48 8 ++ a.drop 56).setWidth 64

variable [XHost]

theorem interpMasked_imm (c : Int64) (s : MachineData) (p : Std.Rco Int64) (w : Width) :
    ShiftCountExpr.interpMasked (.imm8 (.int64 c)) s p w
      = (c.toBitVec.take 8).toNat &&& shiftMask w := by
  cases w <;> rfl

theorem interpMasked_cl (s : MachineData) (p : Std.Rco Int64) (w : Width) :
    ShiftCountExpr.interpMasked .cl s p w = ((s.regs.get64 .rcx).take 8).toNat &&& shiftMask w := by
  cases w <;> rfl

section
variable {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
  {s : MachineData} {M : DataMem → Prop}

/-! ## Unary arithmetic and bitwise operations -/

theorem wpS_inc {asz w : Width} {dst : RegOrMem w} {a : w.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a + 1) s' M')
    (h : wpS rest Q E { s' with status := Flags.inc a s.status.cf } M') :
    wpS (.instr (.regular asz w (.inc dst)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  exact hw m hm _ _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

theorem wpS_dec {asz w : Width} {dst : RegOrMem w} {a : w.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a - 1) s' M')
    (h : wpS rest Q E { s' with status := Flags.dec a s.status.cf } M') :
    wpS (.instr (.regular asz w (.dec dst)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  exact hw m hm _ _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

theorem wpS_neg {asz w : Width} {dst : RegOrMem w} {b : w.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (hb : RdM asz s M dst b) (hw : WrM asz s M dst (-b) s' M')
    (h : wpS rest Q E { s' with status := Flags.neg b } M') :
    wpS (.instr (.regular asz w (.neg dst)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine hb m hm _ _ _ ?_
  exact hw m hm _ _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

theorem wpS_not {asz w : Width} {dst : Dst w} {a : w.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (~~~a) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.not dst)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  exact hw m hm s.status _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-! ## Arithmetic with carry -/

theorem wpS_adc {asz w : Width} {dst : Dst w} {src : Operand w} {a b : w.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (ha : OpRdM asz s M src a) (hb : RdM asz s M dst b)
    (hw : WrM asz s M dst (a + b + BitVec.ofNat w.bits s.status.cf.toNat) s' M')
    (h : wpS rest Q E { s' with status := Flags.adc a b s.status.cf } M') :
    wpS (.instr (.regular asz w (.adc dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine hb m hm _ _ _ ?_
  exact hw m hm _ _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

theorem wpS_sbb {asz w : Width} {dst : Dst w} {src : Operand w} {a b : w.type} {s' : MachineData}
    {M' : DataMem → Prop}
    (ha : OpRdM asz s M src a) (hb : RdM asz s M dst b)
    (hw : WrM asz s M dst (b - a - BitVec.ofNat w.bits s.status.cf.toNat) s' M')
    (h : wpS rest Q E { s' with status := Flags.sbb b a s.status.cf } M') :
    wpS (.instr (.regular asz w (.sbb dst src)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine hb m hm _ _ _ ?_
  exact hw m hm _ _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

theorem wpS_shl {asz w : Width} {dst : Dst w} {cnt : ShiftCountExpr} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : ∀ (m : DataMem) p, ShiftCountExpr.interpMasked cnt { s with dmem := m } p w = n)
    (hnw : n < w.bits)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a <<< n) s' M')
    (h : ∀ af of, wpS rest Q E { s' with status :=
      (if n = 0 then s.status
       else Flags.res (a <<< n) (a <<< (n - 1)).msb af
         (if n = 1 then (a <<< n).msb != a.msb else of)) } M') :
    wpS (.instr (.regular asz w (.shl dst cnt)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  simp only [hn m]
  by_cases h0 : n = 0
  · subst h0
    have hw' := hw; rw [BitVec.shiftLeft_zero] at hw'
    simp only [beq_self_eq_true, ↓reduceIte]
    refine hw' m hm _ _ _ _ (fun m' hm' => ?_)
    have h' := h false false m' hm'
    simp only [↓reduceIte] at h'
    simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩
  · simp only [h0, hnw, beq_iff_eq, ↓reduceIte, Kraken.Effects.AllC]
    intro af
    by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceIte]
      refine hw m hm _ _ _ _ (fun m' hm' => ?_)
      have h' := h af false m' hm'
      simp only [↓reduceIte, h0] at h'
      simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩
    · simp only [h1, ↓reduceIte, Kraken.Effects.AllC]
      intro of
      refine hw m hm _ _ _ _ (fun m' hm' => ?_)
      have h' := h af of m' hm'
      simp only [↓reduceIte, h0, h1] at h'
      simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩

theorem wpS_shr {asz w : Width} {dst : Dst w} {cnt : ShiftCountExpr} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : ∀ (m : DataMem) p, ShiftCountExpr.interpMasked cnt { s with dmem := m } p w = n)
    (hnw : n < w.bits)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a >>> n) s' M')
    (h : ∀ af of, wpS rest Q E { s' with status :=
      (if n = 0 then s.status
       else Flags.res (a >>> n) (a.getLsbD (n - 1)) af (if n = 1 then a.msb else of)) } M') :
    wpS (.instr (.regular asz w (.shr dst cnt)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  simp only [hn m]
  by_cases h0 : n = 0
  · subst h0
    have hw' := hw; rw [BitVec.ushiftRight_zero] at hw'
    simp only [beq_self_eq_true, ↓reduceIte]
    refine hw' m hm _ _ _ _ (fun m' hm' => ?_)
    have h' := h false false m' hm'
    simp only [↓reduceIte] at h'
    simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩
  · simp only [h0, hnw, beq_iff_eq, ↓reduceIte, Kraken.Effects.AllC]
    intro af
    by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceIte]
      refine hw m hm _ _ _ _ (fun m' hm' => ?_)
      have h' := h af false m' hm'
      simp only [↓reduceIte, h0] at h'
      simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩
    · simp only [h1, ↓reduceIte, Kraken.Effects.AllC]
      intro of
      refine hw m hm _ _ _ _ (fun m' hm' => ?_)
      have h' := h af of m' hm'
      simp only [↓reduceIte, h0, h1] at h'
      simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩

theorem wpS_sar {asz w : Width} {dst : Dst w} {cnt : ShiftCountExpr} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : ∀ (m : DataMem) p, ShiftCountExpr.interpMasked cnt { s with dmem := m } p w = n)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a.sshiftRight n) s' M')
    (h : ∀ af of, wpS rest Q E { s' with status :=
      (if n = 0 then s.status
       else Flags.res (a.sshiftRight n) ((a.sshiftRight (n - 1)).getLsbD 0) af
         (if n = 1 then false else of)) } M') :
    wpS (.instr (.regular asz w (.sar dst cnt)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  simp only [hn m]
  by_cases h0 : n = 0
  · subst h0
    have hw' := hw; rw [BitVec.sshiftRight_zero] at hw'
    simp only [beq_self_eq_true, ↓reduceIte]
    refine hw' m hm _ _ _ _ (fun m' hm' => ?_)
    have h' := h false false m' hm'
    simp only [↓reduceIte] at h'
    simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩
  · simp only [h0, beq_iff_eq, ↓reduceIte, Kraken.Effects.AllC]
    intro af
    by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceIte]
      refine hw m hm _ _ _ _ (fun m' hm' => ?_)
      have h' := h af false m' hm'
      simp only [↓reduceIte, h0] at h'
      simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩
    · simp only [h1, ↓reduceIte, Kraken.Effects.AllC]
      intro of
      refine hw m hm _ _ _ _ (fun m' hm' => ?_)
      have h' := h af of m' hm'
      simp only [↓reduceIte, h0, h1] at h'
      simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩

theorem wpS_rol {asz w : Width} {dst : Dst w} {cnt : ShiftCountExpr} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : ∀ (m : DataMem) p, ShiftCountExpr.interpMasked cnt { s with dmem := m } p w = n)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a.rotateLeft n) s' M')
    (h : ∀ of, wpS rest Q E { s' with status :=
      (if n = 0 then s.status
       else { s.status with cf := (a.rotateLeft n).getLsbD 0,
                            of := (if n = 1 then (a.rotateLeft n).msb != a.msb else of) }) } M') :
    wpS (.instr (.regular asz w (.rol dst cnt)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  simp only [hn m]
  by_cases h0 : n = 0
  · subst h0
    have hw' := hw; rw [rotateLeft_zero] at hw'
    simp only [beq_self_eq_true, ↓reduceIte]
    refine hw' m hm _ _ _ _ (fun m' hm' => ?_)
    have h' := h false m' hm'
    simp only [↓reduceIte] at h'
    simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩
  · simp only [h0, beq_iff_eq, ↓reduceIte, Kraken.Effects.AllC]
    by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceIte]
      refine hw m hm _ _ _ _ (fun m' hm' => ?_)
      have h' := h false m' hm'
      simp only [↓reduceIte, h0] at h'
      simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩
    · simp only [h1, ↓reduceIte, Kraken.Effects.AllC]
      intro of
      refine hw m hm _ _ _ _ (fun m' hm' => ?_)
      have h' := h of m' hm'
      simp only [↓reduceIte, h0, h1] at h'
      simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩

theorem wpS_ror {asz w : Width} {dst : Dst w} {cnt : ShiftCountExpr} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : ∀ (m : DataMem) p, ShiftCountExpr.interpMasked cnt { s with dmem := m } p w = n)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a.rotateRight n) s' M')
    (h : ∀ of, wpS rest Q E { s' with status :=
      (if n = 0 then s.status
       else { s.status with cf := (a.rotateRight n).msb,
                            of := (if n = 1 then (a.rotateRight n).msb != a.msb else of) }) } M') :
    wpS (.instr (.regular asz w (.ror dst cnt)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  simp only [hn m]
  by_cases h0 : n = 0
  · subst h0
    have hw' := hw; rw [rotateRight_zero] at hw'
    simp only [beq_self_eq_true, ↓reduceIte]
    refine hw' m hm _ _ _ _ (fun m' hm' => ?_)
    have h' := h false m' hm'
    simp only [↓reduceIte] at h'
    simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩
  · simp only [h0, beq_iff_eq, ↓reduceIte, Kraken.Effects.AllC]
    by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceIte]
      refine hw m hm _ _ _ _ (fun m' hm' => ?_)
      have h' := h false m' hm'
      simp only [↓reduceIte, h0] at h'
      simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩
    · simp only [h1, ↓reduceIte, Kraken.Effects.AllC]
      intro of
      refine hw m hm _ _ _ _ (fun m' hm' => ?_)
      have h' := h of m' hm'
      simp only [↓reduceIte, h0, h1] at h'
      simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h'⟩

/-! ## Shifts and rotates by an immediate -/

theorem wpS_shl_imm {asz w : Width} {dst : Dst w} {c : Int64} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (c.toBitVec.take 8).toNat &&& shiftMask w = n) (hn0 : n ≠ 0) (hnw : n < w.bits)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a <<< n) s' M')
    (h : ∀ af of, wpS rest Q E { s' with status :=
      (Flags.res (a <<< n) (a <<< (n - 1)).msb af (if n = 1 then (a <<< n).msb != a.msb else of)) } M') :
    wpS (.instr (.regular asz w (.shl dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_shl (fun _ p => (interpMasked_imm c _ p w).trans hn) hnw ha hw
    (fun af of => by rw [ite_eq_right hn0]; exact h af of)

theorem wpS_shl_imm0 {asz w : Width} {dst : Dst w} {c : Int64} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (c.toBitVec.take 8).toNat &&& shiftMask w = 0)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst a s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.shl dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_shl (fun _ p => (interpMasked_imm c _ p w).trans hn) (by cases w <;> decide) ha
    (by rw [BitVec.shiftLeft_zero]; exact hw) (fun _ _ => by rw [ite_eq_left rfl]; exact h)

theorem wpS_shr_imm {asz w : Width} {dst : Dst w} {c : Int64} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (c.toBitVec.take 8).toNat &&& shiftMask w = n) (hn0 : n ≠ 0) (hnw : n < w.bits)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a >>> n) s' M')
    (h : ∀ af of, wpS rest Q E { s' with status :=
      (Flags.res (a >>> n) (a.getLsbD (n - 1)) af (if n = 1 then a.msb else of)) } M') :
    wpS (.instr (.regular asz w (.shr dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_shr (fun _ p => (interpMasked_imm c _ p w).trans hn) hnw ha hw
    (fun af of => by rw [ite_eq_right hn0]; exact h af of)

theorem wpS_shr_imm0 {asz w : Width} {dst : Dst w} {c : Int64} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (c.toBitVec.take 8).toNat &&& shiftMask w = 0)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst a s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.shr dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_shr (fun _ p => (interpMasked_imm c _ p w).trans hn) (by cases w <;> decide) ha
    (by rw [BitVec.ushiftRight_zero]; exact hw) (fun _ _ => by rw [ite_eq_left rfl]; exact h)

theorem wpS_sar_imm {asz w : Width} {dst : Dst w} {c : Int64} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (c.toBitVec.take 8).toNat &&& shiftMask w = n) (hn0 : n ≠ 0)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a.sshiftRight n) s' M')
    (h : ∀ af of, wpS rest Q E { s' with status :=
      (Flags.res (a.sshiftRight n) ((a.sshiftRight (n - 1)).getLsbD 0) af
        (if n = 1 then false else of)) } M') :
    wpS (.instr (.regular asz w (.sar dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_sar (fun _ p => (interpMasked_imm c _ p w).trans hn) ha hw
    (fun af of => by rw [ite_eq_right hn0]; exact h af of)

theorem wpS_sar_imm0 {asz w : Width} {dst : Dst w} {c : Int64} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (c.toBitVec.take 8).toNat &&& shiftMask w = 0)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst a s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.sar dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_sar (fun _ p => (interpMasked_imm c _ p w).trans hn) ha
    (by rw [BitVec.sshiftRight_zero]; exact hw) (fun _ _ => by rw [ite_eq_left rfl]; exact h)

theorem wpS_rol_imm {asz w : Width} {dst : Dst w} {c : Int64} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (c.toBitVec.take 8).toNat &&& shiftMask w = n) (hn0 : n ≠ 0)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a.rotateLeft n) s' M')
    (h : ∀ of, wpS rest Q E { s' with status :=
      { s.status with cf := (a.rotateLeft n).getLsbD 0,
                      of := (if n = 1 then (a.rotateLeft n).msb != a.msb else of) } } M') :
    wpS (.instr (.regular asz w (.rol dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_rol (fun _ p => (interpMasked_imm c _ p w).trans hn) ha hw
    (fun of => by rw [ite_eq_right hn0]; exact h of)

theorem wpS_rol_imm0 {asz w : Width} {dst : Dst w} {c : Int64} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (c.toBitVec.take 8).toNat &&& shiftMask w = 0)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst a s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.rol dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_rol (fun _ p => (interpMasked_imm c _ p w).trans hn) ha
    (by rw [rotateLeft_zero]; exact hw) (fun _ => by rw [ite_eq_left rfl]; exact h)

theorem wpS_ror_imm {asz w : Width} {dst : Dst w} {c : Int64} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (c.toBitVec.take 8).toNat &&& shiftMask w = n) (hn0 : n ≠ 0)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a.rotateRight n) s' M')
    (h : ∀ of, wpS rest Q E { s' with status :=
      { s.status with cf := (a.rotateRight n).msb,
                      of := (if n = 1 then (a.rotateRight n).msb != a.msb else of) } } M') :
    wpS (.instr (.regular asz w (.ror dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_ror (fun _ p => (interpMasked_imm c _ p w).trans hn) ha hw
    (fun of => by rw [ite_eq_right hn0]; exact h of)

theorem wpS_ror_imm0 {asz w : Width} {dst : Dst w} {c : Int64} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : (c.toBitVec.take 8).toNat &&& shiftMask w = 0)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst a s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.ror dst (.imm8 (.int64 c)))) :: rest) Q E s M :=
  wpS_ror (fun _ p => (interpMasked_imm c _ p w).trans hn) ha
    (by rw [rotateRight_zero]; exact hw) (fun _ => by rw [ite_eq_left rfl]; exact h)

theorem wpS_shl_cl {asz w : Width} {dst : Dst w} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : ((s.regs.get64 .rcx).take 8).toNat &&& shiftMask w = n) (hnw : n < w.bits)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a <<< n) s' M')
    (h : ∀ af of, wpS rest Q E { s' with status :=
      (if n = 0 then s.status
       else Flags.res (a <<< n) (a <<< (n - 1)).msb af
         (if n = 1 then (a <<< n).msb != a.msb else of)) } M') :
    wpS (.instr (.regular asz w (.shl dst .cl)) :: rest) Q E s M :=
  wpS_shl (fun _ p => (interpMasked_cl _ p w).trans hn) hnw ha hw h

theorem wpS_shr_cl {asz w : Width} {dst : Dst w} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : ((s.regs.get64 .rcx).take 8).toNat &&& shiftMask w = n) (hnw : n < w.bits)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a >>> n) s' M')
    (h : ∀ af of, wpS rest Q E { s' with status :=
      (if n = 0 then s.status
       else Flags.res (a >>> n) (a.getLsbD (n - 1)) af (if n = 1 then a.msb else of)) } M') :
    wpS (.instr (.regular asz w (.shr dst .cl)) :: rest) Q E s M :=
  wpS_shr (fun _ p => (interpMasked_cl _ p w).trans hn) hnw ha hw h

theorem wpS_sar_cl {asz w : Width} {dst : Dst w} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : ((s.regs.get64 .rcx).take 8).toNat &&& shiftMask w = n)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a.sshiftRight n) s' M')
    (h : ∀ af of, wpS rest Q E { s' with status :=
      (if n = 0 then s.status
       else Flags.res (a.sshiftRight n) ((a.sshiftRight (n - 1)).getLsbD 0) af
         (if n = 1 then false else of)) } M') :
    wpS (.instr (.regular asz w (.sar dst .cl)) :: rest) Q E s M :=
  wpS_sar (fun _ p => (interpMasked_cl _ p w).trans hn) ha hw h

theorem wpS_rol_cl {asz w : Width} {dst : Dst w} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : ((s.regs.get64 .rcx).take 8).toNat &&& shiftMask w = n)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a.rotateLeft n) s' M')
    (h : ∀ of, wpS rest Q E { s' with status :=
      (if n = 0 then s.status
       else { s.status with cf := (a.rotateLeft n).getLsbD 0,
                            of := (if n = 1 then (a.rotateLeft n).msb != a.msb else of) }) } M') :
    wpS (.instr (.regular asz w (.rol dst .cl)) :: rest) Q E s M :=
  wpS_rol (fun _ p => (interpMasked_cl _ p w).trans hn) ha hw h

theorem wpS_ror_cl {asz w : Width} {dst : Dst w} {n : Nat} {a : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hn : ((s.regs.get64 .rcx).take 8).toNat &&& shiftMask w = n)
    (ha : RdM asz s M dst a) (hw : WrM asz s M dst (a.rotateRight n) s' M')
    (h : ∀ of, wpS rest Q E { s' with status :=
      (if n = 0 then s.status
       else { s.status with cf := (a.rotateRight n).msb,
                            of := (if n = 1 then (a.rotateRight n).msb != a.msb else of) }) } M') :
    wpS (.instr (.regular asz w (.ror dst .cl)) :: rest) Q E s M :=
  wpS_ror (fun _ p => (interpMasked_cl _ p w).trans hn) ha hw h

/-! ## Condition codes as values -/

/-- `setcc`: the condition, as `0` or `1` of the operand width. -/
theorem wpS_setcc {asz w : Width} {cc : CondCode} {dst : Dst w} {s' : MachineData}
    {M' : DataMem → Prop}
    (hw : WrM asz s M dst (BitVec.ofNat w.bits (cc.interp s.status).toNat) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.setcc cc dst)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  exact hw m hm s.status _ _ _ (fun m' hm' => by simp only [Kraken.Effects.AllC]; exact Or.inl ⟨trivial, h m' hm'⟩)

/-- `cmovcc`: the destination register is written also when the condition is false (with its old value
`d`, which zero-extends a 32-bit register). -/
theorem wpS_cmovcc {asz w : Width} {cc : CondCode} {dst : Reg w} {src : RegOrMem w} {v d : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (hv : RdM asz s M src v) (hd : s.regs.get dst = d)
    (hw : WrM asz s M (.reg dst) (if cc.interp s.status then v else d) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz w (.cmovcc cc dst src)) :: rest) Q E s M := by
  subst hd
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine hv m hm _ _ _ ?_
  have := hw m hm s.status ⟨Host.addrOf k, Host.addrOf (k+1)⟩
    (fun s' => .done ⟨s', Host.addrOf (k+1)⟩)
    (fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)
    (fun m' hm' => Or.inl ⟨rfl, h m' hm'⟩)
  unfold MachineData.set at this
  simp only [Kraken.Effects.AllC] at this
  simp only [Kraken.Effects.AllC]
  exact Or.imp (fun ⟨_, h2⟩ => ⟨trivial, h2⟩) id this

/-! ## Multiplication -/

/-- `imul` with two operands: the product is written to the first. -/
theorem wpS_imul2 {asz w : Width} {src1 : RegOrMem w} {src2 : Operand w} {a b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src1 a) (hb : OpRdM asz s M src2 b) (hw : WrM asz s M src1 (a * b) s' M')
    (h : ∀ sf zf af pf, wpS rest Q E { s' with status :=
      (Flags.mul ((a * b).signed != a.signed * b.signed) sf zf af pf) } M') :
    wpS (.instr (.regular asz w (.imul none src1 src2)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine hb m hm _ _ _ ?_
  refine hw m hm _ _ _ _ (fun m' hm' => ?_)
  simp only [Kraken.Effects.AllC]
  intro sf zf af pf
  exact Or.inl ⟨trivial, h sf zf af pf m' hm'⟩

/-- `imul` with three operands: `dst := src1 * src2`. -/
theorem wpS_imul3 {asz w : Width} {dst : Dst w} {src1 : RegOrMem w} {src2 : Operand w} {a b : w.type}
    {s' : MachineData} {M' : DataMem → Prop}
    (ha : RdM asz s M src1 a) (hb : OpRdM asz s M src2 b) (hw : WrM asz s M dst (a * b) s' M')
    (h : ∀ sf zf af pf, wpS rest Q E { s' with status :=
      (Flags.mul ((a * b).signed != a.signed * b.signed) sf zf af pf) } M') :
    wpS (.instr (.regular asz w (.imul (some dst) src1 src2)) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine ha m hm _ _ _ ?_
  refine hb m hm _ _ _ ?_
  refine hw m hm _ _ _ _ (fun m' hm' => ?_)
  simp only [Kraken.Effects.AllC]
  intro sf zf af pf
  exact Or.inl ⟨trivial, h sf zf af pf m' hm'⟩

omit [XHost] in
/-- The high half `mul` writes, as a natural-number quotient. -/
theorem mul_hi_eq {n : Nat} (a b : BitVec n) :
    BitVec.ofInt n ((a.unsigned * b.unsigned) >>> n) = BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n) := by
  simp only [BitVec.unsigned]
  rw [show ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) by push_cast; rfl,
    ← Int.natCast_shiftRight, BitVec.ofInt_natCast, Nat.shiftRight_eq_div_pow]

/-- `mul` (unsigned, one operand), not on 8 bits: `rdx:rax := rax * src` at the operand width. -/
theorem wpS_mul {asz w : Width} {src : RegOrMem w} {a b : w.type}
    (hw8 : w ≠ .W8) (hax : s.regs.get (.low .rax w) = a) (hb : RdM asz s M src b)
    (h : ∀ sf zf af pf, wpS rest Q E { s with
      regs := (s.regs.set (.low .rax w) (a * b)).set (.low .rdx w)
        (BitVec.ofInt w.bits ((a.unsigned * b.unsigned) >>> w.bits)),
      status := Flags.mul ((a * b).unsigned != a.unsigned * b.unsigned) sf zf af pf } M) :
    wpS (.instr (.regular asz w (.mul src)) :: rest) Q E s M := by
  subst hax
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine hb m hm _ _ _ ?_
  have hb8 : (w == .W8) = false := by cases w <;> first | exact absurd rfl hw8 | rfl
  simp only [hb8, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.AllC]
  intro sf zf af pf
  exact Or.inl ⟨trivial, h sf zf af pf m hm⟩

/-- `imul` with one operand (signed), not on 8 bits: `rdx:rax := rax * src` at twice the operand
width. -/
theorem wpS_imul1 {asz w : Width} {src : RegOrMem w} {a b : w.type}
    (hw8 : w ≠ .W8) (hax : s.regs.get (.low .rax w) = a) (hb : RdM asz s M src b)
    (h : ∀ sf zf af pf, wpS rest Q E { s with
      regs := (s.regs.set (.low .rax w) ((BitVec.ofInt (w.bits * 2) (a.toInt * b.toInt)).take w.bits)).set
        (.low .rdx w) (((BitVec.ofInt (w.bits * 2) (a.toInt * b.toInt)).drop w.bits).setWidth w.bits),
      status := Flags.mul (a.toInt * b.toInt != (BitVec.ofInt w.bits (a.toInt * b.toInt)).toInt)
        sf zf af pf } M) :
    wpS (.instr (.regular asz w (.imul1 src)) :: rest) Q E s M := by
  subst hax
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  refine hb m hm _ _ _ ?_
  have hb8 : (w == .W8) = false := by cases w <;> first | exact absurd rfl hw8 | rfl
  simp only [hb8, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.AllC]
  intro sf zf af pf
  exact Or.inl ⟨trivial, h sf zf af pf m hm⟩

/-! ## Exchange, byte swap, direction flag -/

/-- `xchg r, src` of two registers: `r` gets `src`'s value `b`, then `src` gets `r`'s old value `a`. (With a memory
operand Kraken's `xchg` is one atomic read-modify-write; no rule here.) -/
theorem wpS_xchg {asz w : Width} {r : Reg w} {src : Reg w} {a b : w.type}
    {s' s'' : MachineData} {M' M'' : DataMem → Prop}
    (ha : RdM asz s M (.reg r) a) (hb : s.regs.get src = b)
    (hw : WrM asz s M (.reg r) b s' M') (hw2 : WrM asz s' M' (.reg src) a s'' M'')
    (h : wpS rest Q E { s'' with status := s.status } M'') :
    wpS (.instr (.regular asz w (.xchg (.reg r) src)) :: rest) Q E s M := by
  subst hb
  intro m hm; apply wp_one; intro k
  letI : AddressSize := .mk asz
  show Kraken.Effects.AllC _ (RegOrMem.interp (.reg r) { s with dmem := m }
    ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ (fun a s₁ => MachineData.set s₁ (.reg r)
      (s.regs.get src) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s₂ => .done ⟨s₂.setReg src a, Host.addrOf (k + 1)⟩)))
  refine ha m hm _ _ _ ?_
  refine hw m hm s.status _ _ _ (fun m' hm' => ?_)
  have := hw2 m' hm' s.status ⟨Host.addrOf k, Host.addrOf (k+1)⟩
    (fun s' => .done ⟨s', Host.addrOf (k+1)⟩)
    (fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)
    (fun m'' hm'' => Or.inl ⟨rfl, h m'' hm''⟩)
  unfold MachineData.set at this
  simp only [Kraken.Effects.AllC] at this
  simp only [Kraken.Effects.AllC]
  exact Or.imp (fun ⟨_, h2⟩ => ⟨trivial, h2⟩) id this

theorem wpS_bswap32 {asz : Width} {dst : Reg .W32} {a : BitVec 32} {s' : MachineData}
    {M' : DataMem → Prop}
    (hd : s.regs.get dst = a) (hw : WrM asz s M (.reg dst) (bswap32 a) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz .W32 (.bswap dst)) :: rest) Q E s M := by
  subst hd
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  have := hw m hm s.status ⟨Host.addrOf k, Host.addrOf (k+1)⟩
    (fun s' => .done ⟨s', Host.addrOf (k+1)⟩)
    (fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)
    (fun m' hm' => Or.inl ⟨rfl, h m' hm'⟩)
  unfold MachineData.set at this
  simp only [Kraken.Effects.AllC] at this
  exact Or.imp (fun ⟨_, h2⟩ => ⟨trivial, h2⟩) id this

theorem wpS_bswap64 {asz : Width} {dst : Reg .W64} {a : BitVec 64} {s' : MachineData}
    {M' : DataMem → Prop}
    (hd : s.regs.get dst = a) (hw : WrM asz s M (.reg dst) (bswap64 a) s' M')
    (h : wpS rest Q E { s' with status := s.status } M') :
    wpS (.instr (.regular asz .W64 (.bswap dst)) :: rest) Q E s M := by
  subst hd
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  have := hw m hm s.status ⟨Host.addrOf k, Host.addrOf (k+1)⟩
    (fun s' => .done ⟨s', Host.addrOf (k+1)⟩)
    (fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)
    (fun m' hm' => Or.inl ⟨rfl, h m' hm'⟩)
  unfold MachineData.set at this
  simp only [Kraken.Effects.AllC] at this
  exact Or.imp (fun ⟨_, h2⟩ => ⟨trivial, h2⟩) id this

theorem wpS_cld {asz w : Width} (h : wpS rest Q E { s with df := false } M) :
    wpS (.instr (.regular asz w .cld) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  exact Or.inl ⟨trivial, h m hm⟩

theorem wpS_std {asz w : Width} (h : wpS rest Q E { s with df := true } M) :
    wpS (.instr (.regular asz w .std) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  exact Or.inl ⟨trivial, h m hm⟩

/-- A direct call to a label, as Kraken's parser writes it. -/
theorem wpS_call_exit {asz w : Width} {l : String} {M' : BitVec 64 → DataMem → Prop}
    (hM : ∀ ra, MemWr M (s.regs.get64 .rsp - 8) .W64 ra (M' ra))
    (hwok : WrOK (s.regs.get64 .rsp - 8) 8)
    (h : ∀ ra : BitVec 64, ExitS E (Kraken.Labels.label! l)
      { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8) } (M' ra)) :
    wpS (.instr (.regular asz w (.call (.rel (.sub (.label l) .after_current_instruction)))) :: rest)
      Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  simp only [RelRegOrMem.interp, ConstExpr.interp!, Int64.add_sub_cancel_left,
    Int64.ofBitVec_toBitVec]
  obtain ⟨hsome, hM'⟩ := hM (Host.addrOf (k+1)).toBitVec m hm
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  have e : s.regs.get64 .rsp - Width.W64.bytesv = s.regs.get64 .rsp - 8 := rfl
  rw [e]
  unfold MachineData.store
  refine Kraken.Effects.AllC_require_write (Width.bytes_lt _) hwok ?_
  simp only [hi, Kraken.Effects.AllC]
  exact Or.inr (h _ _ hM')

/-- An indirect call through a 64-bit register (the target is read before `rsp` moves). -/
theorem wpS_call_reg_exit {asz w : Width} {r : Reg64} {M' : BitVec 64 → DataMem → Prop}
    (hM : ∀ ra, MemWr M (s.regs.get64 .rsp - 8) .W64 ra (M' ra))
    (hwok : WrOK (s.regs.get64 .rsp - 8) 8)
    (h : ∀ ra : BitVec 64, ExitS E (Int64.ofBitVec (s.regs.get64 r))
      { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8) } (M' ra)) :
    wpS (.instr (.regular asz w (.call (.reg (.low r .W64)))) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  simp only [RelRegOrMem.interp]
  rw [get_low64]
  obtain ⟨hsome, hM'⟩ := hM (Host.addrOf (k+1)).toBitVec m hm
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  have e : s.regs.get64 .rsp - Width.W64.bytesv = s.regs.get64 .rsp - 8 := rfl
  rw [e]
  unfold MachineData.store
  refine Kraken.Effects.AllC_require_write (Width.bytes_lt _) hwok ?_
  simp only [hi, Kraken.Effects.AllC]
  exact Or.inr (h _ _ hM')

/-- An indirect call through memory (64-bit address size): the target is loaded at `ea` before `rsp`
moves. -/
theorem wpS_call_mem_exit {w : Width} {a : AddrExpr} {ea t : BitVec 64}
    {M' : BitVec 64 → DataMem → Prop}
    (ha : AddrEq s.regs a ea) (ht : MemRd M ea .W64 t) (hrok : RdOK ea 8)
    (hM : ∀ ra, MemWr M (s.regs.get64 .rsp - 8) .W64 ra (M' ra))
    (hwok : WrOK (s.regs.get64 .rsp - 8) 8)
    (h : ∀ ra : BitVec 64, ExitS E (Int64.ofBitVec t)
      { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8) } (M' ra)) :
    wpS (.instr (.regular .W64 w (.call (.mem a))) :: rest) Q E s M := by
  intro m hm; apply wp_one; intro k
  simp only [Directive.body, Instr.body, Operation.interp, Kraken.Effects.AllC]
  simp only [RelRegOrMem.interp]
  have hea : (@AddrExpr.interp _ ⟨.W64⟩ a ({ s with dmem := m } : MachineData).regs
      ⟨Host.addrOf k, Host.addrOf (k+1)⟩).zeroExtend 64 = ea := ha _
  rw [hea]
  obtain ⟨j, hj, hv⟩ := ht m hm
  unfold MachineData.load
  refine Kraken.Effects.AllC_require_read (Width.bytes_lt _) hrok ?_
  simp only [hj]
  simp only [Width.bits] at hv
  rw [hv]
  obtain ⟨hsome, hM'⟩ := hM (Host.addrOf (k+1)).toBitVec m hm
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  have e : s.regs.get64 .rsp - Width.W64.bytesv = s.regs.get64 .rsp - 8 := rfl
  rw [e]
  unfold MachineData.store
  refine Kraken.Effects.AllC_require_write (Width.bytes_lt _) hwok ?_
  simp only [hi, Kraken.Effects.AllC]
  exact Or.inr (h _ _ hM')

end

/-! ## Condition codes after `inc`, `dec`, `neg` (zero and sign) -/

namespace Cond

theorem e_res {n : Nat} (v : BitVec n) (cf af of : Bool) :
    CondCode.interp .z (Flags.res v cf af of) = (v == 0#n) := by
  simp only [CondCode.interp, Flags.res_zf]

theorem ne_res {n : Nat} (v : BitVec n) (cf af of : Bool) :
    CondCode.interp .nz (Flags.res v cf af of) = !(v == 0#n) := by
  simp only [CondCode.interp, Flags.res_zf]

theorem s_res {n : Nat} (v : BitVec n) (cf af of : Bool) :
    CondCode.interp .s (Flags.res v cf af of) = v.msb := by
  simp only [CondCode.interp, Flags.res_sf]

theorem ns_res {n : Nat} (v : BitVec n) (cf af of : Bool) :
    CondCode.interp .ns (Flags.res v cf af of) = !v.msb := by
  simp only [CondCode.interp, Flags.res_sf]

theorem o_dec {w : Width} (a : w.type) (cf : Bool) :
    CondCode.interp .o (Flags.dec a cf) = BitVec.ssubOverflow a 1 := Flags.dec_of a cf

theorem no_dec {w : Width} (a : w.type) (cf : Bool) :
    CondCode.interp .no (Flags.dec a cf) = !(BitVec.ssubOverflow a 1) := by
  simp only [CondCode.interp, Flags.dec_of]

theorem o_inc {w : Width} (a : w.type) (cf : Bool) :
    CondCode.interp .o (Flags.inc a cf) = BitVec.saddOverflow a 1 := Flags.inc_of a cf

theorem no_inc {w : Width} (a : w.type) (cf : Bool) :
    CondCode.interp .no (Flags.inc a cf) = !(BitVec.saddOverflow a 1) := by
  simp only [CondCode.interp, Flags.inc_of]

theorem e_dec {w : Width} (a : w.type) (cf : Bool) :
    CondCode.interp .z (Flags.dec a cf) = (a - 1 == 0#_) := by
  simp only [CondCode.interp, Flags.dec, StatusFlags.from_result, BitVec.zero_eq]

theorem ne_dec {w : Width} (a : w.type) (cf : Bool) :
    CondCode.interp .nz (Flags.dec a cf) = !(a - 1 == 0#_) := by
  simp only [CondCode.interp, Flags.dec, StatusFlags.from_result, BitVec.zero_eq]

theorem e_inc {w : Width} (a : w.type) (cf : Bool) :
    CondCode.interp .z (Flags.inc a cf) = (a + 1 == 0#_) := by
  simp only [CondCode.interp, Flags.inc, StatusFlags.from_result, BitVec.zero_eq]

theorem ne_inc {w : Width} (a : w.type) (cf : Bool) :
    CondCode.interp .nz (Flags.inc a cf) = !(a + 1 == 0#_) := by
  simp only [CondCode.interp, Flags.inc, StatusFlags.from_result, BitVec.zero_eq]

theorem e_neg {w : Width} (b : w.type) :
    CondCode.interp .z (Flags.neg b) = (-b == 0#_) := by
  simp only [CondCode.interp, Flags.neg, StatusFlags.from_result, BitVec.zero_eq]

theorem ne_neg {w : Width} (b : w.type) :
    CondCode.interp .nz (Flags.neg b) = !(-b == 0#_) := by
  simp only [CondCode.interp, Flags.neg, StatusFlags.from_result, BitVec.zero_eq]

end Cond

end X86WP
