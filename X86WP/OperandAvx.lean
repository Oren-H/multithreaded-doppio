module

public import X86WP.Operand
public import X86WP.Attr

open Kraken.X64

@[expose] public section

set_option linter.unusedSimpArgs false

open Std Std.ExtHashMap
open Kraken.Stack (Owned)

namespace X86WP

/-! ## Vector-register state forms -/

/-- The state after a legacy SSE write of `x` to the low bits of the vector register `d`: every other bit
of `d` kept. -/
abbrev setLow (s : MachineData) (d : RegMm) {n : Nat} (x : BitVec n) : MachineData :=
  { s with zmms := s.zmms.set512 d ((s.zmms.get512 d).replaceLow x) }

/-- The state after a VEX write of `x` to the vector register `d`: every bit of `d` above `x` cleared. -/
abbrev setVex (s : MachineData) (d : RegMm) {n : Nat} (x : BitVec n) : MachineData :=
  { s with zmms := s.zmms.set512 d (x.setWidth 512) }

attribute [xnorm] RegZmms.get512 RegZmms.set512 setLow setVex

theorem take_eq_setWidth {w : Nat} (x : BitVec w) (n : Nat) : x.take n = x.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]

/-- Reading back the low part of a legacy write gives the written value. -/
@[xnorm] theorem setWidth_replaceLow {w n : Nat} (x : BitVec w) (v : BitVec n) (h : n ≤ w) :
    (x.replaceLow v).setWidth n = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i < w := by omega
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, this, decide_true, Bool.true_and]
  show (x.drop n ++ v).getLsbD i = _
  rw [BitVec.getLsbD_append]; simp [hi]

/-- The low part of a narrower part. -/
@[xnorm] theorem setWidth_setWidth_le {w m n : Nat} (x : BitVec w) (h : n ≤ m) :
    (x.setWidth m).setWidth n = x.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]

theorem replaceLow_replaceLow {w n : Nat} (x : BitVec w) (v v' : BitVec n) (h : n ≤ w) :
    (x.replaceLow v).replaceLow v' = x.replaceLow v' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  show (((x.replaceLow v).drop n) ++ v').getLsbD i = ((x.drop n) ++ v').getLsbD i
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
  split
  · rfl
  · simp only [BitVec.drop, BitVec.getLsbD_extractLsb', BitVec.replaceLow, BitVec.getLsbD_setWidth]
    show _ = _
    have h1 : i - n < w - n := by omega
    simp only [h1, decide_true, Bool.true_and]
    have h2 : n + (i - n) < w := by omega
    simp only [h2, decide_true, Bool.true_and]
    show ((x.drop n) ++ v).getLsbD (n + (i - n)) = x.getLsbD (n + (i - n))
    rw [BitVec.getLsbD_append]
    simp only [show ¬ (n + (i - n) < n) by omega, ite_false, BitVec.drop, BitVec.getLsbD_extractLsb',
      Nat.add_sub_cancel_left]
    simp [h1]

@[xnorm] theorem setWidth128_replaceLow (x : BitVec AvxWidth.W512.bits) (v : BitVec 128) :
    (x.replaceLow v).setWidth 128 = v := setWidth_replaceLow x v (by decide)

@[xnorm] theorem setWidth8_replaceLow128 (x : BitVec AvxWidth.W512.bits) (v : BitVec 128) :
    (x.replaceLow v).setWidth 8 = v.setWidth 8 := by
  rw [← setWidth_setWidth_le (x.replaceLow v) (show 8 ≤ 128 by decide), setWidth128_replaceLow]

@[xnorm] theorem replaceLow128_replaceLow (x : BitVec AvxWidth.W512.bits) (v v' : BitVec 128) :
    (x.replaceLow v).replaceLow v' = x.replaceLow v' := replaceLow_replaceLow x v v' (by decide)

@[xnorm] theorem setWidth128_setWidth512_128 (v : BitVec 128) : (v.setWidth 512).setWidth 128 = v := by
  rw [setWidth_setWidth_le _ (by decide)]; exact BitVec.setWidth_eq v

@[xnorm] theorem setWidth256_setWidth512_256 (v : BitVec 256) : (v.setWidth 512).setWidth 256 = v := by
  rw [setWidth_setWidth_le _ (by decide)]; exact BitVec.setWidth_eq v

@[xnorm] theorem setWidth128_setWidth512_256 (v : BitVec 256) :
    (v.setWidth 512).setWidth 128 = v.setWidth 128 := setWidth_setWidth_le _ (by decide)

@[xnorm] theorem setWidth256_setWidth512_128 (v : BitVec 128) :
    (v.setWidth 512).setWidth 256 = v.setWidth 256 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by decide))),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by decide)))]

@[xnorm] theorem setWidth8_setWidth512_256 (v : BitVec 256) :
    (v.setWidth 512).setWidth 8 = v.setWidth 8 := setWidth_setWidth_le _ (by decide)

@[xnorm] theorem setWidth8_setWidth512_128 (v : BitVec 128) :
    (v.setWidth 512).setWidth 8 = v.setWidth 8 := setWidth_setWidth_le _ (by decide)

@[xnorm] theorem setWidth128_replaceLow_zmm (x : ZmmValue) (v : BitVec 128) :
    (@BitVec.replaceLow AvxWidth.W512.bits 128 x v).setWidth 128 = v := setWidth128_replaceLow x v

@[xnorm] theorem setWidth8_replaceLow128_zmm (x : ZmmValue) (v : BitVec 128) :
    (@BitVec.replaceLow AvxWidth.W512.bits 128 x v).setWidth 8 = v.setWidth 8 :=
  setWidth8_replaceLow128 x v

@[xnorm] theorem replaceLow128_replaceLow_zmm (x : ZmmValue) (v v' : BitVec 128) :
    (@BitVec.replaceLow AvxWidth.W512.bits 128 (@BitVec.replaceLow AvxWidth.W512.bits 128 x v) v') =
      @BitVec.replaceLow AvxWidth.W512.bits 128 x v' := replaceLow128_replaceLow x v v'

attribute [xnorm] BitVec.xor_self

/-! ## Memory facts at vector widths -/

/-- The `w.bytes` bytes at `a` hold `v`, least significant byte first. -/
abbrev cellA (w : AvxWidth) (a : BitVec 64) (v : w.type) : DataMem → Prop :=
  Eq ((Int.toBytes w.bytes v.toInt).At a)

/-- Every memory admitted by `M` holds `v` in the `w.bytes` bytes at `a` (`MemRd` at a vector width). -/
def MemRdA (M : DataMem → Prop) (a : BitVec 64) (w : AvxWidth) (v : w.type) : Prop :=
  ∀ m, M m → ∃ i, Mem.loadInt m a w.bytes = some i ∧ BitVec.ofInt w.bits i = v

/-- In every memory admitted by `M` the `w.bytes` bytes at `a` are data memory, and storing `v` there
gives a memory admitted by `M'` (`MemWr` at a vector width). -/
def MemWrA (M : DataMem → Prop) (a : BitVec 64) (w : AvxWidth) (v : w.type) (M' : DataMem → Prop) :
    Prop :=
  ∀ m, M m → (Mem.loadInt m a w.bytes).isSome ∧ M' (Mem.storeInt m a w.bytes v.toInt)

@[xside] theorem MemRdA.of_cell {M F : DataMem → Prop} {a : BitVec 64} {w : AvxWidth} {v : w.type}
    (h : ∀ m, M m → (cellA w a v ⋆ F) m) : MemRdA M a w v := fun m hm =>
  ⟨_, Mem.loadInt_sep _ a w.bytes F m (h m hm) (Int.toBytes_length _ _) (by cases w <;> decide),
    BitVec.ofInt_ofBytes_toBytes w.bits w.bytes (by cases w <;> rfl) v⟩

@[xside] theorem MemWrA.of_owned {M F : DataMem → Prop} {a : BitVec 64} {w : AvxWidth} {v : w.type}
    (h : ∀ m, M m → (Owned w.bytes a ⋆ F) m) : MemWrA M a w v (cellA w a v ⋆ F) :=
  fun m hm => by
    obtain ⟨bs, hbs, hsep⟩ := Kraken.Stack.Owned.elim (h m hm)
    refine ⟨?_, Mem.storeInt_sep _ _ bs F m ⟨hsep, hbs⟩ v.toInt⟩
    rw [Mem.loadInt_sep bs a w.bytes F m hsep hbs (by cases w <;> decide)]; rfl

@[xside] theorem MemWrA.of_cell {M F : DataMem → Prop} {a : BitVec 64} {w : AvxWidth} {v old : w.type}
    (h : ∀ m, M m → (cellA w a old ⋆ F) m) : MemWrA M a w v (cellA w a v ⋆ F) :=
  MemWrA.of_owned (fun m hm => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) (h m hm))

variable [XHost]

/-! ## Vector operand facts -/

/-- Reading the vector operand `o` (address size `asz`, alignment check `align` as the semantics asks) in
`s`, with memory satisfying `M`, gives `v` and leaves the state as it is, at every instruction position. -/
def AvxRdM (asz : Width) {w : AvxWidth} (s : MachineData) (M : DataMem → Prop) (o : AvxRegOrMem w)
    (align : Bool) (v : w.type) : Prop :=
  ∀ m, M m → ∀ (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) (post : MachineState → Prop),
    (ret v { s with dmem := m }).AllC post →
    (@AvxRegOrMem.interp w _ ⟨asz⟩ o { s with dmem := m } p ret align).AllC post

/-- A legacy SSE write (`MachineData.setAvxLegacy`, alignment check `align`) of `v` to `d` in `s`, with
memory satisfying `M`, gives `s'` with memory satisfying `M'`, at every instruction position. -/
def AvxWrM (asz : Width) {w : AvxWidth} (s : MachineData) (M : DataMem → Prop) (d : AvxDst w)
    (align : Bool) (v : w.type) (s' : MachineData) (M' : DataMem → Prop) : Prop :=
  ∀ m, M m → ∀ (p : Std.Rco Int64) (ret : MachineData → Effects) (post : MachineState → Prop),
    (∀ m', M' m' → (ret { s' with dmem := m' }).AllC post) →
    (@MachineData.setAvxLegacy w _ ⟨asz⟩ { s with dmem := m } d v p ret align).AllC post

/-- A VEX write (`MachineData.setAvx`, alignment check `align`) of `v` to `d` in `s`, with memory
satisfying `M`, gives `s'` with memory satisfying `M'`, at every instruction position. -/
def AvxVexWrM (asz : Width) {w : AvxWidth} (s : MachineData) (M : DataMem → Prop) (d : AvxDst w)
    (align : Bool) (v : w.type) (s' : MachineData) (M' : DataMem → Prop) : Prop :=
  ∀ m, M m → ∀ (p : Std.Rco Int64) (ret : MachineData → Effects) (post : MachineState → Prop),
    (∀ m', M' m' → (ret { s' with dmem := m' }).AllC post) →
    (@MachineData.setAvx w _ ⟨asz⟩ { s with dmem := m } d v p ret align).AllC post

namespace AvxRdM

@[xside] theorem xmm {asz : Width} {s : MachineData} {M : DataMem → Prop} {r : RegMm} {align : Bool} :
    AvxRdM asz s M (.avx (.xmm r)) align ((s.zmms.get512 r).setWidth 128) := by
  intro m _ p ret post hk
  simp only [AvxRegOrMem.interp, RegZmms.get, AvxReg.base, AvxWidth.bits, take_eq_setWidth]
  exact hk

@[xside] theorem ymm {asz : Width} {s : MachineData} {M : DataMem → Prop} {r : RegMm} {align : Bool} :
    AvxRdM asz s M (.avx (.ymm r)) align ((s.zmms.get512 r).setWidth 256) := by
  intro m _ p ret post hk
  simp only [AvxRegOrMem.interp, RegZmms.get, AvxReg.base, AvxWidth.bits, take_eq_setWidth]
  exact hk

/-- A memory read at the effective address `ea`; with the alignment check, `ea` is a multiple of the
operand's size. -/
@[xside] theorem mem {w : AvxWidth} {s : MachineData} {M : DataMem → Prop} {a : AddrExpr} {ea : BitVec 64}
    {align : Bool} {v : w.type} (ha : AddrEq s.regs a ea)
    (hal : align = true → ea.toNat % w.bytes = 0) (hM : MemRdA M ea w v) (hr : RdOK ea w.bytes) :
    AvxRdM .W64 s M (.mem a) align v := by
  intro m hm p ret post hk
  simp only [AvxRegOrMem.interp]
  have hea : (@AddrExpr.interp _ ⟨.W64⟩ a ({ s with dmem := m } : MachineData).regs p).zeroExtend 64
      = ea := ha p
  rw [hea]
  obtain ⟨i, hi, hv⟩ := hM m hm
  have hok : (align && !isAligned w.bytes ea) = false := by
    cases align with
    | false => rfl
    | true => simp [isAligned, hal rfl]
  simp only [MachineData.loadAvx, hok, Bool.false_eq_true, ite_false]
  refine Kraken.Effects.AllC_require_read (AvxWidth.bytes_lt _) hr ?_
  simp only [hi]
  rw [hv]; exact hk

/-- A memory read without the alignment check (VEX, `movups`/`movdqu`): no alignment premise. -/
@[xside] theorem mem_unaligned {w : AvxWidth} {s : MachineData} {M : DataMem → Prop} {a : AddrExpr}
    {ea : BitVec 64} {v : w.type} (ha : AddrEq s.regs a ea) (hM : MemRdA M ea w v) (hr : RdOK ea w.bytes) :
    AvxRdM .W64 s M (.mem a) false v :=
  mem ha (fun h => absurd h Bool.false_ne_true) hM hr

end AvxRdM

namespace AvxWrM

@[xside] theorem xmm {asz : Width} {s : MachineData} {M : DataMem → Prop} {d : RegMm} {align : Bool}
    {v : BitVec 128} : AvxWrM asz s M (.avx (.xmm d)) align v (setLow s d v) M := by
  intro m hm p ret post hk
  simp only [MachineData.setAvxLegacy, MachineData.setAvxLegacyReg, RegZmms.setLegacy]
  exact hk m hm

/-- A memory write at the effective address `ea`; with the alignment check, `ea` is a multiple of the
operand's size. -/
@[xside] theorem mem {w : AvxWidth} {s : MachineData} {M M' : DataMem → Prop} {a : AddrExpr} {ea : BitVec 64}
    {align : Bool} {v : w.type} (ha : AddrEq s.regs a ea)
    (hal : align = true → ea.toNat % w.bytes = 0) (hM : MemWrA M ea w v M') (hw : WrOK ea w.bytes) :
    AvxWrM .W64 s M (.mem a) align v s M' := by
  intro m hm p ret post hk
  simp only [MachineData.setAvxLegacy]
  have hea : (@AddrExpr.interp _ ⟨.W64⟩ a ({ s with dmem := m } : MachineData).regs p).zeroExtend 64
      = ea := ha p
  rw [hea]
  obtain ⟨hsome, hM'⟩ := hM m hm
  have hok : (align && !isAligned w.bytes ea) = false := by
    cases align with
    | false => rfl
    | true => simp [isAligned, hal rfl]
  simp only [MachineData.storeAvx, hok, Bool.false_eq_true, ite_false]
  refine Kraken.Effects.AllC_require_write (AvxWidth.bytes_lt _) hw ?_
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  simp only [hi]
  exact hk _ hM'

/-- A memory write without the alignment check: no alignment premise. -/
@[xside] theorem mem_unaligned {w : AvxWidth} {s : MachineData} {M M' : DataMem → Prop} {a : AddrExpr}
    {ea : BitVec 64} {v : w.type} (ha : AddrEq s.regs a ea) (hM : MemWrA M ea w v M') (hw : WrOK ea w.bytes) :
    AvxWrM .W64 s M (.mem a) false v s M' :=
  mem ha (fun h => absurd h Bool.false_ne_true) hM hw

end AvxWrM

namespace AvxVexWrM

@[xside] theorem xmm {asz : Width} {s : MachineData} {M : DataMem → Prop} {d : RegMm} {align : Bool}
    {v : BitVec 128} : AvxVexWrM asz s M (.avx (.xmm d)) align v (setVex s d v) M := by
  intro m hm p ret post hk
  simp only [MachineData.setAvx, MachineData.setAvxReg, RegZmms.set]
  exact hk m hm

@[xside] theorem ymm {asz : Width} {s : MachineData} {M : DataMem → Prop} {d : RegMm} {align : Bool}
    {v : BitVec 256} : AvxVexWrM asz s M (.avx (.ymm d)) align v (setVex s d v) M := by
  intro m hm p ret post hk
  simp only [MachineData.setAvx, MachineData.setAvxReg, RegZmms.set]
  exact hk m hm

/-- A memory write at the effective address `ea`. -/
@[xside] theorem mem {w : AvxWidth} {s : MachineData} {M M' : DataMem → Prop} {a : AddrExpr} {ea : BitVec 64}
    {align : Bool} {v : w.type} (ha : AddrEq s.regs a ea)
    (hal : align = true → ea.toNat % w.bytes = 0) (hM : MemWrA M ea w v M') (hw : WrOK ea w.bytes) :
    AvxVexWrM .W64 s M (.mem a) align v s M' := by
  intro m hm p ret post hk
  simp only [MachineData.setAvx]
  have hea : (@AddrExpr.interp _ ⟨.W64⟩ a ({ s with dmem := m } : MachineData).regs p).zeroExtend 64
      = ea := ha p
  rw [hea]
  obtain ⟨hsome, hM'⟩ := hM m hm
  have hok : (align && !isAligned w.bytes ea) = false := by
    cases align with
    | false => rfl
    | true => simp [isAligned, hal rfl]
  simp only [MachineData.storeAvx, hok, Bool.false_eq_true, ite_false]
  refine Kraken.Effects.AllC_require_write (AvxWidth.bytes_lt _) hw ?_
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  simp only [hi]
  exact hk _ hM'

/-- A memory write without the alignment check: no alignment premise. -/
@[xside] theorem mem_unaligned {w : AvxWidth} {s : MachineData} {M M' : DataMem → Prop} {a : AddrExpr}
    {ea : BitVec 64} {v : w.type} (ha : AddrEq s.regs a ea) (hM : MemWrA M ea w v M') (hw : WrOK ea w.bytes) :
    AvxVexWrM .W64 s M (.mem a) false v s M' :=
  mem ha (fun h => absurd h Bool.false_ne_true) hM hw

end AvxVexWrM

end X86WP
