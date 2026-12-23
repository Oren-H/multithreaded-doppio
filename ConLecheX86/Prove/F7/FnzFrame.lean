import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.Env.View
import X86WP.Heap.Field

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.FnzFrame

/-! ## 1. The five-word stack frame -/

/-- `(r - 40).toNat` is `r.toNat - 40` (the analogue of `FormerSortLoop.sub24_toNat`). -/
theorem sub40_toNat {r : BitVec 64} (h : 40 ≤ r.toNat) : (r - 40#64).toNat = r.toNat - 40 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- **The stack area at a frame of five words** (`[r - 40, r)`, `r` the entry's `rsp`): the analogue of
`KFacts.frame3`, right-nested in the same way, lowest address first. -/
theorem frame40 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  have e40 : (r - 40#64).toNat = r.toNat - 40 := sub40_toNat (by omega)
  have a1 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by bv_omega
  have a2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have a3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have a4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have s1 : memRegion (r - 40#64) 40 = memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 32 := by
    rw [← a1]; exact memRegion_split _ 8 32 (by decide)
  have s2 : memRegion (r - 32#64) 32 = memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 24 := by
    rw [← a2]; exact memRegion_split _ 8 24 (by decide)
  have s3 : memRegion (r - 24#64) 24 = memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 16 := by
    rw [← a3]; exact memRegion_split _ 8 16 (by decide)
  have s4 : memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
    rw [← a4]; exact memRegion_split _ 8 8 (by decide)
  rw [memRegion_split_below (n := 40) h, s1, s2, s3, s4,
    show r.toNat - 40 - lo.toNat = (r - 40#64).toNat - lo.toNat from by rw [e40]]
  simp only [sepConj_assoc]

/-- The return cell and the frame of `former_never_zero` below it (`t` the entry): the four saved registers
and the 8 bytes of padding at the bottom. -/
def FrameCells (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (t.regs.rsp.toBitVec - 40#64) 8

/-- The same frame relative to the body's stack pointer `b` (`b = t.rsp - 40`). -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion b 8

/-- The two shapes of the frame are the same assertion (the analogue of `FormerSortLoop.frame_rel`). -/
theorem frame_rel40 {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 40#64) :
    FrameCells ra t = FrameS ra t b := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by bv_omega
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by bv_omega
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by bv_omega
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by bv_omega
  have e5 : b + 40#64 - 40#64 = b := by bv_omega
  simp only [FrameCells, FrameS, hb, e1, e2, e3, e4, e5]

/-- The entry's stack pointer from the body's (the analogue of `FormerSortLoop.t_of_s`). -/
theorem t_of_s40 {s t : BitVec 64} (h : s = t - 40#64) : t = s + 40#64 := by
  rw [h]; bv_omega

/-- **The memory at the return** (the analogue of `FormerSortLoop.ret_mem`): the return cell, the four saved
words and the 8 bytes of padding given back to the stack area, the post's parts `A B C`, the caller's frame. -/
theorem ret_mem40 {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C R : SepProp}
    (h40 : lo.toNat + 40 ≤ (b + 40#64).toNat)
    (hm : m ⊨ ((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗
      ((b + 16#64) ↦₆₄ v3) ∗ ((b + 8#64) ↦₆₄ v4) ∗ memRegion b 8 ∗
      memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 40#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 40#64).toNat - lo.toNat)) ∗ R) := by
  rw [frame40 h40]
  have e1 : b + 40#64 - 40#64 = b := by bv_omega
  have e2 : b + 40#64 - 32#64 = b + 8#64 := by bv_omega
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by bv_omega
  have e4 : b + 40#64 - 16#64 = b + 24#64 := by bv_omega
  have e5 : b + 40#64 - 8#64 = b + 32#64 := by bv_omega
  rw [e1, e2, e3, e4, e5]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

/-- A 32-bit load at the start of a word, zero-extended by `movl` into a 64-bit register. -/
theorem lo32_val (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = ConLecheX86.Prove.Store.fld w 0 32 := by
  simp only [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
  omega

/-- A 32-bit load at byte 4 of a word (its high half), zero-extended by `movl`. -/
theorem hi32_val (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = ConLecheX86.Prove.Store.fld w 32 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, ConLecheX86.Prove.Store.fld,
    Nat.shiftRight_eq_div_pow]
  omega

/-- The word offset of the `lps` list of the CREC at word `o` (c1's high half). -/
def lpsOff (ws : List (BitVec 64)) (o : Nat) : Nat := ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0) 32 32

theorem crec_off {base : BitVec 64} {o c : Nat} (h : 8 * o + c < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 c - base).toNat = 8 * o + c := by
  have e : base + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 c - base = BitVec.ofNat 64 (8 * o + c) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    generalize BitVec.ofNat 64 (8 * o + c) = v
    bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

section Crec

variable {ws : List (BitVec 64)} {lim o : Nat} {cvT : CValH} {caps : IndCapsH}

theorem crec_type (h : CRecOK ws lim o (.indInfo cvT caps)) {i : Nat} (hi : i = o + 2) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD i 0#64))).toNat = cvT.type := by
  subst hi
  obtain ⟨-, -, -, hty, -⟩ := h
  rw [lo32_val]
  exact hty

/-- **`movl 12(%rbx), %edi`**: word `o + 1`'s high half is the word offset of the `lps` list. -/
theorem crec_lps_off (_h : CRecOK ws lim o (.indInfo cvT caps)) {i : Nat} (hi : i = o + 1) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD i 0#64 >>> 32))).toNat = lpsOff ws o := by
  subst hi
  rw [hi32_val]
  rfl

theorem crec_lps_list (h : CRecOK ws lim o (.indInfo cvT caps)) : ListAt ws lim (lpsOff ws o) cvT.lps := by
  obtain ⟨-, -, hl, -, -⟩ := h
  exact hl

/-- **`movl 24(%rbx), %esi`**: word `o + 3`'s low half is `caps.nparams`. -/
theorem crec_nparams (h : CRecOK ws lim o (.indInfo cvT caps)) {i : Nat} (hi : i = o + 3) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD i 0#64))).toNat = caps.nparams := by
  subst hi
  obtain ⟨-, -, -, -, hk⟩ := h
  obtain ⟨-, -, -, -, hnp, -, -, -⟩ := hk
  rw [lo32_val]
  exact hnp

/-- **`movl 28(%rbx), %eax`**: word `o + 3`'s high half is `caps.nIdx`. -/
theorem crec_nidx (h : CRecOK ws lim o (.indInfo cvT caps)) {i : Nat} (hi : i = o + 3) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD i 0#64 >>> 32))).toNat = caps.nIdx := by
  subst hi
  obtain ⟨-, -, -, -, hk⟩ := h
  obtain ⟨-, -, -, -, -, hni, -, -⟩ := hk
  rw [hi32_val]
  exact hni

end Crec

section Nz

variable {ws : List (BitVec 64)} {lim o : Nat} {cvT : CValH} {caps : IndCapsH}

end Nz

/-- **`u32W` (KWalk) and `u32At` are the same arithmetic written two ways**: cell `i + 1` of the counted
list at word `q0` is u32 cell `2 q0 + 1 + i` of the area. -/
theorem u32W_eq_u32At (ws : List (BitVec 64)) (q0 i : Nat) :
    u32W ws (2 * q0 + 1 + i) = u32At ws q0 (i + 1) := by
  have h1 : (2 * q0 + 1 + i) / 2 = q0 + (i + 1) / 2 := by omega
  have h2 : (2 * q0 + 1 + i) % 2 = (i + 1) % 2 := by omega
  unfold u32W u32At ConLecheX86.Prove.Store.fld
  rw [h1, h2]
  rfl

/-- **The address of the first handle**: `base + 8 q0 + 4` is where `KLoc.env base (2 q0 + 1)` says (a `.env`
place does not use `B`). -/
theorem lps_addr (base : BitVec 64) (q0 : Nat) (B : BitVec 64) :
    base + BitVec.ofNat 64 (8 * q0) + 4#64 = (KLoc.env base (2 * q0 + 1)).addr B := by
  have e : (4 : Nat) * (2 * q0 + 1) = 8 * q0 + 4 := by omega
  show _ = base + BitVec.ofNat 64 (4 * (2 * q0 + 1))
  rw [e, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The same for the address the code actually builds (`leaq (%rbp,%rdi,8), %rdi; addq $4, %rdi`, with `q0` in
`rdi`). -/
theorem lps_addr_reg {base r : BitVec 64} {q0 : Nat} (hr : r.toNat = q0) (B : BitVec 64) :
    base + r * 8#64 + 4#64 = (KLoc.env base (2 * q0 + 1)).addr B := by
  have e : r * 8#64 = BitVec.ofNat 64 (8 * q0) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
    omega
  rw [e, lps_addr]

/-- **`movl (%rdi), %r8d`**: the u32 count at word `q0` is the list's length. -/
theorem lps_count {ws : List (BitVec 64)} {lim q0 : Nat} {L : List Handle} (hL : ListAt ws lim q0 L) {i : Nat}
    (hi : i = q0) : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD i 0#64))).toNat = L.length := by
  have h0 : ConLecheX86.Prove.Store.fld (ws.getD q0 0) 0 32 = L.length := hL.2.1
  rw [hi, lo32_val]
  exact h0

end ConLecheX86.Prove.F7.FnzFrame
