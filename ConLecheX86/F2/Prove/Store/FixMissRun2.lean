import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Store.FixRun

variable [XHost]

/-- An access at byte `c` behind unit `idx` of a list of 32-bit units. -/
theorem acc_unit {a idx : BitVec 64} {len n c : Nat} (hB : WrOK a (4 * len))
    (h : 4 * idx.toNat + c + n ≤ 4 * len) (hc : c < 2 ^ 32) :
    WrOK (a + idx * 4#64 + BitVec.ofNat 64 c) n := by
  refine hB.within ?_
  have e : a + idx * 4#64 + BitVec.ofNat 64 c - a = idx * 4#64 + BitVec.ofNat 64 c := by
    rw [BitVec.add_assoc]; exact X86WP.bv_add_sub_cancel_left _ _
  rw [e]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The same at the unit's first byte. -/
theorem acc_unit0 {a idx : BitVec 64} {len n : Nat} (hB : WrOK a (4 * len))
    (h : 4 * idx.toNat + n ≤ 4 * len) : WrOK (a + idx * 4#64) n := by
  have := acc_unit (c := 0) hB (by omega) (by decide)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- The same for a list that may be read alone. -/
theorem rd_unit {a idx : BitVec 64} {len n c : Nat} (hB : RdOK a (4 * len))
    (h : 4 * idx.toNat + c + n ≤ 4 * len) (hc : c < 2 ^ 32) :
    RdOK (a + idx * 4#64 + BitVec.ofNat 64 c) n := by
  refine hB.within ?_
  have e : a + idx * 4#64 + BitVec.ofNat 64 c - a = idx * 4#64 + BitVec.ofNat 64 c := by
    rw [BitVec.add_assoc]; exact X86WP.bv_add_sub_cancel_left _ _
  rw [e]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem rd_unit0 {a idx : BitVec 64} {len n : Nat} (hB : RdOK a (4 * len))
    (h : 4 * idx.toNat + n ≤ 4 * len) : RdOK (a + idx * 4#64) n := by
  have := rd_unit (c := 0) hB (by omega) (by decide)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **From unit `idx` on writable**: so from every later unit on. -/
theorem free_later {a i j : BitVec 64} {len : Nat} (h : WrOK (a + i * 4#64) (4 * (len - i.toNat))) (hij : i.toNat ≤ j.toNat) (hj : j.toNat ≤ len) (hl : len ≤ 2 ^ 32) :
    WrOK (a + j * 4#64) (4 * (len - j.toNat)) := by
  refine h.within ?_
  have e : a + j * 4#64 - (a + i * 4#64) = BitVec.ofNat 64 (4 * (j.toNat - i.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    have := a.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The tag byte of the node at unit `idx`. -/
theorem rd_tagU {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hb : idx.toNat < us.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64) .W8 ((us.getD idx.toNat 0#32).setWidth 8) :=
  MemRd.of_words32_ix0_lowU rfl rfl h (by decide) hb

omit [XHost] in
/-- Word 1 of the node at unit `idx`. -/
theorem rd_w1U {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hb : idx.toNat + 3 < us.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64 + 8#64) .W64 (u64At us (idx.toNat + 2)) :=
  MemRd.of_words32_ix_u64U (c := 8) rfl rfl rfl rfl h (by omega)

omit [XHost] in
/-- Word 3 of the node at unit `idx`. -/
theorem rd_w3U {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hb : idx.toNat + 7 < us.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64 + 24#64) .W64 (u64At us (idx.toNat + 6)) :=
  MemRd.of_words32_ix_u64U (c := 24) rfl rfl rfl rfl h (by omega)

omit [XHost] in
/-- A 64-bit read whose offset from the list's start is four times a unit number: the word at that unit, no quotient in
its index. -/
theorem rd_offU {P F : SepProp} {a ea : BitVec 64} {us : List (BitVec 32)} {i : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hk : (ea - a).toNat = 4 * i) (hi : i + 1 < us.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (u64At us i) := by
  have e : 4 * i / 4 = i := Nat.mul_div_cancel_left _ (by decide)
  have r := MemRd.of_words32_in_u64U h hk (by omega) (by omega)
  rwa [e] at r

/-- A read of a run stated before it. -/
theorem wpS_rdU {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    {a : BitVec 64} {w : Width} {v : w.type} (hr : X86WP.MemRd (Satisfies P) a w v)
    (k : X86WP.MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

set_option maxHeartbeats 2000000 in
/-- **A new node's three words, its slot, the count and the top** (from `movl $0, (%r15,%r9,4)`): `r9` is the arena's top
unit, from which on the arena may be written (`hB`), `pb` the place behind it, `r11` the new top, `rdi` the header, `rsi` word 1, `rax` the slot's offset. -/
theorem wpS_fixPut {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {u : MachineData}
    {P F : SepProp} {us : List (BitVec 32)} {ss : List (BitVec 64)} {topv cnt pb : BitVec 64} {j : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec us ∗ (u.regs.rcx.toBitVec ↦₆₄* ss) ∗
      ((u.regs.r14.toBitVec + 72#64) ↦₆₄ topv) ∗ ((u.regs.r14.toBitVec + 344#64) ↦₆₄ cnt) ∗ F)
    (hB : WrOK (u.regs.r15.toBitVec + u.regs.r9.toBitVec * 4#64) (4 * (us.length - u.regs.r9.toBitVec.toNat))) (hG : WrOK u.regs.rcx.toBitVec (8 * ss.length))
    (hS : WrOK u.regs.r14.toBitVec 4096) (hpb : u.regs.r9.toBitVec + 1#64 &&& 18446744073709551614#64 = pb)
    (hl : us.length ≤ 2 ^ 32) (ht : u.regs.r9.toBitVec.toNat < us.length) (hp : pb.toNat + 6 ≤ us.length)
    (hax : u.regs.rax.toBitVec.toNat = 8 * j) (hj : j < ss.length)
    (k : ∀ st, wpS rest Q E { u with
        regs := { u.regs with
          rdi := .ofBitVec (u.regs.rdi.toBitVec ||| u.regs.r10.toBitVec <<< 32)
          r9 := .ofBitVec pb
          r10 := .ofBitVec (u.regs.r10.toBitVec <<< 32)
          r11 := .ofBitVec (pb <<< 32 ||| u.regs.r10.toBitVec) }
        status := st }
      (Satisfies (X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec
          (((((((us.set u.regs.r9.toBitVec.toNat 0#32).set pb.toNat
            (BitVec.extractLsb' 0 32 (u.regs.rdi.toBitVec ||| u.regs.r10.toBitVec <<< 32))).set (pb.toNat + 1)
            (BitVec.extractLsb' 32 32 (u.regs.rdi.toBitVec ||| u.regs.r10.toBitVec <<< 32))).set (pb.toNat + 2)
            (BitVec.extractLsb' 0 32 u.regs.rsi.toBitVec)).set (pb.toNat + 2 + 1)
            (BitVec.extractLsb' 32 32 u.regs.rsi.toBitVec)).set (pb.toNat + 4) 0#32).set (pb.toNat + 4 + 1) 0#32) ∗
        (u.regs.rcx.toBitVec ↦₆₄* ss.set (u.regs.rax.toBitVec.toNat / 8) (pb <<< 32 ||| u.regs.r10.toBitVec)) ∗
        ((u.regs.r14.toBitVec + 72#64) ↦₆₄ u.regs.r11.toBitVec) ∗
        ((u.regs.r14.toBitVec + 344#64) ↦₆₄ (cnt + 1#64)) ∗ F))) :
    wpS (⸨prog|
      movl $0, (%r15,%r9,4)
      addq $1, %r9
      andq $-2, %r9
      addq $1, 344(%r14)
      movq %r11, 72(%r14)
      movq %r9, %r11
      shlq $32, %r11
      orq %r10, %r11
      movq %r11, (%rcx,%rax)
      shlq $32, %r10
      orq %r10, %rdi
      movq %rdi, 0(%r15,%r9,4)
      movq %rsi, 8(%r15,%r9,4)
      movq $0, 16(%r15,%r9,4)⸩ ++ rest) Q E u (Satisfies P) := by
  refine wpS_conseq (fun _ hm => Satisfies.mono h hm) ?_
  simp only [List.cons_append, List.nil_append]
  have hle : u.regs.r9.toBitVec.toNat ≤ pb.toNat := by
    rw [← hpb, GenChunkMk.and_m2_toNat, BitVec.toNat_add, show (1#64).toNat = 1 from rfl]; omega
  have hB' := free_later hB hle (by omega) hl
  xstep 3
  rw [hpb]
  xstep 11
  exact wpS_conseq (fun _ hm => Satisfies.mono (by xent) hm) (k _)

/-- **Word 3 of a node of four words**, from `rdx`. -/
theorem wpS_fixW3 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {u : MachineData}
    {P F : SepProp} {us : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec us ∗ F)
    (hB : WrOK (u.regs.r15.toBitVec + u.regs.r9.toBitVec * 4#64) (4 * (us.length - u.regs.r9.toBitVec.toNat))) (_hl : us.length ≤ 2 ^ 32)
    (hp : u.regs.r9.toBitVec.toNat + 8 ≤ us.length)
    (k : wpS rest Q E u (Satisfies (X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec
      ((us.set (u.regs.r9.toBitVec.toNat + 6) (BitVec.extractLsb' 0 32 u.regs.rdx.toBitVec)).set
        (u.regs.r9.toBitVec.toNat + 6 + 1) (BitVec.extractLsb' 32 32 u.regs.rdx.toBitVec)) ∗ F))) :
    wpS (⸨prog|
      movq %rdx, 24(%r15,%r9,4)⸩ ++ rest) Q E u (Satisfies P) := by
  refine wpS_conseq (fun _ hm => Satisfies.mono h hm) ?_
  simp only [List.cons_append, List.nil_append]
  xstep 1
  exact wpS_conseq (fun _ hm => Satisfies.mono (by xent) hm) k

/-- **Word 3 of a node of four words**, zero. -/
theorem wpS_fixW3z {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {u : MachineData}
    {P F : SepProp} {us : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec us ∗ F)
    (hB : WrOK (u.regs.r15.toBitVec + u.regs.r9.toBitVec * 4#64) (4 * (us.length - u.regs.r9.toBitVec.toNat))) (_hl : us.length ≤ 2 ^ 32)
    (hp : u.regs.r9.toBitVec.toNat + 8 ≤ us.length)
    (k : wpS rest Q E u (Satisfies (X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec
      ((us.set (u.regs.r9.toBitVec.toNat + 6) 0#32).set (u.regs.r9.toBitVec.toNat + 6 + 1) 0#32) ∗ F))) :
    wpS (⸨prog|
      movq $0, 24(%r15,%r9,4)⸩ ++ rest) Q E u (Satisfies P) := by
  refine wpS_conseq (fun _ hm => Satisfies.mono h hm) ?_
  simp only [List.cons_append, List.nil_append]
  xstep 1
  exact wpS_conseq (fun _ hm => Satisfies.mono (by xent) hm) k

end ConLecheX86.F2.Prove.Store.FixRun
