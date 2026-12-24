import ConLecheX86.Prove.F1.PvNamesEq

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PvAlls

open ConLecheX86.Prove.F1

def b0 : Program := ⸨prog|
pv_alls:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movq %rcx, %r13⸩

def b1 : Program := ⸨prog|
pv_alls__loop:
  testq %rbp, %rbp
  jz pv_alls__ret
  lea 8(%rbx), %rax
  movq (%rax), %rdi
  movq 8(%rax), %rsi
  movq 16(%r13), %rdx
  movq 24(%r13), %rcx
  call pv_names_eq
  testl %eax, %eax
  jz cl_reject
  addq %r12, %rbx
  subq $1, %rbp
  jmp pv_alls__loop⸩

def b2 : Program := ⸨prog|
pv_alls__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  ret⸩

def code : Program := b0 ++ b1 ++ b2

/-- The ghost values of a call: LREC (address, its 12 words), INDBUF (base, words), the word offset `ob` of the
first block of the group, their number `m` and stride `zw` in words (20 TYPE, 15 REC), LISTBUF (base, words), the
word offsets `ols` of the blocks' `all` lists in LISTBUF, and the TYPE blocks (offset `o`, number `n`) whose names
the lists are compared with. -/
structure Args where
  lr : BitVec 64
  LR : List (BitVec 64)
  ib : BitVec 64
  IW : List (BitVec 64)
  ob : Nat
  m : Nat
  zw : Nat
  lb : BitVec 64
  LW : List (BitVec 64)
  ols : List Nat
  o : Nat
  n : Nat

/-- What the caller gives: `rdi` the first block, `rsi` their number, `rdx` the stride in bytes, `rcx` LREC, whose
words `LR_F0`, `LR_F1` (words 2, 3) are the TYPE blocks and their number; each block's `all` field (words 1, 2:
pointer and count) is a list of LISTBUF at word offset `ols[i]`. -/
def ArgsOK (x : Args) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = x.ib + BitVec.ofNat 64 (8 * x.ob) ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.m ∧
  s.regs.rdx.toBitVec = BitVec.ofNat 64 (8 * x.zw) ∧ s.regs.rcx.toBitVec = x.lr ∧
  x.LR.length = 12 ∧ x.LR.getD 2 0#64 = x.ib + BitVec.ofNat 64 (8 * x.o) ∧
  x.LR.getD 3 0#64 = BitVec.ofNat 64 x.n ∧
  3 ≤ x.zw ∧ x.ob + x.zw * x.m ≤ x.IW.length ∧ x.o + 20 * x.n ≤ x.IW.length ∧
  8 * x.IW.length < 2 ^ 64 ∧ 8 * x.LW.length < 2 ^ 64 ∧ x.ols.length = x.m ∧
  ∀ i, i < x.m → x.IW.getD (x.ob + x.zw * i + 1) 0#64 = x.lb + BitVec.ofNat 64 (8 * x.ols.getD i 0) ∧
    x.ols.getD i 0 + wn x.IW (x.ob + x.zw * i + 2) ≤ x.LW.length

/-- On a return: every block's list is the type names. -/
def AllsOK (x : Args) : Prop :=
  ∀ i, i < x.m → wn x.IW (x.ob + x.zw * i + 2) = x.n ∧
    ∀ j, j < x.n → x.LW.getD (x.ols.getD i 0 + j) 0#64 = x.IW.getD (x.o + 20 * j + 10) 0#64

variable [XHost]

def pvAllsC : Contract Args where
  pre x _ := (x.lr ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (x.lb ↦₆₄* x.LW)
  args x t := ArgsOK x t
  acc x _ := X86WP.RdOK x.lr (8 * x.LR.length) ∧ X86WP.RdOK x.ib (8 * x.IW.length) ∧
    X86WP.RdOK x.lb (8 * x.LW.length)
  post x _ _ := (x.lr ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (x.lb ↦₆₄* x.LW)
  res x _ _ := AllsOK x
  ends _ t a s := GiveUpAt t a s

/-- The stack reservation: four pushes and one 8-byte slot (40 bytes), then the call's return address (8 bytes);
the callee is a leaf (0). -/
abbrev D : Nat := 48

inductive Cut | entry | loop

/-- The static facts of the arguments (what `ArgsOK` says besides the registers). -/
def Stat (x : Args) : Prop :=
  x.LR.length = 12 ∧ x.LR.getD 2 0#64 = x.ib + BitVec.ofNat 64 (8 * x.o) ∧
  x.LR.getD 3 0#64 = BitVec.ofNat 64 x.n ∧
  3 ≤ x.zw ∧ x.ob + x.zw * x.m ≤ x.IW.length ∧ x.o + 20 * x.n ≤ x.IW.length ∧
  8 * x.IW.length < 2 ^ 64 ∧ 8 * x.LW.length < 2 ^ 64 ∧ x.ols.length = x.m ∧
  ∀ i, i < x.m → x.IW.getD (x.ob + x.zw * i + 1) 0#64 = x.lb + BitVec.ofNat 64 (8 * x.ols.getD i 0) ∧
    x.ols.getD i 0 + wn x.IW (x.ob + x.zw * i + 2) ≤ x.LW.length

/-- Block `i`'s list is the type names. -/
def BlockOK (x : Args) (i : Nat) : Prop :=
  wn x.IW (x.ob + x.zw * i + 2) = x.n ∧
    ∀ j, j < x.n → x.LW.getD (x.ols.getD i 0 + j) 0#64 = x.IW.getD (x.o + 20 * j + 10) 0#64

/-- At the loop head (`rsp` = the entry's `rsp - 40`): `i` blocks done. -/
def LoopRegs (x : Args) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  X86WP.RdOK (s.regs.rsp.toBitVec - 8#64) 56 ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 56 ∧
  Stat x ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 (8 * x.zw) ∧ s.regs.r13.toBitVec = x.lr ∧
  X86WP.RdOK s.regs.r13.toBitVec 96 ∧ X86WP.RdOK x.ib (8 * x.IW.length) ∧ X86WP.RdOK x.lb (8 * x.LW.length) ∧
  ∃ i, i ≤ x.m ∧ s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.ob + x.zw * i)) ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 (x.m - i) ∧
    X86WP.RdOK s.regs.rbx.toBitVec (8 * (x.IW.length - (x.ob + x.zw * i))) ∧
    ∀ j, j < i → BlockOK x j

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pv_alls" | .loop => "pv_alls__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pvAllsC.args x s ∧ pvAllsC.acc x s ∧ StackAt 48 s.regs.rsp.toBitVec
    | .loop => fun s => LoopRegs x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ (pvAllsC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (((x.lr ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (x.lb ↦₆₄* x.LW)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .loop => fun s => s.regs.rbp.toBitVec.toNat

omit [XHost] in
/-- The function's grant of 48 bytes below its entry `rsp` (`r + 40`, `r` the loop's `rsp`), as the frame holds it:
the call's return slot, the alignment slot, the four pushed words. -/
theorem grant_frame (r : BitVec 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 D) D =
      memRegion (r - 8#64) 8 ∗ (memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion (r + 16#64) 8 ∗
        (memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8)))) := by
  have e0 : r + 40#64 - BitVec.ofNat 64 D = r - 8#64 := by simp only [D]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  calc memRegion (r + 40#64 - BitVec.ofNat 64 D) D
      = memRegion (r - 8#64) (8 + 40) := by rw [e0]
    _ = memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 + BitVec.ofNat 64 8) (8 + 32) :=
        memRegion_split _ 8 40 (by decide)
    _ = memRegion (r - 8#64) 8 ∗ memRegion r (8 + 32) := by
        rw [show r - 8#64 + BitVec.ofNat 64 8 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    _ = memRegion (r - 8#64) 8 ∗ (memRegion r 8 ∗ memRegion (r + 8#64) (8 + 24)) := by
        rw [memRegion_split r 8 32 (by decide)]
    _ = memRegion (r - 8#64) 8 ∗ (memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
          memRegion (r + 16#64) (8 + 16))) := by
        rw [memRegion_split (r + 8#64) 8 24 (by decide), show r + 8#64 + BitVec.ofNat 64 8 = r + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    _ = memRegion (r - 8#64) 8 ∗ (memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion (r + 16#64) 8 ∗
          memRegion (r + 24#64) (8 + 8)))) := by
        rw [memRegion_split (r + 16#64) 8 16 (by decide), show r + 16#64 + BitVec.ofNat 64 8 = r + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    _ = _ := by
        rw [memRegion_split (r + 24#64) 8 8 (by decide), show r + 24#64 + BitVec.ofNat 64 8 = r + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- A return of `pv_alls`: what the contract's outcome asks, from the frame as the epilogue leaves it (`r` the
loop's `rsp`). -/
theorem alls_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {r : BitVec 64}
    (hr : t.regs.rsp.toBitVec = r + 40#64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : AllsOK x)
    (hm : st.dmem ⊨ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
        (((x.lr ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* x.IW) ∗ (x.lb ↦₆₄* x.LW)) ∗ R)) :
    pvAllsC.Outcome D x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres⟩
  rw [hr, grant_frame r]
  simp only [pvAllsC]
  xsep hm

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pvAllsC.Outcome D x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hdx, hcx, hst⟩, ⟨har, hai, hab⟩, hsr, hsw⟩ := hpre
  obtain ⟨hLR, hL2, hL3, hzw, hobm, hon, hI64, hL64, hols, hblk⟩ := hst
  xrun hk
  xcut .loop
  · refine ⟨by show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      by show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept,
      hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
      hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
      ⟨hLR, hL2, hL3, hzw, hobm, hon, hI64, hL64, hols, hblk⟩, hdx, hcx,
      by show X86WP.RdOK s.regs.rcx.toBitVec 96; rw [hcx]; rw [hLR] at har; exact har,
      hai, hab, 0, Nat.zero_le _, by simpa using hdi, by simpa using hsi, ?_,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    show X86WP.RdOK s.regs.rdi.toBitVec (8 * (x.IW.length - (x.ob + x.zw * 0)))
    rw [hdi]
    exact hai.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia)
  · obtain ⟨hbx, hbp, h12, h13, -, -⟩ := hsaved
    rw [← hbx, ← hbp, ← h12, ← h13]
    have e : memRegion (s.regs.rsp.toBitVec - 48#64) 16 =
        memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 := by
      rw [(memRegion_split _ 8 8 (by decide) : memRegion (s.regs.rsp.toBitVec - 48#64) 16 = _),
        show s.regs.rsp.toBitVec - 48#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    rw [e] at hm
    simp only [pvAllsC] at hm
    xsep hm
  · show s.regs.rsi.toBitVec.toNat < 2 ^ 64 + 1
    have := s.regs.rsi.toBitVec.isLt
    lia

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hne : PvNamesEq.pvNamesEqC.Meets 0 (Kraken.Labels.label! "pv_names_eq")) :
    (cuts x R ra t).Region (pvAllsC.Outcome D x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, hst, h12, h13, hr13, hai, hab, i, hi, hbx, hbp, hrbx,
    hdone⟩ := hpre
  obtain ⟨hLR, hL2, hL3, hzw, hobm, hon, hI64, hL64, hols, hblk⟩ := hst
  have hzm : x.m ≤ x.zw * x.m := Nat.le_mul_of_pos_left _ (by lia)
  have hm64 : x.m < 2 ^ 64 := by lia
  xrun hk
  ·
    have hnz : (s.regs.rbp.toBitVec == 0#64) = false := by assumption
    rw [hbp] at hnz
    have hlt : i < x.m := by have := bne_zero_of (by lia) hnz; lia
    have hzi : x.zw * (i + 1) ≤ x.zw * x.m := Nat.mul_le_mul_left _ hlt
    have hzi' : x.zw * (i + 1) = x.zw * i + x.zw := Nat.mul_succ _ _
    obtain ⟨hb1, hb2⟩ := hblk i hlt
    have r0 := rd_word (Q := (s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec ∗
        (s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec ∗
          (s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec ∗
            (s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec ∗
              (s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec ∗
                memRegion s.regs.rsp.toBitVec 8 ∗
                  memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
                    (x.lr ↦₆₄* x.LR ∗ x.ib ↦₆₄* x.IW ∗ x.lb ↦₆₄* x.LW) ∗ R)
      (a := x.ib) (ws := x.IW) (by xent) (x.ob + x.zw * i + 1) (by lia)
      (addr := s.regs.rbx.toBitVec + 8#64)
      (by rw [hbx, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add,
        show 8 * (x.ob + x.zw * i) + 8 = 8 * (x.ob + x.zw * i + 1) by lia])
    have r1 := rd_word (Q := (s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec ∗
        (s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec ∗
          (s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec ∗
            (s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec ∗
              (s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec ∗
                memRegion s.regs.rsp.toBitVec 8 ∗
                  memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
                    (x.lr ↦₆₄* x.LR ∗ x.ib ↦₆₄* x.IW ∗ x.lb ↦₆₄* x.LW) ∗ R)
      (a := x.ib) (ws := x.IW) (by xent) (x.ob + x.zw * i + 2) (by lia)
      (addr := s.regs.rbx.toBitVec + 16#64)
      (by rw [hbx, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add,
        show 8 * (x.ob + x.zw * i) + 16 = 8 * (x.ob + x.zw * i + 2) by lia])
    have r2 := rd_word (Q := (s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec ∗
        (s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec ∗
          (s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec ∗
            (s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec ∗
              (s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec ∗
                memRegion s.regs.rsp.toBitVec 8 ∗
                  memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
                    (x.lr ↦₆₄* x.LR ∗ x.ib ↦₆₄* x.IW ∗ x.lb ↦₆₄* x.LW) ∗ R)
      (a := x.lr) (ws := x.LR) (by xent) 2 (by lia)
      (addr := s.regs.r13.toBitVec + 16#64) (by rw [h13])
    have r3 := rd_word (Q := (s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec ∗
        (s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec ∗
          (s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec ∗
            (s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec ∗
              (s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec ∗
                memRegion s.regs.rsp.toBitVec 8 ∗
                  memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
                    (x.lr ↦₆₄* x.LR ∗ x.ib ↦₆₄* x.IW ∗ x.lb ↦₆₄* x.LW) ∗ R)
      (a := x.lr) (ws := x.LR) (by xent) 3 (by lia)
      (addr := s.regs.r13.toBitVec + 24#64) (by rw [h13])
    xrun hk
    xcallHe hne with (⟨x.lb, x.LW, x.ols.getD i 0, wn x.IW (x.ob + x.zw * i + 2), x.ib, x.IW, x.o, x.n⟩ :
      PvNamesEq.Args) (frame := fr)
    case hd => decide
    case hmem =>
      simp only [PvNamesEq.pvNamesEqC]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      show PvNamesEq.ArgsOK _ _
      unfold PvNamesEq.ArgsOK
      refine ⟨hb1, ?_, hL2, hL3, hb2, hon, hL64, hI64⟩
      show x.IW.getD (x.ob + x.zw * i + 2) 0#64 = BitVec.ofNat 64 (x.IW.getD (x.ob + x.zw * i + 2) 0#64).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    case hend => intro _ _ _ h; exact h.elim
    case hacc => exact ⟨hab, hai⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
        hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
    case hret =>
      intro s' hres
      have hz8 : 8 * x.zw < 2 ^ 64 := by lia
      have hr12 : s.regs.r12.toBitVec + s.regs.rbx.toBitVec =
          x.ib + BitVec.ofNat 64 (8 * (x.ob + x.zw * (i + 1))) := by
        rw [h12, hbx, BitVec.add_comm, addr_add,
          show 8 * (x.ob + x.zw * i) + 8 * x.zw = 8 * (x.ob + x.zw * (i + 1)) by lia]
      have hrbp : s.regs.rbp.toBitVec - 1#64 = BitVec.ofNat 64 (x.m - (i + 1)) := by
        rw [hbp, sub_one_ofNat (by lia) (by lia), show x.m - i - 1 = x.m - (i + 1) by lia]
      xrun hk
      ·
        xend
        exact Or.inr ⟨⟨Or.inr (Or.inl rfl), h14, h15, rfl, hkept⟩, any_of (by xent) hm⟩
      ·
        have hnz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
        have hok : BlockOK x i := by
          rcases hres with ⟨-, hne'⟩ | ⟨h0, -⟩
          · exact hne'
          · exfalso
            change s'.regs.rax.toBitVec = 0#64 at h0
            rw [h0] at hnz
            exact absurd hnz (by decide)
        xcut .loop
        · refine ⟨hsp, hal, h14, h15, rfl, hkept, hsr, hsw,
            ⟨hLR, hL2, hL3, hzw, hobm, hon, hI64, hL64, hols, hblk⟩, h12, h13, hr13, hai, hab,
            i + 1, hlt, hr12, hrbp, ?_, ?_⟩
          · show X86WP.RdOK (s.regs.r12.toBitVec + s.regs.rbx.toBitVec) _
            exact hrbx.within (by
              rw [BitVec.add_sub_cancel, h12, ofNat_toNat_lt hz8]; lia)
          · intro j hj
            rcases Nat.lt_or_ge j i with h | h
            · exact hdone j h
            · have e : j = i := by lia
              subst e; exact hok
        · simp only [PvNamesEq.pvNamesEqC] at hm
          xsep hm
        · show (s.regs.rbp.toBitVec - 1#64).toNat < s.regs.rbp.toBitVec.toNat
          rw [hrbp, hbp, ofNat_toNat_lt (by lia), ofNat_toNat_lt (by lia)]
          lia
  ·
    have hz : s.regs.rbp.toBitVec = 0#64 := by assumption
    rw [hbp] at hz
    have hin : i = x.m := by have := eq_zero_of (by lia) hz; lia
    xend
    refine alls_ret hsp (by show s.regs.rsp.toBitVec + 48#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
      ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ hm
    intro j hj
    exact hdone j (by lia)

/-- **`pv_alls` meets its contract** on every host that holds its code and `pv_names_eq`'s, at every placement:
`pv_names_eq` is used only through its contract. -/
theorem pvAlls_meets_code {k : Nat} (hk : XInfixAt code k)
    (hne : PvNamesEq.pvNamesEqC.Meets 0 (Kraken.Labels.label! "pv_names_eq")) :
    pvAllsC.Meets D (Kraken.Labels.label! "pv_alls") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t hne)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.Prove.F1.PvAlls
