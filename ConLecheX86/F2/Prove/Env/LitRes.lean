import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.FldSimp
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.LitRes

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)

namespace ConLecheX86.F2.Prove.Env.LitRes
open_if_ns ConLecheX86.Prove.Env.LitRes
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env ConLecheX86.Prove.Env.LitRes

/-! ## The code -/

/-- `env_lit_res:` -/
def b0 : Program := ⸨prog|
env_lit_res:
  cmpl 8204(%r14), %edi
  je env_lit_res__set
  cmpl 8208(%r14), %edi
  je env_lit_res__set
  cmpl 8212(%r14), %edi
  je env_lit_res__set
  cmpl 8568(%r14), %edi
  je env_lit_res__set
  cmpl 8572(%r14), %edi
  je env_lit_res__set
  cmpl 8576(%r14), %edi
  je env_lit_res__set
  cmpl 8580(%r14), %edi
  je env_lit_res__set
  cmpl 8584(%r14), %edi
  je env_lit_res__set
  cmpl 8588(%r14), %edi
  je env_lit_res__set
  cmpl 8264(%r14), %edi
  je env_lit_res__set
  cmpl 8268(%r14), %edi
  je env_lit_res__set
  cmpl 8272(%r14), %edi
  je env_lit_res__set
  cmpl 8256(%r14), %edi
  je env_lit_res__set
  cmpl 8592(%r14), %edi
  je env_lit_res__set
  cmpl 8280(%r14), %edi
  je env_lit_res__set
  retq⸩

/-- `env_lit_res__set:` -/
def b1 : Program := ⸨prog|
env_lit_res__set:
  xorl %edx, %edx
  movl 8204(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl 8208(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl 8212(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl $1, %edx
  movl 8568(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl 8572(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl 8576(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl 8580(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl 8584(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl 8588(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl 8264(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl 8268(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl 8272(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  orl $4, %edx
  movl 8256(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl 8592(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  movl 8280(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_lit_res__store
  orl $2, %edx⸩

/-- `env_lit_res__store:`. -/
def b2 : Program := ⸨prog|
env_lit_res__store:
  movb %dl, 704(%r14)
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-! ## What the code computes -/

/-- The name in slot `i` has a nonzero name word. -/
def dcl (us : List (BitVec 32)) (hs : List (BitVec 32)) (i : Nat) : Bool := nw us (ConLecheX86.Prove.Env.LitRes.hsl hs i) != 0

/-- The three names of a `Nat` literal are declared. -/
def natB (us : List (BitVec 32)) (hs : List (BitVec 32)) : Bool := dcl us hs 3 && dcl us hs 4 && dcl us hs 5

/-- Those and the nine further names of a byte array literal are declared. -/
def byteB (us : List (BitVec 32)) (hs : List (BitVec 32)) : Bool :=
  natB us hs && dcl us hs 94 && dcl us hs 95 && dcl us hs 96 && dcl us hs 97 && dcl us hs 98 && dcl us hs 99 &&
    dcl us hs 18 && dcl us hs 19 && dcl us hs 20

/-- Those and the three further names of a string literal are declared. -/
def strB (us : List (BitVec 32)) (hs : List (BitVec 32)) : Bool :=
  byteB us hs && dcl us hs 16 && dcl us hs 100 && dcl us hs 22

/-- The byte the code stores: bit 0 a `Nat` literal's flag, bit 1 a string literal's, bit 2 a byte array literal's. -/
def litByte (us : List (BitVec 32)) (hs : List (BitVec 32)) : Nat :=
  (natB us hs).toNat + 2 * (strB us hs).toNat + 4 * (byteB us hs).toNat

/-- **The word at `S + 704` after the call.** -/
def litWord (lr : BitVec 64) (us : List (BitVec 32)) (hs : List (BitVec 32)) (n : Nat) : BitVec 64 :=
  if ConLecheX86.Prove.Env.LitRes.isLit hs n then putW lr 0 .W8 (BitVec.ofNat 8 (litByte us hs)) else lr

/-! ## Lemmas on the compares -/

/-- The name word test of the code: the 32-bit compare with 0 of word `h + 2` (byte 0). -/
theorem nw_eq_zero_iff (us : List (BitVec 32)) (h : Nat) :
    (us.getD (h + 4) 0#32 = 0#32) ↔ nw us h = 0 := by
  have e : nw us h = (us.getD (h + 4) 0#32).toNat := by
    show (ConLecheX86.Prove.Store.u64At us (h + 4)).toNat / 2 ^ 0 % 2 ^ 32 = _
    rw [Nat.pow_zero, Nat.div_one, ConLecheX86.Prove.Store.u64At_low]
    rfl
  rw [e, ← BitVec.toNat_inj]
  simp

/-! ## Lemmas on the name-word tests and the byte -/
theorem jfact {us : List (BitVec 32)} {hs : List (BitVec 32)} (hS : ∀ i ∈ ConLecheX86.Prove.Env.LitRes.litSlots, ConLecheX86.Prove.Env.LitRes.hsl hs i + 5 ≤ us.length)
    {i : Nat} (hi : i ∈ ConLecheX86.Prove.Env.LitRes.litSlots) : (BitVec.setWidth 64 (hs.getD i 0#32)).toNat + 4 < us.length := by
  have := hS i hi; unfold ConLecheX86.Prove.Env.LitRes.hsl at this; rw [ConLecheX86.Prove.Env.LitRes.sw64_toNat]; omega

theorem dcl_false_of {us : List (BitVec 32)} {hs : List (BitVec 32)} {i : Nat}
    (h : us.getD ((BitVec.setWidth 64 (hs.getD i 0#32)).toNat + 4) 0#32 = 0#32) :
    dcl us hs i = false := by
  rw [ConLecheX86.Prove.Env.LitRes.sw64_toNat] at h
  unfold dcl ConLecheX86.Prove.Env.LitRes.hsl
  rw [(nw_eq_zero_iff us _).1 h]; rfl

theorem dcl_true_of {us : List (BitVec 32)} {hs : List (BitVec 32)} {i : Nat}
    (h : (us.getD ((BitVec.setWidth 64 (hs.getD i 0#32)).toNat + 4) 0#32 == 0#32) = false) :
    dcl us hs i = true := by
  rw [ConLecheX86.Prove.Env.LitRes.sw64_toNat, beq_eq_false_iff_ne] at h
  unfold dcl ConLecheX86.Prove.Env.LitRes.hsl
  rw [bne_iff_ne]; intro h0; exact h ((nw_eq_zero_iff us _).2 h0)

theorem litByte_0 {us : List (BitVec 32)} {hs : List (BitVec 32)} {i : Nat} (h : dcl us hs i = false)
    (hi : i ∈ [3, 4, 5]) : litByte us hs = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> simp [litByte, strB, byteB, natB, h]

theorem litByte_1 {us : List (BitVec 32)} {hs : List (BitVec 32)} {i : Nat} (hn : natB us hs = true) (h : dcl us hs i = false)
    (hi : i ∈ [94, 95, 96, 97, 98, 99, 18, 19, 20]) : litByte us hs = 1 := by
  have hb : byteB us hs = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    unfold byteB
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h]
  simp [litByte, strB, hn, hb]

theorem litByte_5 {us : List (BitVec 32)} {hs : List (BitVec 32)} {i : Nat} (hn : natB us hs = true) (hb : byteB us hs = true)
    (h : dcl us hs i = false) (hi : i ∈ [16, 100, 22]) : litByte us hs = 5 := by
  have hs : strB us hs = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    unfold strB
    rcases hi with rfl | rfl | rfl <;> simp [h]
  simp [litByte, hn, hb, hs]

theorem litByte_7 {us : List (BitVec 32)} {hs : List (BitVec 32)} (hn : natB us hs = true) (hb : byteB us hs = true)
    (h16 : dcl us hs 16 = true) (h100 : dcl us hs 100 = true) (h22 : dcl us hs 22 = true) : litByte us hs = 7 := by
  have hs : strB us hs = true := by simp [strB, hb, h16, h100, h22]
  simp [litByte, hn, hb, hs]

theorem natB_of {us : List (BitVec 32)} {hs : List (BitVec 32)} (h3 : dcl us hs 3 = true) (h4 : dcl us hs 4 = true)
    (h5 : dcl us hs 5 = true) : natB us hs = true := by simp [natB, h3, h4, h5]

theorem byteB_of {us : List (BitVec 32)} {hs : List (BitVec 32)} (hn : natB us hs = true) (h94 : dcl us hs 94 = true)
    (h95 : dcl us hs 95 = true) (h96 : dcl us hs 96 = true) (h97 : dcl us hs 97 = true) (h98 : dcl us hs 98 = true)
    (h99 : dcl us hs 99 = true) (h18 : dcl us hs 18 = true) (h19 : dcl us hs 19 = true) (h20 : dcl us hs 20 = true) :
    byteB us hs = true := by simp [byteB, hn, h94, h95, h96, h97, h98, h99, h18, h19, h20]

/-! ## The contract -/

/-- The ghost values of a call: the arena words, the H cells, the word at `S + 704`, the name. -/
structure Args where
  us : List (BitVec 32)
  hs : List (BitVec 32)
  lr : BitVec 64
  n : Nat

variable [XHost]

/-- The contract of `env_lit_res` (System V leaf; `rdi` = the name handle, zero-extended; `r14` = S, `r15` = B). -/
def litResC : Contract Args where
  pre x t := X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ ((t.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗
    ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr)
  args x t := t.regs.rdi.toBitVec.toNat = x.n ∧ x.n < 2 ^ 32 ∧ 101 ≤ x.hs.length ∧
    ∀ i ∈ ConLecheX86.Prove.Env.LitRes.litSlots, ConLecheX86.Prove.Env.LitRes.hsl x.hs i + 5 ≤ x.us.length
  post x t _ := X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ ((t.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗
    ((t.regs.r14.toBitVec + 704#64) ↦₆₄ litWord x.lr x.us x.hs x.n)
  res _ t s := ConLecheX86.Prove.Env.LitRes.Keeps t s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.us.length) ∧ RdOK (t.regs.r14.toBitVec + 8192#64) (4 * x.hs.length) ∧
    WrOK (t.regs.r14.toBitVec + 704#64) 8

theorem litResC_pre (x : Args) (u : MachineData) : litResC.pre x u = (X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec x.us ∗
    ((u.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗ ((u.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr)) := rfl

theorem litResC_post (x : Args) (u v : MachineData) : litResC.post x u v = (X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec x.us ∗
    ((u.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗ ((u.regs.r14.toBitVec + 704#64) ↦₆₄ litWord x.lr x.us x.hs x.n)) :=
  rfl

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.Env.LitRes.Cut where
  lab | .entry => "env_lit_res" | .set => "env_lit_res__set" | .store => "env_lit_res__store"
  pre
    | .entry => fun s => ConLecheX86.Prove.Env.LitRes.Base t s ∧ litResC.args x s ∧ litResC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .set => fun s => ConLecheX86.Prove.Env.LitRes.Base t s ∧ litResC.args x s ∧ litResC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
        ConLecheX86.Prove.Env.LitRes.isLit x.hs x.n = true
    | .store => fun s => ConLecheX86.Prove.Env.LitRes.Base t s ∧ litResC.args x s ∧ litResC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
        ConLecheX86.Prove.Env.LitRes.isLit x.hs x.n = true ∧ s.regs.rdx.toBitVec.toNat % 2 ^ 8 = litByte x.us x.hs
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (litResC.pre x s.noMem ∗ R))
  meas
    | .entry => fun _ => 3
    | .set => fun _ => 2
    | .store => fun _ => 1

/-- `c(%r14)` read as slot `i` of the H area. -/
theorem rd_slot {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)} (c i : Nat)
    (h : P ⊢ ((S + 8192#64) ↦₃₂* hs) ∗ F) (hi : i < hs.length) (hc : c = 8192 + 4 * i) (hc2 : c < 2 ^ 32) :
    X86WP.MemRd (SepProp.Satisfies P) (S + BitVec.ofNat 64 c) .W32 (hs.getD i 0#32) := by
  have := MemRd.of_words32_in (ea := S + BitVec.ofNat 64 c) (off := 4 * i) h
    (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega) (by omega)
  rwa [show 4 * i / 4 = i by omega] at this

/-- The access check of `rd_slot`. -/
theorem acc_slot {S : BitVec 64} {n : Nat} (c i : Nat) (h : RdOK (S + 8192#64) (4 * n)) (hi : i < n)
    (hc : c = 8192 + 4 * i) (hc2 : c < 2 ^ 32) : RdOK (S + BitVec.ofNat 64 c) 4 :=
  RdOK.within h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- `16(%r15,%rcx,4)` read as the name word of the handle in `rcx`. -/
theorem rd_word {P F : SepProp} {B r : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ (B ↦₃₂* us) ∗ F)
    (hr : r.toNat + 4 < us.length) :
    X86WP.MemRd (SepProp.Satisfies P) (B + r * 4#64 + 16#64) .W32 (us.getD (r.toNat + 4) 0#32) :=
  MemRd.of_words32_ix (c := 16) rfl (IxForm.intro B r 4 16) rfl rfl h hr

/-- The access check of `rd_word`, the handle a 32-bit value. -/
theorem acc_word {B : BitVec 64} {v : BitVec 32} {n : Nat} (h : RdOK B (4 * n)) (hr : (BitVec.setWidth 64 v).toNat + 4 < n) :
    RdOK (B + BitVec.setWidth 64 v * 4#64 + 16#64) 4 := by
  have hv := v.isLt
  rw [ConLecheX86.Prove.Env.LitRes.sw64_toNat] at hr
  exact RdOK.within h (by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (litResC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hb, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS⟩ := hpre
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩ := hb
  rw [litResC_pre]
  xstep 1
  have hrd := fun (c i : Nat) (hi : i < 101) (hc : c = 8192 + 4 * i) (hc2 : c < 2 ^ 32) =>
    rd_slot (P := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗
      ((s.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗ ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr)) ∗ R)
      (S := s.regs.r14.toBitVec) (hs := x.hs) c i (by xent) (Nat.lt_of_lt_of_le hi hl) hc hc2
  have hac := fun (c i : Nat) (hi : i < 101) (hc : c = 8192 + 4 * i) (hc2 : c < 2 ^ 32) =>
    acc_slot c i hrH (Nat.lt_of_lt_of_le hi hl) hc hc2
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8204 3 (by decide) rfl (by decide))
    (hac 8204 3 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 3) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n3 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8208 4 (by decide) rfl (by decide))
    (hac 8208 4 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 4) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n4 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8212 5 (by decide) rfl (by decide))
    (hac 8212 5 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 5) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n5 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8568 94 (by decide) rfl (by decide))
    (hac 8568 94 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 94) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n94 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8572 95 (by decide) rfl (by decide))
    (hac 8572 95 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 95) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n95 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8576 96 (by decide) rfl (by decide))
    (hac 8576 96 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 96) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n96 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8580 97 (by decide) rfl (by decide))
    (hac 8580 97 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 97) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n97 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8584 98 (by decide) rfl (by decide))
    (hac 8584 98 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 98) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n98 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8588 99 (by decide) rfl (by decide))
    (hac 8588 99 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 99) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n99 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8264 18 (by decide) rfl (by decide))
    (hac 8264 18 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 18) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n18 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8268 19 (by decide) rfl (by decide))
    (hac 8268 19 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 19) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n19 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8272 20 (by decide) rfl (by decide))
    (hac 8272 20 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 20) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n20 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8256 16 (by decide) rfl (by decide))
    (hac 8256 16 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 16) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n16 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8592 100 (by decide) rfl (by decide))
    (hac 8592 100 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 100) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n100 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8280 22 (by decide) rfl (by decide))
    (hac 8280 22 (by decide) rfl (by decide)))) ?_
  xstep 1
  · rename_i h0
    xcut .set
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS,
        ConLecheX86.Prove.Env.LitRes.isLit_of_sw (i := 22) hdi hn h0 (by decide)⟩
    · exact hm
  rename_i h0
  have n22 := ConLecheX86.Prove.Env.LitRes.hsl_ne_of_sw hdi hn h0
  clear h0
  xrun hk
  xend
  have hnl : ConLecheX86.Prove.Env.LitRes.isLit x.hs x.n = false :=
    ConLecheX86.Prove.Env.LitRes.isLit_false (by
      intro i hi
      simp only [ConLecheX86.Prove.Env.LitRes.litSlots, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact n3
      · exact n4
      · exact n5
      · exact n94
      · exact n95
      · exact n96
      · exact n97
      · exact n98
      · exact n99
      · exact n18
      · exact n19
      · exact n20
      · exact n16
      · exact n100
      · exact n22)
  refine ConLecheX86.Prove.Env.LitRes.leaf_ret (c := litResC) (litResC_post _ _ _) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
    ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept hkeep ?_
  simp only [litWord, hnl, Bool.false_eq_true, ↓reduceIte, memRegion_zero, SepProp.emp_sepConj]
  rw [← hsp, ← h14, ← h15]
  exact hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_set {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (litResC.Outcome 0 x R ra t) .set := by
  xenter hk
  obtain ⟨hb, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit⟩ := hpre
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩ := hb
  rw [litResC_pre]
  xstep 2
  have hrd := fun (c i : Nat) (hi : i < 101) (hc : c = 8192 + 4 * i) (hc2 : c < 2 ^ 32) =>
    rd_slot (P := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗
      ((s.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗ ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr)) ∗ R)
      (S := s.regs.r14.toBitVec) (hs := x.hs) c i (by xent) (Nat.lt_of_lt_of_le hi hl) hc hc2
  have hac := fun (c i : Nat) (hi : i < 101) (hc : c = 8192 + 4 * i) (hc2 : c < 2 ^ 32) =>
    acc_slot c i hrH (Nat.lt_of_lt_of_le hi hl) hc hc2
  have hrw := fun (i : Nat) (hi : i ∈ ConLecheX86.Prove.Env.LitRes.litSlots) =>
    rd_word (P := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗
      ((s.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗ ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr)) ∗ R)
      (B := s.regs.r15.toBitVec) (us := x.us) (by xent) (jfact hS hi)
  have haw := fun (i : Nat) (hi : i ∈ ConLecheX86.Prove.Env.LitRes.litSlots) => acc_word hrB (jfact hS hi)
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8204 3 (by decide) rfl (by decide))
    (hac 8204 3 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 3 (by decide)) (haw 3 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_0 (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d3 := dcl_true_of h0
  clear h0
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8208 4 (by decide) rfl (by decide))
    (hac 8208 4 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 4 (by decide)) (haw 4 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_0 (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d4 := dcl_true_of h0
  clear h0
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8212 5 (by decide) rfl (by decide))
    (hac 8212 5 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 5 (by decide)) (haw 5 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_0 (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d5 := dcl_true_of h0
  clear h0
  have hN := natB_of d3 d4 d5
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8568 94 (by decide) rfl (by decide))
    (hac 8568 94 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 94 (by decide)) (haw 94 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_1 hN (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d94 := dcl_true_of h0
  clear h0
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8572 95 (by decide) rfl (by decide))
    (hac 8572 95 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 95 (by decide)) (haw 95 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_1 hN (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d95 := dcl_true_of h0
  clear h0
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8576 96 (by decide) rfl (by decide))
    (hac 8576 96 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 96 (by decide)) (haw 96 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_1 hN (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d96 := dcl_true_of h0
  clear h0
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8580 97 (by decide) rfl (by decide))
    (hac 8580 97 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 97 (by decide)) (haw 97 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_1 hN (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d97 := dcl_true_of h0
  clear h0
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8584 98 (by decide) rfl (by decide))
    (hac 8584 98 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 98 (by decide)) (haw 98 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_1 hN (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d98 := dcl_true_of h0
  clear h0
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8588 99 (by decide) rfl (by decide))
    (hac 8588 99 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 99 (by decide)) (haw 99 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_1 hN (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d99 := dcl_true_of h0
  clear h0
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8264 18 (by decide) rfl (by decide))
    (hac 8264 18 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 18 (by decide)) (haw 18 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_1 hN (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d18 := dcl_true_of h0
  clear h0
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8268 19 (by decide) rfl (by decide))
    (hac 8268 19 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 19 (by decide)) (haw 19 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_1 hN (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d19 := dcl_true_of h0
  clear h0
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8272 20 (by decide) rfl (by decide))
    (hac 8272 20 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 20 (by decide)) (haw 20 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_1 hN (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d20 := dcl_true_of h0
  clear h0
  have hB := byteB_of hN d94 d95 d96 d97 d98 d99 d18 d19 d20
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8256 16 (by decide) rfl (by decide))
    (hac 8256 16 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 16 (by decide)) (haw 16 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_5 hN hB (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d16 := dcl_true_of h0
  clear h0
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8592 100 (by decide) rfl (by decide))
    (hac 8592 100 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 100 (by decide)) (haw 100 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_5 hN hB (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d100 := dcl_true_of h0
  clear h0
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (hrd 8280 22 (by decide) rfl (by decide))
    (hac 8280 22 (by decide) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (hrw 22 (by decide)) (haw 22 (by decide))) OpRdM.imm ?_
  xstep 1
  · rename_i h0
    xcut .store
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
      rw [litByte_5 hN hB (dcl_false_of h0) (by decide)]
    · exact hm
  rename_i h0
  have d22 := dcl_true_of h0
  clear h0
  xrun hk
  xcut .store
  · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, ?_⟩
    rw [litByte_7 hN hB d16 d100 d22]
  · exact hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_store {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (litResC.Outcome 0 x R ra t) .store := by
  xenter hk
  obtain ⟨hb, ⟨hdi, hn, hl, hS⟩, ⟨hrB, hrH, hwL⟩, hrS, hlit, hdx⟩ := hpre
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkeep⟩ := hb
  rw [litResC_pre]
  xrun hk
  xend
  refine ConLecheX86.Prove.Env.LitRes.leaf_ret (c := litResC) (litResC_post _ _ _) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
    ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept hkeep ?_
  simp only [litWord, hlit, ↓reduceIte, memRegion_zero, SepProp.emp_sepConj]
  rw [← ConLecheX86.Prove.Env.LitRes.sw8_eq hdx, ← hsp, ← h14, ← h15]
  xsep hm

/-! ## The contract is met -/

/-- **`env_lit_res` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem env_lit_res_meets_code {k : Nat} (hk : XInfixAt code k) :
    litResC.Meets 0 (Kraken.Labels.label! "env_lit_res") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .set => r_set hk x R ra t | .store => r_store hk x R ra t)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
      hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.Env.LitRes
