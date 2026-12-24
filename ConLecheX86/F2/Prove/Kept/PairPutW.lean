import ConLecheX86.F2.Prove.Kept.PairGet
import ConLecheX86.F2.Prove.Kept.PmPutMeets

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Keep ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Kept (PairImg PairCells PairOK TowerCell)
open ConLecheX86.Prove.Kept.PmGet (key_eq adr_ex idx0 idxc set_lt towerQ ne_of_beq)

namespace ConLecheX86.F2.Prove.Kept.PairPut

open ConLecheX86.F2.Prove.Kept.PairHome ConLecheX86.F2.Prove.Kept.PairFar ConLecheX86.F2.Prove.Kept.PairTwo

def b0 : Program := ⸨prog|
pm_put:
  testl $1024, 0(%r15,%rdi,4)
  jne pm_put__fresh
  testl $1024, 0(%r15,%rsi,4)
  jne pm_put__fresh⸩

def b1 : Program := ⸨prog|
pm_put__write:
  xorl %r11d, %r11d⸩

def b1s : Program := ⸨prog|
pm_put__store:
  movq %rsi, %r8
  shlq $32, %r8
  orq %rdi, %r8
  imulq $-1640531535, %r8, %rax
  shrq $27, %rax
  andq 592(%r14), %rax
  addq 896(%r14), %rax
  movzbl 1240(%r14), %ecx
  andl $1, %edx
  shll $8, %ecx
  orl %ecx, %edx
  orl %r11d, %edx
  movl 3860(%r14), %ecx
  cmpl %ecx, 28(%rax)
  je pm_put__over
  movq 0(%rax), %r9
  movq 8(%rax), %r10
  movq %r9, 16(%rax)
  movq %r10, 24(%rax)
  movq %r8, 0(%rax)
  movl %edx, 8(%rax)
  movl %ecx, 12(%rax)
  retq⸩

def b1o : Program := ⸨prog|
pm_put__over:
  movq %rax, %r10
  jmp pm_over⸩

def b2 : Program := ⸨prog|
pm_put__fresh:
  pushq %rdi
  pushq %rsi
  pushq %rdx
  testl $1024, 0(%r15,%rdi,4)
  je pm_put__fresh_b
  callq kr_fresh
  movq 16(%rsp), %rdi
  testl $1024, 0(%r15,%rdi,4)
  jne pm_put__skip⸩

def b3 : Program := ⸨prog|
pm_put__fresh_b:
  movq 8(%rsp), %rdi
  testl $1024, 0(%r15,%rdi,4)
  je pm_put__fresh_ok
  callq kr_fresh
  movq 8(%rsp), %rdi
  testl $1024, 0(%r15,%rdi,4)
  jne pm_put__skip⸩

def b4 : Program := ⸨prog|
pm_put__fresh_ok:
  popq %rdx
  popq %rsi
  popq %rdi
  jmp pm_put__write⸩

def b5 : Program := ⸨prog|
pm_put__skip:
  popq %rdx
  popq %rsi
  popq %rdi
  cmpq $0, 536(%r14)
  je pm_put__ret
  movl $2, %r11d
  shll $8, %r11d
  jmp pm_put__store⸩

def b6 : Program := ⸨prog|
pm_put__ret:
  retq⸩

def code : Program := b0 ++ b1 ++ b1s ++ b1o ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

/-! ## The value word, the second way -/

/-- The number of a way as the text compares it. -/
theorem stamp_eq (v : BitVec 64) {n : Nat} (hn : n < 2 ^ 32) : BitVec.setWidth 32 (v >>> 32) = BitVec.ofNat 32 n ↔ stamp v = n := by
  have hv := v.isLt
  rw [BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, stamp]
  omega

/-- A value word written in two halves. -/
theorem putW_two (w : BitVec 64) (a b : BitVec 32) : putW (putW w 0 .W32 a) 4 .W32 b = BitVec.ofNat 64 (a.toNat + 2 ^ 32 * b.toNat) := by
  rw [putW_lo32, putW_hi32]
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  have h1 : (BitVec.extractLsb' 0 32 (BitVec.extractLsb' 32 32 w ++ a)).toNat = a.toNat := by
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftRight_zero, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt ha]
    omega
  rw [BitVec.toNat_append, h1, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt ha, BitVec.toNat_ofNat]
  omega

/-- The tag's two bits that a phase entry has more, as `r11` brings them. -/
def TagOf (u : Nat) (w : BitVec 64) : Prop := (u = 0 ∧ BitVec.setWidth 32 w = 0#32) ∨ (u = 2 ∧ BitVec.setWidth 32 w = 512#32)

/-- **The lower half of the value word** that the text forms in `edx`: the answer's bit, the tower's byte, the phase's two bits. -/
theorem low_eq {rdx r11 : BitVec 64} {e r : Bool} {u : Nat} (hdx : rdx.toNat % 2 = r.toNat) (hu : TagOf u r11) :
    ((BitVec.setWidth 32 rdx &&& 1#32 ||| BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat)) <<< 8) ||| BitVec.setWidth 32 r11).toNat = r.toNat + 2 ^ 8 * (u + e.toNat) := by
  have h1 : BitVec.setWidth 32 rdx &&& 1#32 = BitVec.ofNat 32 r.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_one_is_mod]
    have := Bool.toNat_le r
    omega
  rw [h1]
  rcases hu with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> rw [h2] <;> cases e <;> cases r <;> decide

/-- What the second way says: the old pair, or the mark. -/
theorem old_ok {ws : List (BitVec 64)} {j : Nat} (h : LowOK (ws.getD (j + 3) 0#64)) : OldOK ws j (oldWay (ws.getD (j + 2) 0#64) (ws.getD (j + 3) 0#64)) := by
  obtain ⟨r, tag, ht, hv⟩ := h
  have hr := r.toNat_le
  unfold oldWay OldOK
  have hk := (ws.getD (j + 2) 0#64).isLt
  have hvl := (ws.getD (j + 3) 0#64).isLt
  by_cases hm : ws.getD (j + 2) 0#64 = markW
  · rw [ite_eq_left hm]; exact hm
  · rw [ite_eq_right hm]
    have hkw : keyW ((ws.getD (j + 2) 0#64).toNat % 2 ^ 32) ((ws.getD (j + 2) 0#64).toNat / 2 ^ 32) = ws.getD (j + 2) 0#64 := by
      apply BitVec.eq_of_toNat_eq
      unfold keyW; rw [BitVec.toNat_ofNat]; omega
    refine ⟨⟨by show _ % _ < _; omega, by show _ / _ < _; omega, by show (ws.getD (j + 3) 0#64).toNat / 2 ^ 8 % 2 ^ 8 < 256; omega⟩, ?_, hkw.symm, ?_⟩
    · show keyW _ _ ≠ _
      rw [hkw]; exact hm
    · unfold lowW
      show _ = (decide ((ws.getD (j + 3) 0#64).toNat % 2 ^ 8 = 1)).toNat + 2 ^ 8 * ((ws.getD (j + 3) 0#64).toNat / 2 ^ 8 % 2 ^ 8)
      rw [hv]
      cases r
      · have h1 : (ws.getD (j + 3) 0#64).toNat % 2 ^ 8 = 0 := by simp only [Bool.toNat_false] at hv; omega
        have h2 : (ws.getD (j + 3) 0#64).toNat / 2 ^ 8 % 2 ^ 8 = tag := by simp only [Bool.toNat_false] at hv; omega
        rw [h1, h2]; rfl
      · have h1 : (ws.getD (j + 3) 0#64).toNat % 2 ^ 8 = 1 := by simp only [Bool.toNat_true] at hv; omega
        have h2 : (ws.getD (j + 3) 0#64).toNat / 2 ^ 8 % 2 ^ 8 = tag := by simp only [Bool.toNat_true] at hv; omega
        rw [h1, h2]; rfl

/-- The four stores of the shift and of the new pair, the value word in two halves. -/
theorem put_words {ws : List (BitVec 64)} {j : Nat} (hj : j + 3 < ws.length) (A B K : BitVec 64) (lw c : BitVec 32) :
    ((((ws.set (j + 2) A).set (j + 3) B).set j K).set (j + 1) (putW ((((ws.set (j + 2) A).set (j + 3) B).set j K).getD (j + 1) 0#64) 0 .W32 lw)).set (j + 1)
      (putW (((((ws.set (j + 2) A).set (j + 3) B).set j K).set (j + 1) (putW ((((ws.set (j + 2) A).set (j + 3) B).set j K).getD (j + 1) 0#64) 0 .W32 lw)).getD (j + 1) 0#64) 4 .W32 c) =
    (((ws.set (j + 2) A).set (j + 3) B).set j K).set (j + 1) (BitVec.ofNat 64 (lw.toNat + 2 ^ 32 * c.toNat)) := by
  have hl : j + 1 < (((ws.set (j + 2) A).set (j + 3) B).set j K).length := by simp only [List.length_set]; omega
  generalize ((ws.set (j + 2) A).set (j + 3) B).set j K = W at hl ⊢
  have h1 : ∀ v, (W.set (j + 1) v).getD (j + 1) 0#64 = v := fun v => by rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hl]; rfl
  rw [h1, List.set_set, putW_two]

/-- The text's value word is the entry's. -/
theorem val_two {lw : BitVec 32} {r : Bool} {tag n : Nat} (h : lw.toNat = r.toNat + 2 ^ 8 * tag) (hn : n < 2 ^ 32) :
    BitVec.ofNat 64 (lw.toNat + 2 ^ 32 * (BitVec.ofNat 32 n).toNat) = valW r tag n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, h]; rfl

/-- A put where the second way is of an earlier number: the shift. -/
theorem putPost_shift {x : Two} {a b tag : Nat} {r : Bool} (h : stamp (x.p.word (x.at a b + 3)) ≠ x.h.num) :
    PutPost x ((a, b), tag) r { x with p := PmPut.putV x.p a b (valW r tag x.h.num) } := by
  show ite _ _ _
  rw [ite_eq_right h]

/-- A put where the second way is of the running number: what `pm_over` leaves. -/
theorem putPost_over {x : Two} {a b tag : Nat} {r : Bool} (h : stamp (x.p.word (x.at a b + 3)) = x.h.num) {h' : HImg} {ws' : List (BitVec 64)}
    (ho : OverPost ⟨x.h, x.m, ((a, b), tag), r, x.p.base, x.p.ws, x.at a b, oldWay (x.p.word (x.at a b + 2)) (x.p.word (x.at a b + 3))⟩ h' ws') :
    ∃ m', PutPost x ((a, b), tag) r ⟨{ x.p with ws := ws' }, h', m'⟩ := by
  unfold OverPost at ho
  dsimp only at ho
  by_cases hr : x.h.room < 2
  · rw [ite_eq_left hr] at ho
    obtain ⟨rfl, rfl⟩ := ho
    refine ⟨x.m, ?_⟩
    show ite _ _ _
    rw [ite_eq_left h, ite_eq_left hr]
    unfold tightWs keepMark PmPut.putV
    by_cases hm : x.p.word (x.at a b + 2) = markW
    · rw [ite_eq_left hm, ite_eq_left (show x.p.ws.getD (x.at a b + 2) 0#64 = markW from hm)]; rfl
    · rw [ite_eq_right hm, ite_eq_right (show ¬ x.p.ws.getD (x.at a b + 2) 0#64 = markW from hm)]; rfl
  · rw [ite_eq_right hr] at ho
    obtain ⟨h1, h2, h3, rfl⟩ := ho
    refine ⟨put hBound (putOld x.m (oldWay (x.p.word (x.at a b + 2)) (x.p.word (x.at a b + 3)))) ((a, b), tag) r, ?_⟩
    show ite _ _ _
    rw [ite_eq_left h, ite_eq_right hr]
    exact ⟨h1, rfl, h2, h3, rfl⟩

/-- One ghost value out of a post. -/
theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

variable [XHost]

/-! ## The pieces -/

/-- The memory beside the return cell: the reservation of 64 bytes, the table and the tower, the rest. -/
def PRest (s0 : MachineData) (x : Two) (e : Bool) (F : SepProp) : SepProp :=
  memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ ((x.Cells s0.regs.r14.toBitVec ∗ TowerCell s0.regs.r14.toBitVec e) ∗ F)

/-- The memory of a piece. -/
def PMem (s0 : MachineData) (ra : Int64) (x : Two) (e : Bool) (F : SepProp) : SepProp := (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ PRest s0 x e F

/-- **The end of a piece** that started in `s0`: the return to `ra` with the table behind it as `P` says, or a give-up. -/
def Done (s0 : MachineData) (ra : Int64) (P : Two → Prop) (e : Bool) (F : SepProp) : MachineState → Prop := fun st =>
  (st.pc = ra ∧ st.data.regs.rsp.toBitVec = s0.regs.rsp.toBitVec + 8#64 ∧ Kraken.X64.SysV.SavedRegs s0 st.data ∧ st.data.df = false ∧ Kept s0 st.data ∧
    ∃ x', P x' ∧ st.data.dmem ⊨ memRegion s0.regs.rsp.toBitVec 8 ∗ PRest s0 x' e F) ∨
  (GiveUpAt s0.noMem st.pc st.data.noMem ∧ st.data.dmem ⊨ anyHeap ∗ F)

/-- What holds at every label of the piece. -/
def WArgs (s0 : MachineData) (x : Two) (a b : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs s0 s ∧ s.df = false ∧ Kept s0 s ∧ x.OK ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ x.Acc s.regs.r14.toBitVec ∧ StackOK 64 s ∧ Kraken.X64.Stack.EntryAligned s

/-- The labels at which the piece may be entered: the write of a lasting entry; the store with the phase's bits `u`; the second way of the running number. -/
inductive WCut | write | store (u : Nat) | over (u : Nat)

/-- The registers of the write. -/
def RegsW (a b : Nat) (r : Bool) (s : MachineData) : Prop := s.regs.rdi.toBitVec.toNat = a ∧ s.regs.rsi.toBitVec.toNat % 2 ^ 32 = b ∧ s.regs.rdx.toBitVec.toNat % 2 = r.toNat

/-- The cut table; `P` is what the piece's end says of the table. -/
def wcuts (s0 : MachineData) (x : Two) (P : Two → Prop) (e : Bool) (a b : Nat) (r : Bool) (F : SepProp) (ra : Int64) : Cuts WCut where
  lab | .write => "pm_put__write" | .store _ => "pm_put__store" | .over _ => "pm_put__over"
  pre
    | .write => fun s => WArgs s0 x a b s ∧ RegsW a b r s ∧ P = PutPost x ((a, b), e.toNat) r
    | .store u => fun s => WArgs s0 x a b s ∧ RegsW a b r s ∧ TagOf u s.regs.r11.toBitVec ∧ P = PutPost x ((a, b), u + e.toNat) r
    | .over u => fun s => WArgs s0 x a b s ∧ u ≤ 2 ∧ P = PutPost x ((a, b), u + e.toNat) r ∧ stamp (x.p.word (x.at a b + 3)) = x.h.num ∧ s.regs.r8.toBitVec = keyW a b ∧
        s.regs.rdx.toBitVec.toNat % 2 ^ 32 = lowW ((a, b), u + e.toNat) r ∧ s.regs.rax.toBitVec.toNat = x.p.base.toNat + 32 * x.p.set a b
  mem _ := fun _ => SepProp.Satisfies (PMem s0 ra x e F)
  meas
    | .write => fun _ => 2
    | .store _ => fun _ => 1
    | .over _ => fun _ => 0

theorem r_write {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) (x : Two) (P : Two → Prop) (e : Bool) (a b : Nat) (r : Bool) (F : SepProp) (ra : Int64) :
    (wcuts s0 x P e a b r F ra).Region (Done s0 ra P e F) .write := by
  xenter hk
  obtain ⟨hw, hr, hP⟩ := hpre
  xrun hk
  xcut (.store 0)
  · exact ⟨hw, hr, Or.inl ⟨rfl, rfl⟩, by rw [Nat.zero_add]; exact hP⟩
  · exact hm
  all_goals decide

/-- The memory of a piece with the cells that the store touches apart. -/
theorem pmem_eq (s0 : MachineData) (ra : Int64) (x : Two) (e : Bool) (F : SepProp) : PMem s0 ra x e F =
    ((s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗
      ((((s0.regs.r14.toBitVec + 600#64) ↦₆₄ BitVec.ofNat 64 (59 - x.p.lg)) ∗ ((s0.regs.r14.toBitVec + 896#64) ↦₆₄ x.p.base) ∗
        (x.p.base ↦₆₄* x.p.ws) ∗ ((s0.regs.r14.toBitVec + 592#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ x.p.lg - 1) * 32))) ∗
      ((s0.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 x.h.num) ∗
        (((s0.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 x.h.room) ∗ ((s0.regs.r14.toBitVec + 3864#64) ↦₆₄ x.h.base) ∗ (x.h.base ↦₆₄* x.h.ws)) ∗
      ((s0.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 e.toNat)) ∗ F) := by
  unfold PMem PRest Two.Cells PairCells HCells TowerCell
  ac_rfl

set_option maxHeartbeats 1000000 in
theorem r_store {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) (x : Two) (P : Two → Prop) (e : Bool) (a b : Nat) (r : Bool) (F : SepProp) (ra : Int64) (u : Nat) :
    (wcuts s0 x P e a b r F ra).Region (Done s0 ra P e F) (.store u) := by
  xenter hk
  obtain ⟨hw, ⟨hdi, hsi, hdx⟩, hu, hP⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hok, ha, hb, hacc, hstk, hal⟩ := id hw
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hacc.1.1
  have hBw : WrOK x.p.base (8 * x.p.ws.length) := hacc.2
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hpk := hok.pair
  have hlg := hpk.lg_le
  have hlen := hpk.len
  have hwrap := hpk.wrap
  have hg := hok.rel.num_lt
  have hset := set_lt x.p a b hlg
  have hj : 4 * x.p.set a b + 3 < x.p.ws.length := by rw [hlen]; unfold PairImg.n; omega
  rw [pmem_eq, ← h14, ← hsp]
  xrun hk
  rw [key_eq hdi ha hsi]
  obtain ⟨o, hO, hr⟩ := adr_ex x.p a b hlg (by omega)
  rw [hO]; clear hO
  generalize x.p.base + o = rr at hr ⊢
  have hw32 : x.p.base.toNat + 32 * x.p.set a b + 32 < 2 ^ 64 := by omega
  have i0 : (rr - x.p.base).toNat / 8 = 4 * x.p.set a b := by rw [ConLecheX86.Prove.Kept.PmGet.idx0 hr hw32]; omega
  have i8 : (rr + 8#64 - x.p.base).toNat / 8 = 4 * x.p.set a b + 1 := by rw [idxc 8 (by decide) hr hw32]; omega
  have i8m : (rr + 8#64 - x.p.base).toNat % 8 = 0 := by rw [idxc 8 (by decide) hr hw32]; omega
  have i12 : (rr + 12#64 - x.p.base).toNat / 8 = 4 * x.p.set a b + 1 := by rw [idxc 12 (by decide) hr hw32]; omega
  have i12m : (rr + 12#64 - x.p.base).toNat % 8 = 4 := by rw [idxc 12 (by decide) hr hw32]; omega
  have i16 : (rr + 16#64 - x.p.base).toNat / 8 = 4 * x.p.set a b + 2 := by rw [idxc 16 (by decide) hr hw32]; omega
  have i24 : (rr + 24#64 - x.p.base).toNat / 8 = 4 * x.p.set a b + 3 := by rw [idxc 24 (by decide) hr hw32]; omega
  have i28 : (rr + 28#64 - x.p.base).toNat / 8 = 4 * x.p.set a b + 3 := by rw [idxc 28 (by decide) hr hw32]; omega
  have i28m : (rr + 28#64 - x.p.base).toNat % 8 = 4 := by rw [idxc 28 (by decide) hr hw32]; omega
  have hlow := low_eq (e := e) hdx hu
  generalize (BitVec.setWidth 32 s.regs.rdx.toBitVec &&& 1#32 ||| BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat)) <<< 8 ||| BitVec.setWidth 32 s.regs.r11.toBitVec) = lw at hlow ⊢
  xrun hk
  ·
    rename_i h28
    rw [i28, i28m] at h28
    xcut (.over u)
    · refine ⟨hw, ?_, hP, (stamp_eq _ hg).mp h28, rfl, ?_, hr⟩
      · rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
      · show (BitVec.setWidth 64 lw).toNat % 2 ^ 32 = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans lw.isLt (by decide)), Nat.mod_eq_of_lt lw.isLt, hlow]; rfl
    · rw [pmem_eq, ← h14, ← hsp]; exact hm
    all_goals decide
  ·
    rename_i h28
    rw [i28, i28m] at h28
    have hst : stamp (x.p.word (x.at a b + 3)) ≠ x.h.num := fun h => ne_of_beq h28 ((stamp_eq _ hg).mpr h)
    xend
    refine Or.inl ⟨rfl, by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp], hsaved, hdf, hkept, _, hP ▸ putPost_shift hst, Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_⟩
    show _ ⊨ PMem s0 ra _ e F
    rw [pmem_eq, ← h14, ← hsp]
    rw [i0, i8, i8m, i12, i12m, i16, i24, put_words hj, val_two hlow hg] at hm
    exact Satisfies.mono (Entails.of_eq (by simp only [PmPut.putV, PairImg.word]; ac_rfl)) hm

set_option maxHeartbeats 1000000 in
theorem r_over {k : Nat} (hk : XInfixAt code k) (ho : overC.Meets 64 (Kraken.Labels.label! "pm_over")) (s0 : MachineData) (x : Two) (P : Two → Prop) (e : Bool) (a b : Nat) (r : Bool) (F : SepProp) (ra : Int64) (u : Nat) :
    (wcuts s0 x P e a b r F ra).Region (Done s0 ra P e F) (.over u) := by
  xenter hk
  obtain ⟨hw, hu, hP, hst, h8, hdx, hax⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hok, ha, hb, hacc, hstk, hal⟩ := id hw
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hpk := hok.pair
  have hlen := hpk.len
  have hwrap := hpk.wrap
  have hset := set_lt x.p a b hpk.lg_le
  have hj : 4 * x.p.set a b + 3 < x.p.ws.length := by rw [hlen]; unfold PairImg.n; omega
  have hway := hok.ways (2 * x.p.set a b + 1) (by unfold PairImg.n; omega)
  rw [show 2 * (2 * x.p.set a b + 1) + 1 = x.at a b + 3 by unfold Two.at; omega] at hway
  have hold : OldOK x.p.ws (x.at a b) (oldWay (x.p.word (x.at a b + 2)) (x.p.word (x.at a b + 3))) := old_ok hway
  have hr10 : s.regs.rax.toBitVec = x.p.base + BitVec.ofNat 64 (8 * x.at a b) := by
    apply BitVec.eq_of_toNat_eq
    rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold Two.at; omega
  xrun hk stops ["pm_over"]
  refine exit_runs (fun m hm => ?_)
  have hm' : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 64) 64 ∗
      ((HCells s.regs.r14.toBitVec x.h ∗ (x.p.base ↦₆₄* x.p.ws)) ∗ ((((s.regs.r14.toBitVec + 600#64) ↦₆₄ BitVec.ofNat 64 (59 - x.p.lg)) ∗ ((s.regs.r14.toBitVec + 896#64) ↦₆₄ x.p.base) ∗
        ((s.regs.r14.toBitVec + 592#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ x.p.lg - 1) * 32)) ∗ TowerCell s.regs.r14.toBitVec e) ∗ F)) := by
    refine Satisfies.mono (Entails.of_eq ?_) hm
    unfold PMem PRest Two.Cells PairCells
    rw [hsp, h14]; ac_rfl
  refine runs_trans (ho ⟨x.h, x.m, ((a, b), u + e.toNat), r, x.p.base, x.p.ws, x.at a b, oldWay (x.p.word (x.at a b + 2)) (x.p.word (x.at a b + 3))⟩ _ ra _
    (ConLecheX86.Prove.Kept.Tail.call_of_heap (by exact hal) (by exact hdf) (by decide) hm')
    ⟨hok.rel, ⟨ha, hb, by show u + e.toNat < 256; have := e.toNat_le; omega⟩, h8, hdx, hr10, hj, hwrap, hold⟩ hacc hstk) (fun st hout => Runs.done (Or.inl ?_))
  rcases hout with ⟨hpc, ⟨hrsp', hdf', hsv, hmr⟩, hk', -⟩ | ⟨he, -⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
    obtain ⟨j1, j2, j3, j4⟩ := hk'
    obtain ⟨k1, k2, k3, k4⟩ := hkept
    have hmr' := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_join_owned (by decide) h) hmr)
    have hmr' : st.data.dmem ⊨ memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 64 ∗
      ((∃∗ y : HImg × List (BitVec 64), ⌜OverPost ⟨x.h, x.m, ((a, b), u + e.toNat), r, x.p.base, x.p.ws, x.at a b, oldWay (x.p.word (x.at a b + 2)) (x.p.word (x.at a b + 3))⟩ y.1 y.2⌝ ∗
        (HCells s.regs.r14.toBitVec y.1 ∗ (x.p.base ↦₆₄* y.2))) ∗
      ((((s.regs.r14.toBitVec + 600#64) ↦₆₄ BitVec.ofNat 64 (59 - x.p.lg)) ∗ ((s.regs.r14.toBitVec + 896#64) ↦₆₄ x.p.base) ∗
        ((s.regs.r14.toBitVec + 592#64) ↦₆₄ BitVec.ofNat 64 ((2 ^ x.p.lg - 1) * 32)) ∗ TowerCell s.regs.r14.toBitVec e) ∗ F)) := hmr'
    obtain ⟨⟨h', ws'⟩, hpost, hm2⟩ := sat_open1 hmr'
    obtain ⟨m', hpp⟩ := putPost_over hst hpost
    refine Or.inl ⟨hpc, by rw [hrsp']; show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp], ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩, hdf',
      ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩, _, hP ▸ hpp, ?_⟩
    refine Satisfies.mono (Entails.of_eq ?_) hm2
    unfold PRest Two.Cells PairCells
    rw [hsp, h14]; ac_rfl
  · exact he.elim

/-- **The piece from `pm_put__write`**: a lasting entry. -/
theorem write_runs {k : Nat} (hk : XInfixAt code k) (ho : overC.Meets 64 (Kraken.Labels.label! "pm_over")) {s : MachineData} {m : DataMem} {x : Two} {e : Bool} {a b : Nat} {r : Bool} {F : SepProp} {ra : Int64}
    (hdf : s.df = false) (hok : x.OK) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hacc : x.Acc s.regs.r14.toBitVec) (hstk : StackOK 64 s) (hal : Kraken.X64.Stack.EntryAligned s) (hr : RegsW a b r s)
    (hm : m ⊨ PMem s ra x e F) : Runs (Kraken.Labels.label! "pm_put__write") { s with dmem := m } (Done s ra (PutPost x ((a, b), e.toNat) r) e F) :=
  (wcuts s x _ e a b r F ra).runs_label (fun
      | .write => r_write hk s x _ e a b r F ra
      | .store u => r_store hk s x _ e a b r F ra u
      | .over u => r_over hk ho s x _ e a b r F ra u) .write rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hok, ha, hb, hacc, hstk, hal⟩, hr, rfl⟩ hm

/-- **The piece from `pm_put__store`** with the phase's two bits: an entry of the present phase. -/
theorem store_runs {k : Nat} (hk : XInfixAt code k) (ho : overC.Meets 64 (Kraken.Labels.label! "pm_over")) {s : MachineData} {m : DataMem} {x : Two} {e : Bool} {a b : Nat} {r : Bool} {F : SepProp} {ra : Int64}
    (hdf : s.df = false) (hok : x.OK) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hacc : x.Acc s.regs.r14.toBitVec) (hstk : StackOK 64 s) (hal : Kraken.X64.Stack.EntryAligned s) (hr : RegsW a b r s)
    (hu : TagOf 2 s.regs.r11.toBitVec) (hm : m ⊨ PMem s ra x e F) :
    Runs (Kraken.Labels.label! "pm_put__store") { s with dmem := m } (Done s ra (PutPost x ((a, b), 2 + e.toNat) r) e F) :=
  (wcuts s x _ e a b r F ra).runs_label (fun
      | .write => r_write hk s x _ e a b r F ra
      | .store u => r_store hk s x _ e a b r F ra u
      | .over u => r_over hk ho s x _ e a b r F ra u) (.store 2) rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hok, ha, hb, hacc, hstk, hal⟩, hr, hu, rfl⟩ hm

end ConLecheX86.F2.Prove.Kept.PairPut
