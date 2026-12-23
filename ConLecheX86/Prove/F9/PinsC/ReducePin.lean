import ConLecheX86.Prove.F9.PinsC.ReducePinModel
import ConLecheX86.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.Prove.F9.PinsC.Bridge
import ConLecheX86.Prove.F9.ArmsBase
import ConLecheX86.Prove.F9.ArmsRead
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86Text.F9PinsC1
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import X86WP.Heap.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt LpsAt CVAt)

namespace ConLecheX86.Prove.F9.PinsC.ReducePin

/-! ## The code -/

def b0 : Program := ⸨prog|
reduce_pin:
  pushq %rbx
  pushq %r12
  pushq %r13
  movl %edi, %ebx
  shlq $5, %rbx
  addq 1080(%r14), %rbx
  movl 20(%rbx), %r13d
  xorl %r12d, %r12d
  movl 8(%rbx), %edi
  cmpl 8420(%r14), %edi
  jne reduce_pin__op_bool
  movl $1, %r12d
  leaq 13824(%r14), %rcx
  jmp reduce_pin__stored⸩

def b1 : Program := ⸨prog|
reduce_pin__op_bool:
  leaq 13952(%r14), %rcx⸩

def b2 : Program := ⸨prog|
reduce_pin__stored:
  movl 12(%rbx), %esi
  shlq $3, %rsi
  addq 1112(%r14), %rsi
  movl 16(%rbx), %edx
  callq pin_matches
  testl %eax, %eax
  je cl_decline
  testl %r12d, %r12d
  je reduce_pin__elem_bool
  movl 8204(%r14), %edi
  jmp reduce_pin__elem_find⸩

def b3 : Program := ⸨prog|
reduce_pin__elem_bool:
  movl 8360(%r14), %edi⸩

def b4 : Program := ⸨prog|
reduce_pin__elem_find:
  callq env_find
  testq %rax, %rax
  je cl_decline
  movzbl 0(%rax), %ecx
  cmpl $4, %ecx
  jne cl_decline
  movl 12(%rax), %esi
  shlq $3, %rsi
  addq %rdx, %rsi
  movl 8(%rax), %edi
  movl 16(%rax), %edx
  testl %r12d, %r12d
  je reduce_pin__elem_pin_bool
  leaq 9088(%r14), %rcx
  jmp reduce_pin__elem_match⸩

def b5 : Program := ⸨prog|
reduce_pin__elem_pin_bool:
  leaq 13696(%r14), %rcx⸩

def b6 : Program := ⸨prog|
reduce_pin__elem_match:
  callq pin_matches
  testl %eax, %eax
  je cl_decline
  testl %r12d, %r12d
  je reduce_pin__guard_bool
  movl 8544(%r14), %edi
  jmp reduce_pin__guard⸩

def b7 : Program := ⸨prog|
reduce_pin__guard_bool:
  movl 8548(%r14), %edi⸩

def b8 : Program := ⸨prog|
reduce_pin__guard:
  callq pin_term_guard
  testl %eax, %eax
  je cl_decline
  movl %r13d, %edi
  testl %r12d, %r12d
  je reduce_pin__val_bool
  movl 8544(%r14), %esi
  jmp reduce_pin__val⸩

def b9 : Program := ⸨prog|
reduce_pin__val_bool:
  movl 8548(%r14), %esi⸩

def b10 : Program := ⸨prog|
reduce_pin__val:
  xorl %edx, %edx
  callq defeq
  testl %eax, %eax
  je cl_decline
  movl %r13d, %edi
  testl %r12d, %r12d
  je reduce_pin__app_bool
  movl 8560(%r14), %esi
  jmp reduce_pin__app⸩

def b11 : Program := ⸨prog|
reduce_pin__app_bool:
  movl 8564(%r14), %esi⸩

def b12 : Program := ⸨prog|
reduce_pin__app:
  callq st_mk_app
  movq %rax, %rdi
  testl %r12d, %r12d
  je reduce_pin__id_bool
  movl 8560(%r14), %esi
  jmp reduce_pin__id⸩

def b13 : Program := ⸨prog|
reduce_pin__id_bool:
  movl 8564(%r14), %esi⸩

def b14 : Program := ⸨prog|
reduce_pin__id:
  movl $1, %edx
  callq defeq
  testl %eax, %eax
  je cl_exhausted
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14

/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F9PinsC1.fn.reduce_pin := by rfl

/-! ## Lemmas of the proof -/

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (k : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  fun m hm => k m (Satisfies.mono h hm)

/-- The 32 bytes below `r` as four 8-byte regions (three pushes and a call's return cell). -/
theorem region32 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 32) 32 =
      memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, memRegion_split _ 8 _ (by decide),
    memRegion_split _ 8 _ (by decide), memRegion_split _ 8 _ (by decide)]
  congr 2 <;> try congr 1
  all_goals first | rfl | bv_omega | (congr 1; bv_omega) | (congr 2; bv_omega)

/-- Two consecutive words of a word list taken out. -/
theorem words_two (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j + 1 < ws.length) :
    (a ↦₆₄* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ ws.getD j 0#64) ∗
      ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄ ws.getD (j + 1) 0#64) ∗
      ((a ↦₆₄* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64 + 8#64) ↦₆₄* ws.drop (j + 2))) := by
  have hg : ws.getD (j + 1) 0#64 = ws[j + 1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [WordList.words_cell a ws j (by omega), List.drop_eq_getElem_cons hj, pointsToWords64_cons, hg]
  rw [sepConj_left_comm (P := (a ↦₆₄* ws.take j))]

/-- Words 1 and 2 of DECL record `k` (at `ea = db + 32 k`) as four u32 cells at `ea + 8 .. ea + 20` (name, lps
offset, type, value), and the rest of the list. -/
theorem decl_split (db ea : BitVec 64) (dw : List (BitVec 64)) (k : Nat) (hj : 4 * k + 2 < dw.length)
    (hea : db + BitVec.ofNat 64 (8 * (4 * k)) = ea) :
    (db ↦₆₄* dw) =
      ((ea + 8#64) ↦₃₂ (dw.getD (4 * k + 1) 0#64).extractLsb' 0 32) ∗
      ((ea + 12#64) ↦₃₂ (dw.getD (4 * k + 1) 0#64).extractLsb' 32 32) ∗
      ((ea + 16#64) ↦₃₂ (dw.getD (4 * k + 2) 0#64).extractLsb' 0 32) ∗
      ((ea + 20#64) ↦₃₂ (dw.getD (4 * k + 2) 0#64).extractLsb' 32 32) ∗
      ((db ↦₆₄* dw.take (4 * k + 1)) ∗ ((ea + 24#64) ↦₆₄* dw.drop (4 * k + 3))) := by
  rw [words_two db dw (4 * k + 1) hj, X86WP.Heap.pointsTo64_halves, X86WP.Heap.pointsTo64_halves]
  have e1 : db + BitVec.ofNat 64 (8 * (4 * k + 1)) = ea + 8#64 := by
    rw [← hea, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  rw [e1, show 4 * k + 1 + 1 = 4 * k + 2 from rfl, show 4 * k + 1 + 2 = 4 * k + 3 from rfl,
    show ea + 8#64 + 4#64 = ea + 12#64 by bv_omega, show ea + 8#64 + 8#64 = ea + 16#64 by bv_omega,
    show ea + 16#64 + 4#64 = ea + 20#64 by bv_omega, show ea + 16#64 + 8#64 = ea + 24#64 by bv_omega]
  simp only [sepConj_assoc]

/-- A span at `j + o` of a writable area is readable. -/
theorem rd_at [XHost] {db : BitVec 64} {N : Nat} (hw : WrOK db N) (j o n : Nat) (h : j + o + n ≤ N) :
    RdOK (db + BitVec.ofNat 64 j + BitVec.ofNat 64 o) n := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact RdOK.of_wr (hw.sub (j + o) n h)

/-! ## The u32 views of the lists `pin_matches` reads -/

local infix:70 " ↦w32 " => X86WP.Heap.pointsToWords32

/-- The 32-bit halves of a word list (low half first). -/
def h32 : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | w :: ws => w.extractLsb' 0 32 :: w.extractLsb' 32 32 :: h32 ws

theorem h32_length : ∀ ws : List (BitVec 64), (h32 ws).length = 2 * ws.length
  | [] => rfl
  | _ :: ws => by simp only [h32, List.length_cons, h32_length ws]; omega

theorem words64_h32 (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄* ws) = (a ↦w32 h32 ws) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [pointsToWords64_cons, X86WP.Heap.pointsTo64_halves, ih]
    simp only [h32]
    rw [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, show a + 4#64 + 4#64 = a + 8#64 by bv_omega, sepConj_assoc]

theorem h32_getD_lo : ∀ (ws : List (BitVec 64)) (o : Nat),
    (h32 ws).getD (2 * o) 0#32 = (ws.getD o 0#64).extractLsb' 0 32
  | [], o => by simp [h32]
  | w :: ws, 0 => by simp [h32]
  | w :: ws, o + 1 => by
    rw [show 2 * (o + 1) = 2 * o + 1 + 1 by omega]
    simp only [h32, List.getD_cons_succ]
    exact h32_getD_lo ws o

/-- A u32 cell and the `n` cells after it, out of a u32 list. -/
theorem words32_window (a : BitVec 64) (vs : List (BitVec 32)) (i n : Nat) (h : i + 1 + n ≤ vs.length) :
    (a ↦w32 vs) ⊢ ((a + BitVec.ofNat 64 (4 * i)) ↦₃₂ vs.getD i 0#32) ∗
      ((a + BitVec.ofNat 64 (4 * i) + 4#64) ↦w32 (vs.drop (i + 1)).take n) ∗ anyHeap := by
  rw [WordList.words32_cell a vs i (by omega)]
  have e : ((a + BitVec.ofNat 64 (4 * i) + 4#64) ↦w32 vs.drop (i + 1)) =
      ((a + BitVec.ofNat 64 (4 * i) + 4#64) ↦w32 (vs.drop (i + 1)).take n) ∗
        ((a + BitVec.ofNat 64 (4 * i) + 4#64 + BitVec.ofNat 64 (4 * ((vs.drop (i + 1)).take n).length)) ↦w32
          (vs.drop (i + 1)).drop n) := by
    conv => lhs; rw [← List.take_append_drop n (vs.drop (i + 1))]
    exact WordList.words32_append _ _ _
  rw [e]
  refine sepConj_mono_right ?_
  rw [sepConj_left_comm]
  exact sepConj_mono_right (entails_anyHeap _)

/-- **The BLOCK list `pin_matches` reads** (count, then the handles as BLOCK's u32 cells hold them). -/
theorem lps_cells {bb : BitVec 64} {bw : List (BitVec 64)} {top o : Nat} {l : List Handle}
    (hl : ConLecheX86.Prove.F1.Decl.LpsAt bw top o l) (ht : top ≤ bw.length) :
    (bb ↦₆₄* bw) ⊢ ((bb + BitVec.ofNat 64 (8 * o)) ↦₃₂ BitVec.ofNat 32 l.length) ∗
      ((bb + BitVec.ofNat 64 (8 * o) + 4#64) ↦w32 ((h32 bw).drop (2 * o + 1)).take l.length) ∗ anyHeap := by
  obtain ⟨hb, h0, -⟩ := hl
  simp only [ConLecheX86.Prove.F1.Decl.lpsWords] at hb
  have hlen := h32_length bw
  have w := words32_window bb (h32 bw) (2 * o) l.length (by omega)
  rw [h32_getD_lo, show 4 * (2 * o) = 8 * o by omega] at w
  have hv : (bw.getD o 0#64).extractLsb' 0 32 = BitVec.ofNat 32 l.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [ConLecheX86.Prove.F1.Decl.u32At, Nat.add_zero, Nat.zero_div, Nat.zero_mod, Nat.mul_zero,
      Nat.pow_zero, Nat.div_one] at h0
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero, ← h0, Nat.mod_mod]
  rw [hv] at w
  rw [words64_h32]; exact w

theorem lps_cells_len {bw : List (BitVec 64)} {top o : Nat} {l : List Handle}
    (hl : ConLecheX86.Prove.F1.Decl.LpsAt bw top o l) (ht : top ≤ bw.length) :
    (((h32 bw).drop (2 * o + 1)).take l.length).length = l.length := by
  obtain ⟨hb, -, -⟩ := hl
  simp only [ConLecheX86.Prove.F1.Decl.lpsWords] at hb
  have hlen := h32_length bw
  simp only [List.length_take, List.length_drop]; omega

theorem pin_cells (a : BitVec 64) (hs : List (BitVec 32)) (p : Nat) (h : p + 4 ≤ hs.length) :
    (a ↦w32 hs) ⊢ ((a + BitVec.ofNat 64 (4 * p) + 4#64) ↦₃₂ hs.getD (p + 1) 0#32) ∗
      ((a + BitVec.ofNat 64 (4 * p) + 8#64) ↦₃₂ hs.getD (p + 2) 0#32) ∗
      ((a + BitVec.ofNat 64 (4 * p) + 12#64) ↦₃₂ hs.getD (p + 3) 0#32) ∗ anyHeap := by
  have w := words32_window a hs (p + 1) 2 (by omega)
  have e : (hs.drop (p + 1 + 1)).take 2 = [hs.getD (p + 2) 0#32, hs.getD (p + 3) 0#32] := by
    rw [List.drop_eq_getElem_cons (show p + 1 + 1 < hs.length by omega),
      List.drop_eq_getElem_cons (show p + 1 + 1 + 1 < hs.length by omega)]
    simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show p + 2 < hs.length by omega),
      List.getElem?_eq_getElem (show p + 3 < hs.length by omega), Option.getD_some]
  rw [e, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp] at w
  rw [show a + BitVec.ofNat 64 (4 * (p + 1)) = a + BitVec.ofNat 64 (4 * p) + 4#64 by
      rw [BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add],
    show a + BitVec.ofNat 64 (4 * p) + 4#64 + 4#64 = a + BitVec.ofNat 64 (4 * p) + 8#64 by bv_omega,
    show a + BitVec.ofNat 64 (4 * p) + 8#64 + 4#64 = a + BitVec.ofNat 64 (4 * p) + 12#64 by bv_omega] at w
  simpa only [sepConj_assoc] using w

theorem pm_of {O B H : SepProp} {pm : PMArgs} (hO : O ⊢ B ∗ H ∗ anyHeap)
    (hB : B ⊢ (pm.L ↦₃₂ BitVec.ofNat 32 pm.as.length) ∗ ((pm.L + 4#64) ↦w32 pm.as) ∗ anyHeap)
    (hH : H ⊢ ((pm.P + 4#64) ↦₃₂ pm.nm) ∗ ((pm.P + 8#64) ↦₃₂ pm.ty) ∗
      ((pm.P + 12#64) ↦₃₂ BitVec.ofNat 32 pm.ps.length) ∗ ((pm.P + 16#64) ↦w32 pm.ps) ∗ anyHeap) :
    O ⊢ PMCellsW pm ∗ anyHeap := by
  refine entails_trans hO (entails_trans (sepConj_mono hB (sepConj_mono_left hH)) ?_)
  simp only [PMCellsW, sepConj_assoc]
  refine sepConj_mono_right (sepConj_mono_right ?_)
  rw [sepConj_left_comm anyHeap, sepConj_left_comm anyHeap, sepConj_left_comm anyHeap, sepConj_left_comm anyHeap]
  repeat refine sepConj_mono_right ?_
  exact entails_anyHeap _

abbrev DataP {T : Tables} (S B : BitVec 64) (d : DeclImg) (ea : BitVec 64) (k : Nat) (x0 : QX T) (F0 : SepProp) :
    SepProp :=
  (((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗ ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗
    ((S + 1112#64) ↦₆₄ d.bb) ∗ ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗
    ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
    (((ea + 8#64) ↦₃₂ (d.dw.getD (4 * k + 1) 0#64).extractLsb' 0 32) ∗
      ((ea + 12#64) ↦₃₂ (d.dw.getD (4 * k + 1) 0#64).extractLsb' 32 32) ∗
      ((ea + 16#64) ↦₃₂ (d.dw.getD (4 * k + 2) 0#64).extractLsb' 0 32) ∗
      ((ea + 20#64) ↦₃₂ (d.dw.getD (4 * k + 2) 0#64).extractLsb' 32 32) ∗
      ((d.db ↦₆₄* d.dw.take (4 * k + 1)) ∗ ((ea + 24#64) ↦₆₄* d.dw.drop (4 * k + 3)))) ∗
    (d.bb ↦₆₄* d.bw)) ∗
  ((StoreCells B S x0.img ∗ T.cells S x0.tv ∗ EnvCells S x0.e ∗ FuelCell S x0.f ∗ LimitCell S x0.lim ∗
      X86WP.Heap.pointsToWords32 (S + 8192#64) x0.hs ∗ WalkArea S x0.gen x0.wb x0.ws) ∗ F0)

theorem ent_any {P X Y F : SepProp} (h : P ⊢ X ∗ Y ∗ F) : P ⊢ X ∗ Y ∗ anyHeap :=
  entails_trans h (sepConj_mono_right (sepConj_mono_right (entails_anyHeap _)))

/-- `setWidth 32` of a zero-extended u32. -/
theorem sw32_sw64 (v : BitVec 32) : (BitVec.setWidth 64 v).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq; simp

/-- The lps list's address as the code forms it (`movl 12(%rbx), %esi; shlq $3, %rsi; addq 1112(%r14), %rsi`). -/
theorem lps_addr (bb w : BitVec 64) :
    bb + BitVec.setWidth 64 (w.extractLsb' 32 32) <<< 3 = bb + BitVec.ofNat 64 (8 * (w.toNat / 2 ^ 32)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt := w.isLt
  have h1 : w.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h1]
  omega

/-! ## Picking two factors out of `DataP` (no `ac_rfl`: the kernel checks it cheaply) -/

theorem pick_end (X : SepProp) : X ⊢ X ∗ anyHeap := by
  have h := sepConj_mono_right (P := X) (entails_anyHeap emp)
  rwa [sepConj_emp] at h

theorem pick_l {P Q : SepProp} : P ∗ Q ⊢ P ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

theorem drop_l {P Q X : SepProp} (h : Q ⊢ X ∗ anyHeap) : P ∗ Q ⊢ X ∗ anyHeap := by
  rw [sepConj_comm]
  refine entails_trans (sepConj_mono_left h) ?_
  rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)

theorem drop_r {Q F X : SepProp} (h : Q ⊢ X ∗ anyHeap) : Q ∗ F ⊢ X ∗ anyHeap := by
  refine entails_trans (sepConj_mono_left h) ?_
  rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)

theorem comb {L R X Y : SepProp} (h1 : L ⊢ X ∗ anyHeap) (h2 : R ⊢ Y ∗ anyHeap) : L ∗ R ⊢ X ∗ Y ∗ anyHeap := by
  refine entails_trans (sepConj_mono h1 h2) ?_
  rw [sepConj_assoc]; refine sepConj_mono_right ?_
  rw [sepConj_left_comm]; exact sepConj_mono_right (entails_anyHeap _)

/-- BLOCK and the H area out of the caller's cells. -/
theorem dataP_BH {T : Tables} (S B : BitVec 64) (d : DeclImg) (ea : BitVec 64) (k : Nat) (x0 : QX T) (F0 : SepProp) :
    DataP S B d ea k x0 F0 ⊢ (d.bb ↦₆₄* d.bw) ∗ X86WP.Heap.pointsToWords32 (S + 8192#64) x0.hs ∗ anyHeap := by
  unfold DataP
  refine comb ?_ (drop_r ?_)
  · repeat (first | exact pick_end _ | refine drop_l ?_)
  · repeat (first | exact pick_l | refine drop_l ?_)

end ConLecheX86.Prove.F9.PinsC.ReducePin
