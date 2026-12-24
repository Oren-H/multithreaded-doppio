import ConLecheX86.Prove.PinsC16.OpSpec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.Lit
import ConLecheX86.Prove.PinsC16.StrSpec
import ConLecheX86.Prove.Pins.Ref
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F1.ValBase
import Kraken.X64.Parser
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.StrSpec

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1 (GiveUpAt GiveUp bytesU line LineInv rd_at)

namespace ConLecheX86.Prove.PinsC16.Op
open ConLecheX86.Prove.Pins

def b0 : Program := ⸨prog|
pn_op:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rsi, %rbp
  leaq pn_op__field(%rip), %rax
  movzbl (%rax,%rcx), %eax
  shlq $7, %rax
  leaq 128(%rdx,%rax), %r12
  leaq pn_op__hoff(%rip), %rax
  movzwl (%rax,%rcx,2), %edx
  leaq pn_op__hlen(%rip), %rax
  movzbl (%rax,%rcx), %ecx
  leaq pn_op__lits(%rip), %rax
  addq %rax, %rdx
  callq pn_lit
  movq %rax, %rdi
  callq pn_str
  movq %rdx, %rdi
  movq %rbp, %rsi
  leaq pn_op__lits(%rip), %rdx
  addq $238, %rdx
  movl $15, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq pn_str
  movq %rdx, %rdi
  movq %rbp, %rsi
  leaq pn_op__lits(%rip), %rdx
  addq $253, %rdx
  movl $9, %ecx
  callq pn_lit
  movq %rax, %rdi
  movq %rbp, %rsi
  callq pn_blob
  movq %rax, 0(%r12)
  movq %rdx, %rdi
  movq %rbp, %rsi
  leaq pn_op__lits(%rip), %rdx
  addq $262, %rdx
  movl $12, %ecx
  callq pn_lit
  movq %rax, %rbx
  xorl %r13d, %r13d
  cmpb $93, (%rbx)
  je pn_op__prfend⸩

def b1 : Program := ⸨prog|
pn_op__prf:
  cmpq $8, %r13
  jae cl_exhausted
  movq %rbx, %rdi
  movq %rbp, %rsi
  callq pn_blob
  movq %rax, 32(%r12,%r13,8)
  addq $1, %r13
  movq %rdx, %rbx
  cmpb $44, (%rbx)
  jne pn_op__prfend
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_op__lits(%rip), %rdx
  addq $274, %rdx
  movl $2, %ecx
  callq pn_lit
  movq %rax, %rbx
  jmp pn_op__prf⸩

def b2 : Program := ⸨prog|
pn_op__prfend:
  movq %r13, 8(%r12)
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_op__lits(%rip), %rdx
  addq $276, %rdx
  movl $15, %ecx
  callq pn_lit
  movq %rax, %rbx
  xorl %r13d, %r13d
  cmpb $93, (%rbx)
  je pn_op__tpend⸩

def b3 : Program := ⸨prog|
pn_op__tp:
  cmpq $4, %r13
  jae cl_exhausted
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_op__lits(%rip), %rdx
  addq $291, %rdx
  movl $8, %ecx
  callq pn_lit
  movq %rax, %rdi
  callq pn_idname
  movq %rax, (%rsp)
  movq %rdx, %rdi
  movq %rbp, %rsi
  leaq pn_op__lits(%rip), %rdx
  addq $299, %rdx
  movl $9, %ecx
  callq pn_lit
  movq %rax, %rdi
  movq %rbp, %rsi
  callq pn_blob
  shlq $32, %rax
  orq (%rsp), %rax
  movq %rax, 96(%r12,%r13,8)
  addq $1, %r13
  movq %rdx, %rbx
  cmpb $44, 1(%rbx)
  jne pn_op__tplast
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_op__lits(%rip), %rdx
  addq $308, %rdx
  movl $3, %ecx
  callq pn_lit
  movq %rax, %rbx
  jmp pn_op__tp⸩

def b4 : Program := ⸨prog|
pn_op__tplast:
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_op__lits(%rip), %rdx
  addq $311, %rdx
  movl $2, %ecx
  callq pn_lit
  movq %rax, %rbx⸩

def b5 : Program := ⸨prog|
pn_op__tpend:
  movq %r13, 16(%r12)
  movq %rbx, %rdi
  movq %rbp, %rsi
  leaq pn_op__lits(%rip), %rdx
  addq $313, %rdx
  movl $2, %ecx
  callq pn_lit
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩ def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

/-- The header lines of an op object (`{`, the op's name, `pinName`, `proofsName`, `"pin":`). -/
def HdrLines (j : Nat) (hdr : Lines) : Prop :=
  ∃ l1 l2 l3 s2 s3, hdr = [lit "\x7b", l1, l2, l3, lit "\"pin\":"] ∧
    rdStrLine "\"op\":" "," l1 = some (opNameAt.getD j "") ∧ rdStrLine "\"pinName\":" "," l2 = some s2 ∧
    rdStrLine "\"proofsName\":" "," l3 = some s3

/-! ## The tables at `j` (pure) -/

/-- `pn_op__hoff` and `pn_op__hlen`: where op object `j`'s header literal sits in `pn_op__lits`. -/
def hoffAt : List Nat := [0, 28, 56, 84, 118, 153, 182, 210, 315, 342, 376]
def hlenAt : List Nat := [28, 28, 28, 34, 35, 29, 28, 28, 27, 34, 31]

/-- The op line of op object `j`. -/
def l1At (j : Nat) : List UInt8 := lit ("\"op\":\"" ++ opNameAt.getD j "" ++ "\",")

theorem lt11_cases {j : Nat} (hj : j < 11) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by lia

theorem tab_field {j : Nat} (hj : j < 11) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes Width.W8 (List.take 1 (List.drop j Tabs.opField)))) =
      BitVec.ofNat 64 (fieldAt.getD j 0) := by
  rcases lt11_cases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem tab_hoff {j : Nat} (hj : j < 11) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes Width.W16 (List.take 2 (List.drop (2 * j) Tabs.opHoff)))) =
      BitVec.ofNat 64 (hoffAt.getD j 0) := by
  rcases lt11_cases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem tab_hlen {j : Nat} (hj : j < 11) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes Width.W8 (List.take 1 (List.drop j Tabs.opHlen)))) =
      BitVec.ofNat 64 (hlenAt.getD j 0) := by
  rcases lt11_cases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem tab_bounds {j : Nat} (hj : j < 11) :
    hoffAt.getD j 0 + hlenAt.getD j 0 ≤ 407 ∧ hlenAt.getD j 0 ≤ 35 ∧ fieldAt.getD j 0 < 11 := by
  rcases lt11_cases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem hdr_lit {j : Nat} (hj : j < 11) :
    bytesU ((Tabs.opLits.drop (hoffAt.getD j 0)).take (hlenAt.getD j 0)) =
      [123, 10] ++ l1At j ++ [10] ++ lit "\"pinName\":" := by
  rcases lt11_cases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem hdr_l1 {j : Nat} (hj : j < 11) :
    rdStrLine "\"op\":" "," (l1At j) = some (opNameAt.getD j "") ∧ (10 : UInt8) ∉ l1At j := by
  rcases lt11_cases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-! ## The other literals (pure) -/

theorem lit8_b : bytesU ((Tabs.opLits.drop 238).take 15) = [44, 10] ++ lit "\"proofsName\":" := by
  decide +kernel
theorem lit9_b : bytesU ((Tabs.opLits.drop 253).take 9) = [44] ++ 10 :: (lit "\"pin\":" ++ [10]) := by
  decide +kernel
theorem lit10_b : bytesU ((Tabs.opLits.drop 262).take 12) = Flat [lit ",\"proofs\":["] := by decide +kernel
theorem lit11_b : bytesU ((Tabs.opLits.drop 274).take 2) = Flat [lit ","] := by decide +kernel
theorem lit12_b : bytesU ((Tabs.opLits.drop 276).take 15) = Flat [lit "],\"typePins\":["] := by decide +kernel
theorem lit13_b : bytesU ((Tabs.opLits.drop 291).take 8) = lit "\x7b\"name\":" := by decide +kernel
theorem lit14_b : bytesU ((Tabs.opLits.drop 299).take 9) = lit ",\"type\":" ++ 10 :: [] := by decide +kernel
theorem lit15_b : bytesU ((Tabs.opLits.drop 308).take 3) = Flat [lit "},"] := by decide +kernel
theorem lit16_b : bytesU ((Tabs.opLits.drop 311).take 2) = Flat [lit "}"] := by decide +kernel
theorem lit17_b : bytesU ((Tabs.opLits.drop 313).take 2) = Flat [lit "]"] := by decide +kernel

theorem nolf10 : NoLF [lit ",\"proofs\":["] := by unfold NoLF; decide +kernel
theorem nolf11 : NoLF [lit ","] := by unfold NoLF; decide +kernel
theorem nolf12 : NoLF [lit "],\"typePins\":["] := by unfold NoLF; decide +kernel
theorem nolf15 : NoLF [lit "},"] := by unfold NoLF; decide +kernel
theorem nolf16 : NoLF [lit "}"] := by unfold NoLF; decide +kernel
theorem nolf17 : NoLF [lit "]"] := by unfold NoLF; decide +kernel
theorem nolf_misc : (10 : UInt8) ∉ lit "\"pinName\":" ∧ (10 : UInt8) ∉ lit "\"proofsName\":" ∧
    (10 : UInt8) ∉ lit "\x7b\"name\":" ∧ (10 : UInt8) ∉ lit ",\"type\":" ∧ (10 : UInt8) ∉ lit "\"pin\":" ∧
    (10 : UInt8) ∉ lit "\x7b" ∧ (10 : UInt8) ∉ ([44] : List UInt8) := by decide +kernel
theorem lit_comma : lit "," = [44] := by decide +kernel
theorem lit_lbrace : lit "\x7b" = [123] := by decide +kernel

/-! ## Lines from the readers' facts (pure) -/

/-- A literal of whole lines after whole lines. -/
theorem linesAt_lit {L : List (BitVec 8)} {c len : Nat} {T : List (BitVec 8)} {ls ls' : Lines}
    (h0 : LinesAt L c ls) (hT : (L.drop c).take len = T) (hb : bytesU T = Flat ls') (hno : NoLF ls')
    (hlen : c + len ≤ L.length) : LinesAt L (c + len) (ls ++ ls') :=
  linesAt_append h0 ⟨by simp only [List.length_drop]; lia, by rw [hT, hb], hno⟩

theorem linesAt_of_take {X : List (BitVec 8)} {k n : Nat} {ls : Lines} (h : LinesAt (X.take k) n ls) :
    LinesAt X n ls := by
  obtain ⟨hn, hb, hno⟩ := h
  simp only [List.length_take] at hn
  refine ⟨by lia, ?_, hno⟩
  rw [List.take_take, Nat.min_eq_left (by lia)] at hb
  exact hb

/-- A callee's whole lines (read in a slice of the bytes from `c`) after whole lines. -/
theorem linesAt_call {L : List (BitVec 8)} {c n k : Nat} {ls ls0 : Lines} (h0 : LinesAt L c ls)
    (h1 : LinesAt ((L.drop c).take k) n ls0) : LinesAt L (c + n) (ls ++ ls0) :=
  linesAt_append h0 (linesAt_of_take h1)

theorem takeWhile_lf {A B : List UInt8} (hA : (10 : UInt8) ∉ A) : (A ++ 10 :: B).takeWhile (· != 10) = A := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.mem_cons, not_or] at hA
    have ha : a ≠ 10 := fun h => hA.1 h.symm
    simp [ha, ih hA.2]

theorem ten_not_mem_append {A B : List UInt8} (hA : (10 : UInt8) ∉ A) (hB : (10 : UInt8) ∉ B) :
    (10 : UInt8) ∉ A ++ B := by
  simp only [List.mem_append, not_or]; exact ⟨hA, hB⟩

/-- The line from a cursor: the `n` bytes without LF, then a literal that starts with `P` and a LF. -/
theorem line_parts {X : List (BitVec 8)} {n k len : Nat} {T : List (BitVec 8)} {P Q : List UInt8}
    (hno : 0x0A#8 ∉ X.take n) (hT : (X.drop n).take len = T) (hb : bytesU T = P ++ 10 :: Q)
    (hP : (10 : UInt8) ∉ P) (hk : n + len ≤ k) :
    line (X.take k) = bytesU (X.take n) ++ P := by
  have e1 : X.take k = X.take n ++ ((X.drop n).take len ++ ((X.drop n).drop len).take (k - n - len)) := by
    rw [← List.take_add, ← List.take_add]; congr 1; lia
  rw [line, e1, hT, bytesU_append, bytesU_append, hb]
  have := takeWhile_lf (B := Q ++ bytesU (((X.drop n).drop len).take (k - n - len)))
    (ten_not_mem_append (ten_not_mem_bytesU hno) hP)
  simpa only [List.append_assoc, List.cons_append] using this

theorem bytesU_length (L : List (BitVec 8)) : (bytesU L).length = L.length := by simp [bytesU]

/-- **A string read by `pn_str` (or `pn_idname`) at `c`**, followed by a literal starting with `P` and a LF:
M6's `rdStr` reads it from the line bytes `B ++ P`, leaving `P`. -/
theorem str_parts {L : List (BitVec 8)} {c n k len : Nat} {s : String} {T : List (BitVec 8)}
    {P Q : List UInt8}
    (hs : rdStr (line ((L.drop c).take k)) = some (s, (line ((L.drop c).take k)).drop n))
    (hno : 0x0A#8 ∉ ((L.drop c).take k).take n) (hn : n ≤ k)
    (hT : (L.drop (c + n)).take len = T) (hb : bytesU T = P ++ 10 :: Q) (hP : (10 : UInt8) ∉ P)
    (hk : n + len ≤ k) (hL : c + k ≤ L.length) :
    rdStr (bytesU ((L.drop c).take n) ++ P) = some (s, P) ∧ (10 : UInt8) ∉ bytesU ((L.drop c).take n) ∧
      (bytesU ((L.drop c).take n)).length = n := by
  have hno' : 0x0A#8 ∉ (L.drop c).take n := by
    rwa [List.take_take, Nat.min_eq_left hn] at hno
  have hT' : ((L.drop c).drop n).take len = T := by rw [List.drop_drop]; exact hT
  have hl := line_parts hno' hT' hb hP hk
  have hlen : (bytesU ((L.drop c).take n)).length = n := by
    rw [bytesU_length, List.length_take, List.length_drop]; lia
  rw [hl] at hs
  refine ⟨?_, ten_not_mem_bytesU hno', hlen⟩
  rw [hs, List.drop_left' hlen]

/-! ## M6's interning, step by step (pure) -/

theorem mapM_snoc {α β : Type} {f : α → SB β} {as : List α} {st st1 st2 : Store} {bs : List β} {a : α} {b : β}
    (h1 : as.mapM f st = some (bs, st1)) (h2 : f a st1 = some (b, st2)) :
    (as ++ [a]).mapM f st = some (bs ++ [b], st2) := by
  rw [List.mapM_append]
  change ((as.mapM f) >>= fun x => ([a].mapM f) >>= fun y => pure (x ++ y)) st = _
  rw [sb_bind_of h1, List.mapM_cons, List.mapM_nil]
  change ((f a >>= fun y => (pure [y] : SB (List β))) >>= fun y => pure (bs ++ y)) st1 = _
  rw [sb_bind_of (x := f a >>= fun y => (pure [y] : SB (List β))) (a := [b]) (st1 := st2)
    (by rw [sb_bind_of h2]; rfl)]
  rfl

theorem mapM_nil_sb {α β : Type} {f : α → SB β} (st : Store) : ([] : List α).mapM f st = some ([], st) := rfl

theorem getD_set_eq {ws : List (BitVec 64)} {q : Nat} {v : BitVec 64} (h : q < ws.length) :
    (ws.set q v).getD q 0 = v := by
  simp [List.getD_eq_getElem?_getD, h]

theorem pack_or {hn hb : Nat} (hh : hn < 2 ^ 32) :
    (BitVec.ofNat 64 hb <<< 32) ||| BitVec.ofNat 64 hn = pack hn hb := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, pack, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := hn) (by lia), Nat.shiftLeft_eq]
  have e64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := Nat.pow_add 2 32 32
  have e1 : hb % 2 ^ 64 * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * (hb % 2 ^ 32) := by
    rw [e64, Nat.mul_mod_mul_right, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _), Nat.mul_comm]
  rw [e1, ← Nat.two_pow_add_eq_or_of_lt hh]
  have := Nat.mod_add_div hb (2 ^ 32)
  lia

/-! ## The op block's words (pure) -/

theorem r12_eq (a : BitVec 64) {j : Nat} (hj : j < 11) :
    a + BitVec.ofNat 64 (fieldAt.getD j 0) <<< 7 + 128#64 = a + BitVec.ofNat 64 (8 * opBlock (fieldAt.getD j 0)) := by
  rw [BitVec.add_assoc]
  congr 1
  rcases lt11_cases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

variable [XHost]

/-! ## The cut table -/

/-- The frame's saved words (at `r + 8` .. `r + 40`, `r` the frame's `rsp`) and the slot at `r` (`Sl`: free, or
a type pin's name handle in the type-pin loop). -/
def Frm (ra : Int64) (t : MachineData) (r : BitVec 64) (Sl : SepProp) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ Sl

/-! ## Calls from the frame: the callees' room and the lent bytes -/

omit [XHost] in
/-- The bytes from `c` on, `k` of them, split out of a read-only list. -/
theorem ro_mid (a : BitVec 64) (L : List (BitVec 8)) {c k : Nat} (hc : c + k ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take c) ∗ (((a + BitVec.ofNat 64 c) ↦ᵣ (L.drop c).take k) ∗
      ((a + BitVec.ofNat 64 c + BitVec.ofNat 64 k) ↦ᵣ (L.drop c).drop k)) := by
  conv => lhs; rw [← List.take_append_drop c L, ← List.take_append_drop k (L.drop c)]
  rw [pointsToBytesRO_append, pointsToBytesRO_append, List.length_take, List.length_take, List.length_drop,
    Nat.min_eq_left (by lia), Nat.min_eq_left (by lia)]

omit [XHost] in
/-- The callees' room of `Rm` bytes below the frame's `rsp` `r`, as a call of reservation `d` uses it: its return
cell, its reservation, the rest. -/
theorem room_call (r : BitVec 64) {Rm d : Nat} (hd : 8 + d ≤ Rm) (hG : Rm < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 Rm) Rm =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 8#64 - BitVec.ofNat 64 d) d ∗
        memRegion (r - BitVec.ofNat 64 Rm) (Rm - 8 - d)) := by
  rw [memRegion_split_top (n := 8) (by lia) hG]
  have e1 : r - BitVec.ofNat 64 Rm = (r - 8#64) - BitVec.ofNat 64 (Rm - 8) := by
    have : BitVec.ofNat 64 Rm = BitVec.ofNat 64 (Rm - 8) + 8#64 := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel (by lia)]
    rw [this]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, memRegion_split_top (r := r - 8#64) (n := d) (d := Rm - 8) (by lia) (by lia)]

/-- The stack of a callee of reservation `d` called from the frame's `rsp` `r`. -/
theorem stack_call {r : BitVec 64} {Rm d : Nat} (hd : 8 + d ≤ Rm) (hG : Rm < 2 ^ 64)
    (hr : RdOK (r - BitVec.ofNat 64 Rm) Rm) (hw : WrOK (r - BitVec.ofNat 64 Rm) Rm) :
    StackAt d (r - 8#64) := by
  have ho : ((r - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 Rm)).toNat = Rm - 8 - d := by
    have e : (r - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 Rm) = BitVec.ofNat 64 (Rm - 8 - d) := by
      have : BitVec.ofNat 64 Rm = BitVec.ofNat 64 (Rm - 8 - d) + BitVec.ofNat 64 d + 8#64 := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 1; lia
      rw [this]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e, BitVec.toNat_ofNat]; lia
  exact ⟨hr.within (by lia), hw.within (by lia)⟩

omit [XHost] in
theorem add_ofNat_sub (p : BitVec 64) {c m : Nat} (h : c ≤ m) :
    p + BitVec.ofNat 64 c + BitVec.ofNat 64 (m - c) = p + BitVec.ofNat 64 m := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h]

omit [XHost] in
/-- The weakening of an end's memory to the caller's frame. -/
theorem any_weak {A F : SepProp} {m : DataMem} (h : m ⊨ anyHeap ∗ (A ∗ F)) : m ⊨ anyHeap ∗ F :=
  h.mono (by rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _))

/-- Weakening of the memory assertion, as an entailment. -/
theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (k : X86WP.wpS p Q E s (SepProp.Satisfies P')) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  X86WP.wpS_conseq (fun _ hm => SepProp.Satisfies.mono h hm) k

/-- The address of the op literals. -/
abbrev litsA : BitVec 64 := (Kraken.Labels.label! "pn_op__lits").toBitVec

/-- **A call of `pn_lit`** from the frame: the bytes from the cursor `p + c` to the end `p + m` and the literal
`(off, len)` of `pn_op__lits` lent; it returns only when the literal is the next `len` bytes, `rax` after them. -/
theorem wpS_lit {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {Rm dL : Nat}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "pn_lit").toBitVec)
    (hc : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit")) (hd : 8 + dL ≤ Rm) (hRm : Rm < 2 ^ 64)
    {p : BitVec 64} {L : List (BitVec 8)} {m c off len : Nat}
    (hP : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm ∗
      ((p ↦ᵣ L) ∗ (litsA ↦ᵣ Tabs.opLits) ∗ F))
    (hcm : c ≤ m) (hmL : m ≤ L.length) (hL : L.length < 2 ^ 64) (hol : off + len ≤ 407)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 c) (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 m)
    (hdx : s.regs.rdx.toBitVec = litsA + BitVec.ofNat 64 off) (hcx : s.regs.rcx.toBitVec.toNat = len)
    (hrL : RdOK p m) (hrT : RdOK litsA 407)
    (hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm)
    (hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm)
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hret : ∀ s' : MachineData, (L.drop c).take len = (Tabs.opLits.drop off).take len → c + len ≤ m →
      s'.regs.rax.toBitVec = p + BitVec.ofNat 64 (c + len) →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm ∗
        ((p ↦ᵣ L) ∗ (litsA ↦ᵣ Tabs.opLits) ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hLc : c + (m - c) ≤ L.length := by lia
  have hTl : off + len ≤ Tabs.opLits.length := by rw [Tabs.opLits_length]; exact hol
  have hTlen : ((Tabs.opLits.drop off).take len).length = len := by
    simp only [List.length_take, List.length_drop]; lia
  have hDlen : ((L.drop c).take (m - c)).length = m - c := by
    simp only [List.length_take, List.length_drop]; lia
  refine wpS_callHe (x := (⟨p + BitVec.ofNat 64 c, (L.drop c).take (m - c), litsA + BitVec.ofNat 64 off,
      (Tabs.opLits.drop off).take len⟩ : Lit.Args))
    (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) (Rm - 8 - dL) ∗ (p ↦ᵣ L.take c) ∗
      ((p + BitVec.ofNat 64 c + BitVec.ofNat 64 (m - c)) ↦ᵣ (L.drop c).drop (m - c)) ∗
      (litsA ↦ᵣ Tabs.opLits.take off) ∗
      ((litsA + BitVec.ofNat 64 off + BitVec.ofNat 64 len) ↦ᵣ (Tabs.opLits.drop off).drop len) ∗ F)
    htgt hc (by lia) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine entails_trans hP ?_
    rw [room_call _ hd hRm, ro_mid p L hLc, ro_mid litsA Tabs.opLits hTl]
    simp only [Lit.litC, Reg64s.get64]
    xent
  · refine ⟨hdi, ?_, ?_, hdx, ?_, ?_⟩
    · show s.regs.rsi.toBitVec = p + BitVec.ofNat 64 c + BitVec.ofNat 64 ((L.drop c).take (m - c)).length
      rw [hDlen, add_ofNat_sub p hcm, hsi]
    · show ((L.drop c).take (m - c)).length < 2 ^ 64
      rw [hDlen]; lia
    · show s.regs.rcx.toBitVec.toNat = ((Tabs.opLits.drop off).take len).length
      rw [hcx, hTlen]
    · show ((Tabs.opLits.drop off).take len).length < 2 ^ 32
      rw [hTlen]; lia
  · intro s' hres
    obtain ⟨hpre, hrax, -⟩ := hres
    obtain ⟨u, hu⟩ := hpre
    have hu' : (Tabs.opLits.drop off).take len ++ u = (L.drop c).take (m - c) := hu
    have hle : len ≤ m - c := by
      have := congrArg List.length hu'
      simp only [List.length_append, hDlen, hTlen] at this; lia
    have htk : (L.drop c).take len = (Tabs.opLits.drop off).take len := by
      have := congrArg (List.take len) hu'
      rw [List.take_left' hTlen, List.take_take, Nat.min_eq_left hle] at this
      exact this.symm
    have hrax' : s'.regs.rax.toBitVec = p + BitVec.ofNat 64 (c + len) := by
      have : (afterCall s s').regs.rax.toBitVec = _ := hrax
      simp only [afterCall] at this
      rw [this, hTlen, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine wpS_ent ?_ (hret s' htk (by lia) hrax')
    rw [room_call _ hd hRm, ro_mid p L hLc, ro_mid litsA Tabs.opLits hTl]
    simp only [Lit.litC, Reg64s.get64]
    xent
  · intro ra a' s' he hm
    exact hend ra a' s' he (any_weak (A := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) (Rm - 8 - dL) ∗
      (p ↦ᵣ L.take c) ∗ ((p + BitVec.ofNat 64 c + BitVec.ofNat 64 (m - c)) ↦ᵣ (L.drop c).drop (m - c)) ∗
      (litsA ↦ᵣ Tabs.opLits.take off) ∗
      ((litsA + BitVec.ofNat 64 off + BitVec.ofNat 64 len) ↦ᵣ (Tabs.opLits.drop off).drop len))
      (hm.mono (by xent)))
  · refine ⟨?_, ?_⟩
    · show RdOK (p + BitVec.ofNat 64 c) ((L.drop c).take (m - c)).length
      rw [hDlen]; exact hrL.sub c (m - c) (by lia)
    · show RdOK (litsA + BitVec.ofNat 64 off) ((Tabs.opLits.drop off).take len).length
      rw [hTlen]; exact hrT.sub off len hol
  · exact stack_call hd hRm hsr hsw

theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} (off : Nat) (w : Width)
    (h : P ⊢ (a ↦ᵣ L) ∗ F) (hoff : off + w.bytes ≤ L.length) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 off)
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w (wordOfBytes w ((L.drop off).take w.bytes)) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  k (rd_at off w h hoff haddr)

omit [XHost] in
theorem len_take_drop {L : List (BitVec 8)} {c k : Nat} (h : c + k ≤ L.length) : ((L.drop c).take k).length = k := by
  simp only [List.length_take, List.length_drop]; lia

/-- **A call of `pn_str`** from the frame: the `k` bytes from the cursor `p + c` and the string reader's cells of
`Env` lent; it returns only when M6's `rdStr` reads a string there; the slot then holds `p + c + 1` and `rax`. -/
theorem wpS_str {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {Rm dS : Nat}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "pn_str").toBitVec)
    (hc : Str.pnStrC.Meets dS (Kraken.Labels.label! "pn_str")) (hd : 8 + dS ≤ Rm) (hRm : Rm < 2 ^ 64)
    {p : BitVec 64} {L : List (BitVec 8)} {c k : Nat} {S : BitVec 64} {e : Env}
    (hP : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm ∗ ((p ↦ᵣ L) ∗ EnvCells S e ∗ F))
    (hck : c + k ≤ L.length) (hLI : LineInv ((L.drop c).take k)) (hS : s.regs.r14.toBitVec = S)
    (he : EnvOK e) (hea : EnvAcc S e)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 c) (hrL : RdOK (p + BitVec.ofNat 64 c) k)
    (hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm)
    (hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm)
    (h2176 : RdOK (S + 2176#64) 8)
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hret : ∀ (s' : MachineData) (n : Nat) (str : String),
      rdStr (line ((L.drop c).take k)) = some (str, (line ((L.drop c).take k)).drop n) → n ≤ k →
      0x0A#8 ∉ ((L.drop c).take k).take n → s'.regs.rdx.toBitVec = p + BitVec.ofNat 64 c + BitVec.ofNat 64 n →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) Rm ∗
        ((p ↦ᵣ L) ∗ EnvCells S { e with slot := [p + BitVec.ofNat 64 c + 1#64, s'.regs.rax.toBitVec] } ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  obtain ⟨⟨hsc, -⟩, hsl2, hbuf, -⟩ := he
  obtain ⟨w0, w1, hsl⟩ : ∃ w0 w1, e.slot = [w0, w1] := by
    match h : e.slot, hsl2 with
    | [w0, w1], _ => exact ⟨w0, w1, rfl⟩
  obtain ⟨-, -, -, hws, hrb, hwb, hrc, -⟩ := hea
  have hXl := len_take_drop hck
  refine wpS_callHe (x := (⟨⟨p + BitVec.ofNat 64 c, (L.drop c).take k, S, w0, w1, e.sbase, e.sbuf⟩, e.cap⟩ : Str.Args))
    (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) (Rm - 8 - dS) ∗ (p ↦ᵣ L.take c) ∗
      ((p + BitVec.ofNat 64 c + BitVec.ofNat 64 k) ↦ᵣ (L.drop c).drop k) ∗ ((S + 840#64) ↦₆₄ e.W) ∗
      ScratchCells e.W e.scr ∗ LitCell S e.lr ∗ F)
    htgt hc (by lia) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine entails_trans hP ?_
    rw [room_call _ hd hRm, ro_mid p L hck]
    simp only [Str.pnStrC, Str.cells, EnvCells, hsl, Reg64s.get64]
    xent
  · exact ⟨hdi, hS, hLI, hbuf.1, hbuf.2.2, hbuf.2.1⟩
  · intro s' hres
    obtain ⟨n, str, hrd, hn, hlf, hdx, -, -⟩ := hres
    have hdx' : s'.regs.rdx.toBitVec = p + BitVec.ofNat 64 c + BitVec.ofNat 64 n := by
      have : (afterCall s s').regs.rdx.toBitVec = _ := hdx
      simpa only [afterCall] using this
    refine wpS_ent ?_ (hret s' n str hrd (by rw [hXl] at hn; exact hn) hlf hdx')
    rw [room_call _ hd hRm, ro_mid p L hck]
    simp only [Str.pnStrC, Str.cells, EnvCells, Reg64s.get64, afterCall]
    xent
  · intro ra a' s' he hm
    exact hend ra a' s' he (any_weak (A := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 Rm) (Rm - 8 - dS) ∗
      (p ↦ᵣ L.take c) ∗ ((p + BitVec.ofNat 64 c + BitVec.ofNat 64 k) ↦ᵣ (L.drop c).drop k) ∗
      ((S + 840#64) ↦₆₄ e.W) ∗ ScratchCells e.W e.scr ∗ LitCell S e.lr) (hm.mono (by xent)))
  · refine ⟨?_, hrc, hrb, hws, ?_, h2176⟩
    · show RdOK (p + BitVec.ofNat 64 c) ((L.drop c).take k).length
      rw [hXl]; exact hrL
    · show WrOK e.sbase e.cap
      exact hwb
  · exact stack_call hd hRm hsr hsw

/-- The address of `pn_blob`'s literals. -/
abbrev blA : BitVec 64 := (Kraken.Labels.label! "pn_blob__lits").toBitVec

/-- The address of `pn_idname`'s class table. -/
abbrev idA : BitVec 64 := (Kraken.Labels.label! "pn_idname__cls").toBitVec

/-! ## Calls from a cut's memory -/

omit [XHost] in
theorem slice_len {L : List (BitVec 8)} {c k : Nat} (h : c + k ≤ L.length) : ((L.drop c).take k).length = k := by
  simp only [List.length_take, List.length_drop]; lia

omit [XHost] in
theorem slice_get {L : List (BitVec 8)} {c k i : Nat} (hi : i < k) : ((L.drop c).take k)[i]? = L[c + i]? := by
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]

omit [XHost] in
/-- The bytes from a cursor `c ≤ m` to 16 past the end: a line (the sentinel). -/
theorem lineInv_slice {L : List (BitVec 8)} {m c : Nat} (hE : EndInv L m) (hc : c ≤ m) :
    LineInv ((L.drop c).take (m + 16 - c)) := by
  obtain ⟨h16, hlf, h64⟩ := hE
  have hl := slice_len (L := L) (c := c) (k := m + 16 - c) (by lia)
  refine ⟨⟨m - c, ?_, by lia⟩, by lia⟩
  rw [slice_get (by lia), Nat.add_sub_cancel' hc, hlf]

omit [XHost] in
/-- The same bytes with the slice end at `m - c`. -/
theorem endInv_slice {L : List (BitVec 8)} {m c : Nat} (hE : EndInv L m) (hc : c ≤ m) :
    EndInv ((L.drop c).take (m + 16 - c)) (m - c) := by
  obtain ⟨h16, hlf, h64⟩ := hE
  have hl := slice_len (L := L) (c := c) (k := m + 16 - c) (by lia)
  refine ⟨by lia, ?_, by lia⟩
  rw [slice_get (by lia), Nat.add_sub_cancel' hc, hlf]

/-- A callee's give-up is the frame's (the call's entry keeps `r14`, `r15` and the machine constants). -/
theorem giveUp_call {t s s' : MachineData} {ra a : Int64} (hg : GiveUpAt (callEntry s ra).noMem a s'.noMem)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hk : Kept t s) :
    GiveUpAt t.noMem a s'.noMem := by
  obtain ⟨g, a14, a15, adf, ak1, ak2, ak3, ak4⟩ := hg
  obtain ⟨k1, k2, k3, k4⟩ := hk
  refine ⟨g, a14.trans ?_, a15.trans ?_, adf, ak1.trans k1, ak2.trans k2, ak3.trans k3, ak4.trans k4⟩
  · simp only [callEntry, Reg64s.set64]; exact h14
  · simp only [callEntry, Reg64s.set64]; exact h15

omit [XHost] in
theorem envKeepB_trans {a b c : Env} (h1 : EnvKeepB a b) (h2 : EnvKeepB b c) : EnvKeepB a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

omit [XHost] in
theorem envKeepB_of_keep {a b : Env} (h : EnvKeep a b) : EnvKeepB a b :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem envAcc_keepB {S : BitVec 64} {a b : Env} (h : EnvAcc S a) (hk : EnvKeepB a b) : EnvAcc S b := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  exact ⟨e1, k1 ▸ e2, k1 ▸ e3, e4, e5, k5 ▸ k2 ▸ e6, e7, e8⟩

/-! ## The frame's registers through a region -/

omit [XHost] in
/-- The prologue's room below the four pushes: the slot at the frame's `rsp`, the callees' room below it. -/
theorem prologue_split (r : BitVec 64) {G : Nat} (hG : G + 16 < 2 ^ 64) :
    memRegion (r - 32#64 - BitVec.ofNat 64 (G + 16)) (G + 16) =
      memRegion (r - 40#64) 8 ∗ memRegion (r - 40#64 - BitVec.ofNat 64 (G + 8)) (G + 8) := by
  rw [memRegion_split_top (r := r - 32#64) (n := 8) (by lia) hG]
  have e1 : r - 32#64 - BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 32#64 - BitVec.ofNat 64 (G + 16) = r - 40#64 - BitVec.ofNat 64 (G + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [e1, e2, show G + 16 - 8 = G + 8 by lia]

omit [XHost] in
/-- The frame's words as the prologue's pushes leave them (`r` the entry's `rsp`). -/
theorem frm_entry (r : BitVec 64) (ra : Int64) (t : MachineData) (Sl : SepProp) :
    Frm ra t (r - 40#64) Sl = (r ↦₆₄ ra.toBitVec) ∗ ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ Sl := by
  have e1 : r - 40#64 + 40#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 40#64 + 32#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 40#64 + 24#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 40#64 + 16#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 40#64 + 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Frm, e1, e2, e3, e4, e5]

/-! ## Loads and stores in a cut's memory -/

omit [XHost] in
theorem add_ofNat_add (p : BitVec 64) (c n : Nat) :
    p + BitVec.ofNat 64 c + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (c + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [XHost] in
/-- A string's bytes hold no LF, and the slice's sentinel is a LF: the string ends before the end. -/
theorem cur_le {L : List (BitVec 8)} {m c n : Nat} (hE : EndInv L m) (hc : c ≤ m)
    (hno : 0x0A#8 ∉ ((L.drop c).take (m + 16 - c)).take n) : c + n ≤ m := by
  obtain ⟨h16, hlf, -⟩ := hE
  rcases Nat.lt_or_ge (m - c) n with h | h
  · exfalso
    apply hno
    have hlt : m - c < (((L.drop c).take (m + 16 - c)).take n).length := by
      simp only [List.length_take, List.length_drop]; lia
    have hg : (((L.drop c).take (m + 16 - c)).take n)[m - c]? = some 0x0A#8 := by
      rw [List.getElem?_take_of_lt h, slice_get (by lia), Nat.add_sub_cancel' hc, hlf]
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
    rw [← hg]
    exact List.getElem_mem hlt
  · lia

/-- A fact of the state, named for the rest of the WP. -/
theorem wpS_with {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {P : MachineData → Prop} (h : P s) (k : P s → wpS p Q E s M) : wpS p Q E s M :=
  k h

/-! ## The stack slot `(%rsp)` of the type-pin loop -/

omit [XHost] in
/-- The address of word `k + i` of an op block (`r12` its first word, `r13 = i`). -/
theorem slot_ea {rp r12 r13 off : BitVec 64} {b i k : Nat} (hr : r12 = rp + BitVec.ofNat 64 (8 * b))
    (h13 : r13.toNat = i) (ho : off.toNat = 8 * k) (_hb : b + k + i < 2 ^ 60) :
    r12 + r13 * 8#64 + off = rp + BitVec.ofNat 64 (8 * (b + k + i)) := by
  subst hr
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem r13_succ {r : BitVec 64} {i : Nat} (h : r.toNat = i) (hi : i < 8) : (r + 1#64).toNat = i + 1 := by
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The address of word `k` of an op block (`r12` its first word). -/
theorem blk_ea {rp r12 off : BitVec 64} {b k : Nat} (hr : r12 = rp + BitVec.ofNat 64 (8 * b))
    (ho : off.toNat = 8 * k) (_hb : b + k < 2 ^ 60) : r12 + off = rp + BitVec.ofNat 64 (8 * (b + k)) := by
  subst hr
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem bv_eq_ofNat {r : BitVec 64} {i : Nat} (h : r.toNat = i) : r = BitVec.ofNat 64 i := by
  subst h
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- A word of the frame (`r` the frame's `rsp`, `k ≤ 40`) may be read. -/
theorem rd_frame {r : BitVec 64} {G k : Nat} (h : RdOK (r - BitVec.ofNat 64 (G + 8)) (G + 56)) (hk : k ≤ 40) :
    RdOK (r + BitVec.ofNat 64 k) 8 := by
  have h1 := h.sub (G + 8 + k) 8 (by lia)
  have e : r - BitVec.ofNat 64 (G + 8) + BitVec.ofNat 64 (G + 8 + k) = r + BitVec.ofNat 64 k := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rwa [e] at h1

omit [XHost] in
theorem add48 (r : BitVec 64) : r + 48#64 = r + 40#64 + 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-! ## The return -/

omit [XHost] in
/-- The callee's room at the return, cut as the prologue's pushes and `subq $8` cut it. -/
theorem ret_split (r : BitVec 64) {G : Nat} (hD : G + 48 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (G + 48)) (G + 48) =
      memRegion (r - 40#64 - BitVec.ofNat 64 (G + 8)) (G + 8) ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
          memRegion (r - 8#64) 8)))) := by
  have e0 : r - BitVec.ofNat 64 (G + 48) = r - 40#64 - BitVec.ofNat 64 (G + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have e1 : r - 40#64 - BitVec.ofNat 64 (G + 8) + BitVec.ofNat 64 (G + 8) = r - 40#64 :=
    BitVec.sub_add_cancel _ _
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e0, show G + 48 = (G + 8) + (8 + (8 + (8 + (8 + 8)))) by lia,
    memRegion_split _ (G + 8) _ (by lia), e1,
    memRegion_split _ 8 _ (by lia), e2,
    memRegion_split _ 8 _ (by lia), e3,
    memRegion_split _ 8 _ (by lia), e4,
    memRegion_split _ 8 _ (by lia), e5]

/-! ## The whole function -/

end ConLecheX86.Prove.PinsC16.Op
