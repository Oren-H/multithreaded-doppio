import ConLecheX86.Prove.PinsC16.Spec
import ConLecheX86Text.Pins1b
import ConLecheX86Text.Checker3C16
import X86WP.Heap.LendContract
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Pins.Variant

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.PinsC16.Variant
open ConLecheX86.Prove.Pins ConLecheX86.Prove.Pins.Variant

open ConLecheX86.Prove.PinsC16

def b0 : Program := ⸨prog|
pn_variant:
  movq 848(%r14), %rax
  cmpq %rax, %rdi
  jae pn_variant__new
  shlq $11, %rdi
  movq 840(%r14), %rax
  leaq 0(%rax,%rdi), %rax
  retq⸩

def b1 : Program := ⸨prog|
pn_variant__new:
  jne pn_variant__none
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %r13
  movq 856(%r14), %rbx
  movq 1424(%r14), %rcx
  subq %rbx, %rcx
  jb pn_variant__end
  cmpq $8, %rcx
  jb pn_variant__end
  subq $8, %rcx
  movq 1416(%r14), %rsi
  movq (%rsi,%rbx), %rbp
  cmpq %rcx, %rbp
  ja pn_variant__end
  cmpq $8, %r13
  jae cl_exhausted
  cmpq $4194288, %rbp
  ja cl_exhausted
  leaq 8(%rsi,%rbx), %rsi
  movq 840(%r14), %rdi
  addq $2097152, %rdi
  movq %rbp, %rcx
  shrq $3, %rcx
  xorl %edx, %edx
  testq %rcx, %rcx
  je pn_variant__tail⸩

def b2 : Program := ⸨prog|
pn_variant__q:
  movq (%rsi,%rdx,8), %r8
  movq %r8, (%rdi,%rdx,8)
  addq $1, %rdx
  cmpq %rcx, %rdx
  jne pn_variant__q⸩

def b3 : Program := ⸨prog|
pn_variant__tail:
  leaq 0(,%rcx,8), %rdx
  cmpq %rbp, %rdx
  je pn_variant__copied⸩

def b4 : Program := ⸨prog|
pn_variant__b:
  movzbl (%rsi,%rdx), %r8d
  movb %r8b, (%rdi,%rdx)
  addq $1, %rdx
  cmpq %rbp, %rdx
  jne pn_variant__b⸩

def b5 : Program := ⸨prog|
pn_variant__copied:
  movb $10, (%rdi,%rbp)
  movq %r13, %rax
  shlq $11, %rax
  movq 840(%r14), %r12
  leaq 0(%r12,%rax), %r12
  movq %rdi, %rsi
  leaq (%rdi,%rbp), %rdx
  movq %r12, %rdi
  callq pn_dump
  leaq 1(%r13), %rax
  movq %rax, 848(%r14)
  leaq 8(%rbx,%rbp), %rax
  movq %rax, 856(%r14)
  movq %r12, %rax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b6 : Program := ⸨prog|
pn_variant__end:
  xorl %eax, %eax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def b7 : Program := ⸨prog|
pn_variant__none:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

/-! ## The ghost values of the parse path -/

/-- The slice length at the cursor: the 8-byte little-endian word at `next`. -/
def Lx (x : VarArgs) : Nat := u64le x.ps.buf x.ps.next

/-! ## Values -/

theorem bitsOf_get (buf : ByteArray) (j : Nat) (h : j < (bitsOf buf).length) :
    ((bitsOf buf)[j]).toNat = (buf.get! j).toNat := by
  have h' : j < buf.data.size := by rw [bitsOf_length] at h; exact h
  simp only [bitsOf, List.getElem_map, Array.getElem_toList]
  show _ = (buf.data[j]!).toNat
  rw [getElem!_pos buf.data j h']
  rfl

theorem u64le_gen (buf : ByteArray) : ∀ (n o : Nat), o + n ≤ buf.size →
    (List.range n).foldr (fun i acc => acc * 256 + (buf.get! (o + i)).toNat) 0 =
      leNat (((bitsOf buf).drop o).take n)
  | 0, o, _ => by simp
  | n + 1, o, h => by
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    have e : (fun (i : Nat) (acc : Nat) => acc * 256 + (buf.get! (o + (i + 1))).toNat) =
        (fun (i : Nat) (acc : Nat) => acc * 256 + (buf.get! ((o + 1) + i)).toNat) := by
      funext i acc; rw [show o + (i + 1) = (o + 1) + i by omega]
    have ho : o < (bitsOf buf).length := by rw [bitsOf_length]; omega
    simp only [Nat.succ_eq_add_one]
    rw [e, u64le_gen buf n (o + 1) (by omega), List.drop_eq_getElem_cons ho, List.take_succ_cons,
      leNat_cons, bitsOf_get buf o ho]
    simp only [Nat.add_zero]
    omega

theorem u64le_eq (buf : ByteArray) (o : Nat) (h : o + 8 ≤ buf.size) :
    u64le buf o = leNat (((bitsOf buf).drop o).take 8) := u64le_gen buf 8 o h

theorem wob64_u64le (buf : ByteArray) (o : Nat) (h : o + 8 ≤ buf.size) :
    wordOfBytes .W64 (((bitsOf buf).drop o).take 8) = BitVec.ofNat 64 (u64le buf o) := by
  have hl : (((bitsOf buf).drop o).take 8).length = 8 := by
    rw [List.length_take, List.length_drop, bitsOf_length]; omega
  apply BitVec.eq_of_toNat_eq
  rw [toNat_wordOfBytes (by rw [hl]; decide), BitVec.toNat_ofNat, u64le_eq buf o h, Nat.mod_eq_of_lt]
  have := leNat_lt (((bitsOf buf).drop o).take 8)
  rw [hl] at this
  exact this

/-- The load of the slice length (`movq (%rsi,%rbx), %rbp`): the length word as `u64le`. -/
theorem rd_len {P F : SepProp} {a ea : BitVec 64} {buf : ByteArray} {n : Nat}
    (h : P ⊢ (a ↦ᵣ bitsOf buf) ∗ F) (hk : ea = a + BitVec.ofNat 64 n) (hn : n + 8 ≤ buf.size) :
    X86WP.MemRd (Satisfies P) ea .W64 (BitVec.ofNat 64 (u64le buf n)) := by
  subst hk
  rw [← wob64_u64le buf n hn]
  exact MemRd.of_bytesRO_at h (by rw [bitsOf_length]; exact hn)

theorem u64le_lt (buf : ByteArray) (o : Nat) (h : o + 8 ≤ buf.size) : u64le buf o < 2 ^ 64 := by
  have hl : (((bitsOf buf).drop o).take 8).length = 8 := by
    rw [List.length_take, List.length_drop, bitsOf_length]; omega
  have := leNat_lt (((bitsOf buf).drop o).take 8)
  rw [hl] at this
  rw [u64le_eq buf o h]; exact this

/-- An unsigned `r < n` that is true: `r.toNat < n`. -/
theorem ult_true {r : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : r.ult (BitVec.ofNat 64 n) = true) :
    r.toNat < n := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
  rw [Nat.mod_eq_of_lt hn] at h; exact h

theorem ult_false {r : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : r.ult (BitVec.ofNat 64 n) = false) :
    n ≤ r.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h
  rw [Nat.mod_eq_of_lt hn] at h; exact h

/-- An unsigned `a - b < c` that is true, `b ≤ a`: `a - b < c`. -/
theorem ult_sub_true {a b c : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) (hc : c < 2 ^ 64)
    (h : BitVec.ult (BitVec.ofNat 64 a - BitVec.ofNat 64 b) (BitVec.ofNat 64 c) = true) : a - b < c := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hc] at h
  omega

theorem shl11 {r : BitVec 64} {k : Nat} (h : r.toNat = k) (_hk : k < 8) :
    r <<< 11 = BitVec.ofNat 64 (2048 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h, Nat.shiftLeft_eq]
  omega

theorem shr3 {L : Nat} (hL : L < 2 ^ 64) : (BitVec.ofNat 64 L >>> 3).toNat = L / 8 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, Nat.shiftRight_eq_div_pow]

/-- The slice fits: `L ≤ size - next - 8` unsigned. -/
theorem fit_of {a b c : Nat} (ha : a < 2 ^ 64) (hb : b + 8 ≤ a) (hc : c < 2 ^ 64)
    (h : BitVec.ult (BitVec.ofNat 64 a - BitVec.ofNat 64 b - 8#64) (BitVec.ofNat 64 c) = false) :
    b + 8 + c ≤ a := by
  have e : (BitVec.ofNat 64 a - BitVec.ofNat 64 b - 8#64).toNat = a - b - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    omega
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, e, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc] at h
  omega

theorem nofit_of {a b c : Nat} (ha : a < 2 ^ 64) (hb : b + 8 ≤ a) (hc : c < 2 ^ 64)
    (h : BitVec.ult (BitVec.ofNat 64 a - BitVec.ofNat 64 b - 8#64) (BitVec.ofNat 64 c) = true) :
    a < b + 8 + c := by
  have e : (BitVec.ofNat 64 a - BitVec.ofNat 64 b - 8#64).toNat = a - b - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    omega
  simp only [BitVec.ult, decide_eq_true_eq, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at h
  omega

/-- A constant `c < 2^64` is not below `r` unsigned: `r.toNat ≤ c`. -/
theorem ult_const_false {r : BitVec 64} {c : Nat} (hc : c < 2 ^ 64) (h : (BitVec.ofNat 64 c).ult r = false) :
    r.toNat ≤ c := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at h
  exact h

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-! ## The model's answers -/

theorem slice_short {buf : ByteArray} {o : Nat} (h : buf.size < o + 8) : sliceAt buf o = none := by
  unfold sliceAt; rw [ite_eq_right (by omega)]

theorem slice_long {buf : ByteArray} {o : Nat} (h1 : o + 8 ≤ buf.size) (h : buf.size < o + 8 + u64le buf o) :
    sliceAt buf o = none := by
  unfold sliceAt; rw [ite_eq_left h1, ite_eq_right (by omega)]

theorem slice_ok {buf : ByteArray} {o : Nat} (h : o + 8 + u64le buf o ≤ buf.size) :
    sliceAt buf o = some (u64le buf o) := by
  unfold sliceAt; rw [ite_eq_left (by omega), ite_eq_left h]

/-! ## PNBUF during the copy -/

theorem bytesW_wob64 (bs : List (BitVec 8)) (hl : bs.length = 8) : bytesW .W64 (wordOfBytes .W64 bs) = bs := by
  obtain ⟨v, hv⟩ := bytesW_W64_surj bs hl
  rw [← hv, wordOfBytes_bytesW]

theorem bytesW_wob8 (bs : List (BitVec 8)) (k : Nat) (hk : k < bs.length) :
    bytesW .W8 (wordOfBytes .W8 ((bs.drop k).take 1)) = (bs.drop k).take 1 := by
  rw [bytesW_W8, wordOfBytes_W8, BitVec.extractLsb'_eq_self, ConLecheX86.Prove.F1.take1_of_lt hk, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, Option.getD_some]

/-- An unsigned `a - b < c` that is false, `b ≤ a`: `c ≤ a - b`. -/
theorem ult_sub_false {a b c : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) (hc : c < 2 ^ 64)
    (h : BitVec.ult (BitVec.ofNat 64 a - BitVec.ofNat 64 b) (BitVec.ofNat 64 c) = false) : c ≤ a - b := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hc] at h
  omega

/-! ## Records and the dump's bytes -/

theorem toList_loop (b : ByteArray) : ∀ (n i : Nat) (r : List UInt8), b.size - i = n →
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i
  | 0, i, r, h => by
    rw [ByteArray.toList.loop]
    have hi : ¬ i < b.size := by omega
    simp only [hi, ite_false]
    rw [List.drop_eq_nil_of_le (by simp only [Array.length_toList]; exact Nat.le_of_lt_succ (by
      have : b.size = b.data.size := rfl; omega))]
    simp
  | n + 1, i, r, h => by
    rw [ByteArray.toList.loop]
    have hi : i < b.size := by omega
    simp only [hi, ite_true]
    rw [toList_loop b n (i + 1) _ (by omega)]
    have hi' : i < b.data.toList.length := by
      simp only [Array.length_toList]; have : b.size = b.data.size := rfl; omega
    rw [List.drop_eq_getElem_cons hi']
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    simp only [ByteArray.get!, Array.getElem_toList]
    exact getElem!_pos b.data i (by simpa using hi')

theorem toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  rw [ByteArray.toList, toList_loop b _ 0 [] rfl]; simp

theorem extract_bytesU (buf : ByteArray) (a L : Nat) :
    (buf.extract a (a + L)).toList = ConLecheX86.Prove.F1.bytesU (((bitsOf buf).drop a).take L) := by
  rw [toList_eq, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    show a + L - a = L by omega]
  simp only [ConLecheX86.Prove.F1.bytesU, bitsOf, List.map_take, List.map_drop, List.map_map]
  have e : (UInt8.ofBitVec ∘ UInt8.toBitVec) = id := by funext u; simp
  rw [e, List.map_id]

theorem words3 (W : BitVec 64) (A M C : List (BitVec 64)) (k : Nat) (hA : A.length = 256 * k)
    (hM : M.length = 256) :
    (W ↦₆₄* (A ++ (M ++ C))) = (W ↦₆₄* A) ∗ ((W + BitVec.ofNat 64 (2048 * k)) ↦₆₄* M) ∗
      ((W + BitVec.ofNat 64 (2048 * k + 2048)) ↦₆₄* C) := by
  rw [ConLecheX86.WordArrays.pointsToWords64_append, ConLecheX86.WordArrays.pointsToWords64_append, hA, hM,
    BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (256 * k) = 2048 * k by omega,
    show 2048 * k + 8 * 256 = 2048 * k + 2048 by omega]

theorem recs_eq (recs : List (BitVec 64)) (k : Nat) :
    recs = recs.take (256 * k) ++ ((recs.drop (256 * k)).take 256 ++ recs.drop (256 * k + 256)) := by
  rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem getD_left {A M C : List (BitVec 64)} {n : Nat} (h : n < A.length) :
    (A ++ (M ++ C)).getD n 0 = A.getD n 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_mid {A M C : List (BitVec 64)} {b i : Nat} (hA : A.length = b) (hi : i < M.length) :
    (A ++ (M ++ C)).getD (b + i) 0 = M.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    hA, show b + i - b = i by omega, List.getElem?_append_left hi]

theorem getD_take {l : List (BitVec 64)} {n m : Nat} (h : n < m) : (l.take m).getD n 0 = l.getD n 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]; simp only [List.getElem?_take, h, ↓reduceIte]

theorem opblock_tr {ws ws' : List (BitVec 64)} {b b' : Nat} {pin : Handle} {prf : List Handle}
    {tps : List (Handle × Handle)} (h : ∀ i, i < 16 → ws'.getD (b' + i) 0 = ws.getD (b + i) 0)
    (hok : OpBlockOK ws b pin prf tps) : OpBlockOK ws' b' pin prf tps := by
  obtain ⟨h0, h1, h2, hp, ht, hprf, htp⟩ := hok
  refine ⟨?_, ?_, ?_, hp, ht, fun i hi => ?_, fun i hi => ?_⟩
  · have e := h 0 (by omega); simp only [Nat.add_zero] at e; rw [e]; exact h0
  · rw [h 1 (by omega)]; exact h1
  · rw [h 2 (by omega)]; exact h2
  · rw [show b' + 4 + i = b' + (4 + i) by omega, h (4 + i) (by omega), show b + (4 + i) = b + 4 + i by omega]
    exact hprf i hi
  · rw [show b' + 12 + i = b' + (12 + i) by omega, h (12 + i) (by omega),
      show b + (12 + i) = b + 12 + i by omega]
    exact htp i hi

theorem recok_tr {ws ws' : List (BitVec 64)} {b b' : Nat} {q : PinSetH}
    (h : ∀ i, i < 256 → ws'.getD (b' + i) 0 = ws.getD (b + i) 0) (hok : RecOK ws b q) : RecOK ws' b' q := by
  obtain ⟨h0, hl1, hl2, hl3, hf⟩ := hok
  refine ⟨?_, hl1, hl2, hl3, fun f hf8 => opblock_tr (fun i hi => ?_) (hf f hf8)⟩
  · have e := h 0 (by omega); simp only [Nat.add_zero] at e; rw [e]; exact h0
  · rw [show b' + 16 + 16 * f + i = b' + (16 + 16 * f + i) by omega, h _ (by omega),
      show b + (16 + 16 * f + i) = b + 16 + 16 * f + i by omega]

/-- The pin set after the call: records `j < k` kept, record `k` the callee's words. -/
theorem pinok_push {p : BitVec 64} {ps : PinSt} {recs rws : List (BitVec 64)} {q : PinSetH} {L : Nat}
    (hpin : PinOK p ps recs) (hk : ps.parsed.size < 8) (hfit : ps.next + 8 + L ≤ ps.buf.size)
    (hrws : rws.length = 256) (hq : RecOK rws 0 q) :
    PinOK p ⟨ps.buf, ps.next + 8 + L, ps.parsed.push q⟩
      (recs.take (256 * ps.parsed.size) ++ (rws ++ recs.drop (256 * ps.parsed.size + 256))) := by
  obtain ⟨hrl, hnx, hps8, hpsz, hrecs⟩ := hpin
  have hA : (recs.take (256 * ps.parsed.size)).length = 256 * ps.parsed.size := by
    rw [List.length_take]; omega
  refine ⟨?_, by dsimp only; omega, ?_, hpsz, fun j hj => ?_⟩
  · simp only [List.length_append, List.length_take, List.length_drop, hrws]; omega
  · simp only [Array.size_push]; omega
  · simp only [Array.size_push] at hj
    by_cases hjk : j < ps.parsed.size
    · rw [Array.getElem_push_lt hjk]
      refine recok_tr (fun i hi => ?_) (hrecs j hjk)
      rw [getD_left (by rw [hA]; omega), getD_take (by omega)]
    · have hj' : j = ps.parsed.size := by omega
      subst hj'
      rw [Array.getElem_push_eq]
      refine recok_tr (fun i hi => ?_) hq
      rw [getD_mid hA (by omega), Nat.zero_add]

variable [XHost]

/-- The rest of `DumpCellsV` after the word `[S + 840] = W`. -/
def DumpRest (S W : BitVec 64) (g : DumpG) : SepProp :=
  ScratchCells W g.scr ∗ ((S + 864#64) ↦₆₄* g.slot) ∗
    ((S + 1616#64) ↦₆₄ g.sbase) ∗ (g.sbase ↦ₛ g.sbuf) ∗
    (F1.PsStr.clsAddr ↦ᵣ F1.PsStr.clsBytes) ∗ LitCell S g.lr ∗ ((S + 2176#64) ↦₆₄ BitVec.ofNat 64 g.cap) ∗
    PinTabs

theorem dumpCells_eq (S W : BitVec 64) (g : DumpG) :
    DumpCellsV S W g = ((S + 840#64) ↦₆₄ W) ∗ DumpRest S W g := rfl

theorem rd_ok_at {base : BitVec 64} {off n N : Nat} (h : RdOK base N) (ho : off + n ≤ N) (hN : off < 2 ^ 64) :
    RdOK (base + BitVec.ofNat 64 off) n :=
  h.within (by rw [X86WP.bv_add_sub_cancel_left, toNat_ofNat_lt hN]; exact ho)

theorem wr_ok_at {base : BitVec 64} {off n N : Nat} (h : WrOK base N) (ho : off + n ≤ N) (hN : off < 2 ^ 64) :
    WrOK (base + BitVec.ofNat 64 off) n :=
  h.within (by rw [X86WP.bv_add_sub_cancel_left, toNat_ofNat_lt hN]; exact ho)

/-- The frame after the pushes (`c = rsp`: the return cell at `c + 40`). -/
def Frame (dD : Nat) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    RdOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dD) (dD + 56) ∧
    WrOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dD) (dD + 56)

/-- The stack after the pushes, at the cut's own `rsp = c`. -/
def Stk (dD : Nat) (ra : Int64) (t : MachineData) (c : BitVec 64) (P : SepProp) : SepProp :=
  ((c + 40#64) ↦₆₄ ra.toBitVec) ∗ ((c + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((c + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((c + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((c + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion c 8 ∗ memRegion (c - 8#64) 8 ∗
    memRegion (c - 8#64 - BitVec.ofNat 64 dD) dD ∗ P

/-! ## The lending call of `pn_dump` -/

omit [XHost] in
theorem noro_w32 (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]; exact (SepProp.NoRO.pointsTo32 _ _).sepConj (ih _)

/-- The read-write part of `DumpCells`. -/
def DumpRW (S W : BitVec 64) (g : DumpG) : SepProp :=
  ((S + 840#64) ↦₆₄ W) ∗ ScratchCells W g.scr ∗ ((S + 864#64) ↦₆₄* g.slot) ∗ (g.sbase ↦ₛ g.sbuf) ∗
    LitCell S g.lr

/-- The read-only part of `DumpCells`: it depends on the base word only. -/
def DumpRO (S sb : BitVec 64) (cap : Nat) : SepProp :=
  ((S + 1616#64) ↦₆₄ᵣ sb) ∗ ((S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 cap) ∗
    (F1.PsStr.clsAddr ↦ᵣ F1.PsStr.clsBytes) ∗ PinTabs

theorem dump_split (S W : BitVec 64) (g : DumpG) : DumpCells S W g = DumpRW S W g ∗ DumpRO S g.sbase g.cap := by
  simp only [DumpCells, DumpRW, DumpRO]
  ac_rfl

/-- The tables part of `DumpRO` (read-only): the class bytes and the pin tables. -/
def DumpTabs : SepProp := (F1.PsStr.clsAddr ↦ᵣ F1.PsStr.clsBytes) ∗ PinTabs

/-- `pn_variant`'s form of `DumpRO`: STRBUF's base word writable, the tables read-only. -/
def DumpROV (S sb : BitVec 64) (cap : Nat) : SepProp :=
  ((S + 1616#64) ↦₆₄ sb) ∗ ((S + 2176#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ DumpTabs

theorem dump_splitV (S W : BitVec 64) (g : DumpG) :
    DumpCellsV S W g = DumpRW S W g ∗ DumpROV S g.sbase g.cap := by
  simp only [DumpCellsV, DumpRW, DumpROV, DumpTabs]
  ac_rfl

omit [XHost] in
theorem noro_rw (S W : BitVec 64) (g : DumpG) : SepProp.NoRO (DumpRW S W g) := by
  simp only [DumpRW, ScratchCells, LitCell]
  repeat (first
    | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsToWords64 _ _ | exact noro_w32 _ _
    | exact SepProp.NoRO.pointsToBytes _ _ | apply SepProp.NoRO.sepConj)

omit [XHost] in
/-- A read-only assertion is lent as itself. -/
theorem lends_ro_self {P : SepProp} (hP : ROPlain P) : Lends P P := by
  intro h hh
  obtain ⟨hc, hm⟩ := hP h hh
  refine ⟨h, Heap.empty, Heap.disjoint_empty _, (Heap.union_empty _).symm, Lend.Plain.of_mapped hm, h, hh,
    ⟨fun a c ha => ?_, hm⟩⟩
  obtain ⟨b, rfl⟩ := hc a c ha
  exact Lend.roImage_of_ro ha

omit [XHost] in
/-- Bytes are lent as their read-only form (the length bound from the bytes themselves). -/
theorem lends_bytes (a : BitVec 64) (bs : List (BitVec 8)) : Lends (a ↦ₛ bs) (a ↦ᵣ bs) := by
  intro h hh
  exact Lends.pointsToBytes a bs (pointsToBytes_holds.mp hh).1 h hh

/-! ## The lending call of `pn_dump` -/

theorem roplain_tabs : ROPlain DumpTabs := by
  simp only [DumpTabs, PinTabs]
  repeat (first | exact ROPlain.pointsTo64RO _ _ | exact ROPlain.pointsToBytesRO _ _ | apply ROPlain.sepConj)

omit [XHost] in
/-- The memory after the lending call: the four ghost values of the post, its facts. -/
theorem sat_open4 {α β γ δ : Type} {A B O F : SepProp} {φ : α → β → γ → δ → Prop}
    {C : α → β → γ → δ → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((O ∗ (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d)) ∗ F)) :
    ∃ a b c d, φ a b c d ∧ m ⊨ A ∗ B ∗ ((O ∗ C a b c d) ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, d, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_pure_left_comm O, sepConj_assoc (⌜φ a b c d⌝), sepConj_pure_left_comm,
    sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, d, hh.1, h, hh.2, hk⟩

theorem wpS_open4 {α β γ δ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B O F : SepProp} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ C a b c d) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d)) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, hφ, hm'⟩ := sat_open4 hm; h a b c d hφ m hm'

inductive Cut | entry | q | b | copied

omit [XHost] in
/-- The reservation of `48 + dD` bytes below the return cell at `r`, as the pushes and the call use it. -/
theorem grant_split (r : BitVec 64) (dD : Nat) (hd : dD + 48 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (48 + dD)) (48 + dD) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗
        memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 48#64 - BitVec.ofNat 64 dD) dD := by
  have h8 : ∀ c : BitVec 64, c - 8#64 = c - BitVec.ofNat 64 8 := fun _ => rfl
  rw [show 48 + dD = dD + 48 by omega]
  rw [region_top_split (n := 8) (by omega) (by omega), show dD + 48 - 8 = dD + 40 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8) (n := 8) (by omega) (by omega),
    show dD + 40 - 8 = dD + 32 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) (n := 8) (by omega) (by omega),
    show dD + 32 - 8 = dD + 24 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) (n := 8)
      (by omega) (by omega),
    show dD + 24 - 8 = dD + 16 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8)
      (n := 8) (by omega) (by omega),
    show dD + 16 - 8 = dD + 8 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 -
      BitVec.ofNat 64 8) (n := 8) (by omega) (by omega),
    show dD + 8 - 8 = dD by omega]
  simp only [BitVec.sub_sub, ← BitVec.ofNat_add]

omit [XHost] in
theorem frame_addr (r : BitVec 64) (dD : Nat) :
    r - 40#64 - 8#64 - BitVec.ofNat 64 dD = r - BitVec.ofNat 64 (48 + dD) := by
  simp only [BitVec.sub_sub, ← BitVec.ofNat_add]

/-- The frame after the pushes, from the entry's facts. -/
theorem frame_entry {dD : Nat} {t s s' : MachineData} (hsp : s.regs.rsp = t.regs.rsp)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + dD)) (48 + dD + 8))
    (hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + dD)) (48 + dD + 8))
    (h14 : s'.regs.r14 = t.regs.r14) (h15 : s'.regs.r15 = t.regs.r15) (hdf : s'.df = false) (hk : Kept t s')
    (hrsp : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64) : Frame dD t s' := by
  refine ⟨?_, ?_, h14, h15, hdf, hk, ?_, ?_⟩
  · rw [hrsp, ← hsp, BitVec.sub_add_cancel]
  · rw [hrsp]; bv_omega
  · rw [hrsp, frame_addr, show dD + 56 = 48 + dD + 8 by omega]; exact hsr
  · rw [hrsp, frame_addr, show dD + 56 = 48 + dD + 8 by omega]; exact hsw

section EntryRules

attribute [local xside] rd_len

end EntryRules

/-! ## The copy loops -/

omit [XHost] in
/-- A load inside read-only bytes at an address the proof states (`hk`, an assumption of the region). -/
theorem rd_ro_at {P F : SepProp} {a ea : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : Width}
    (h : P ⊢ (a ↦ᵣ bs) ∗ F) (hk : ea = a + BitVec.ofNat 64 off) (hoff : off + w.bytes ≤ bs.length) :
    X86WP.MemRd (Satisfies P) ea w (wordOfBytes w ((bs.drop off).take w.bytes)) := by
  subst hk; exact MemRd.of_bytesRO_at h hoff

omit [XHost] in
/-- A store inside owned bytes at an address the proof states. -/
theorem wr_at {P F : SepProp} {a ea : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : Width}
    {v : w.type} (h : P ⊢ (a ↦ₛ bs) ∗ F) (hk : ea = a + BitVec.ofNat 64 off) (hoff : off + w.bytes ≤ bs.length) :
    X86WP.MemWr (Satisfies P) ea w v (Satisfies ((a ↦ₛ replaceWindow bs off w.bytes (bytesW w v)) ∗ F)) := by
  subst hk; exact MemWr.of_bytes_at h hoff

section LoopRules

attribute [local xside] rd_ro_at wr_at

omit [XHost] in
theorem bytes10 : bytesW .W8 (10#8) = [0x0A#8] := by decide

omit [XHost] in
theorem kept_tr {t u : MachineData} (h1 h2 : Kept t u) (s : MachineData := t) : Kept t u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

omit [XHost] in
/-- The reservation at the return, at the frame's `c` (`t.rsp = c + 40`). -/
theorem grant_at (c : BitVec 64) (dD : Nat) (hd : dD + 48 < 2 ^ 64) :
    memRegion (c + 40#64 - BitVec.ofNat 64 (48 + dD)) (48 + dD) =
      memRegion (c + 32#64) 8 ∗ memRegion (c + 24#64) 8 ∗ memRegion (c + 16#64) 8 ∗ memRegion (c + 8#64) 8 ∗
        memRegion c 8 ∗ memRegion (c - 8#64) 8 ∗ memRegion (c - 8#64 - BitVec.ofNat 64 dD) dD := by
  rw [grant_split _ _ hd]
  have e1 : c + 40#64 - 8#64 = c + 32#64 := by bv_omega
  have e2 : c + 40#64 - 16#64 = c + 24#64 := by bv_omega
  have e3 : c + 40#64 - 24#64 = c + 16#64 := by bv_omega
  have e4 : c + 40#64 - 32#64 = c + 8#64 := by bv_omega
  have e5 : c + 40#64 - 40#64 = c := by bv_omega
  have e6 : c + 40#64 - 48#64 = c - 8#64 := by bv_omega
  rw [e1, e2, e3, e4, e5, e6]

section CopiedRules

attribute [local irreducible] Lx

end CopiedRules

end LoopRules

/-! ## The composition -/

end ConLecheX86.Prove.PinsC16.Variant
