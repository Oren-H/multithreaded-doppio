module

public import Doppio.Bytes.Walk
public import Doppio.Bytes.Fit

open Kraken.X64

/-!
# A program laid over a section, checked many bytes at a time

`Holds` (`Doppio/Bytes/Walk.lean`) reads the bytes of a section one by one. Lean's kernel computes with large numbers
much faster than with lists, so the proofs by evaluation run `walkFast` instead: the bytes that the directives of a
part take are ONE number (`Section.window`), and each directive takes its bytes from the low end of it. This file
proves that what the fast way finds holds (`Holds.of_fast`). Nothing here is a part of what a reader has to trust.
-/

@[expose] public section

namespace Doppio.Bytes

open Kraken (Labels label? label!)
open ConLecheX86.Check (dirImage)

/-- **`k n`, with `n` computed first**: the kernel computes a number before it takes it apart, so a number that passes
through here is a number and not a growing term when the next step starts. -/
def force {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

/-- The number of a data word, for the widths of `.byte`, `.short`, `.long` and `.quad`. -/
def wordOk (n : Nat) : Bool := Nat.beq n 8 || Nat.beq n 1 || Nat.beq n 2 || Nat.beq n 4

/-- **The offset after the directives `ds`**, laid over the bytes that the number `N` holds from its low end on; the
first of them is at the offset `o` of a section at the address `addr`. A part of tables (`tables`) holds no instruction,
a part of code no data. -/
def walkFast [Labels] (tables : Bool) (addr : Nat) : Nat → Nat → Program → Option Nat
  | _, o, [] => some o
  | N, o, .label l :: ds =>
    if label? l = some (Int64.ofNat (addr + o)) then walkFast tables addr N o ds else none
  | N, o, .instr i :: ds =>
    bif tables then none else
    match force (Nat.mod N 1329227995784915872903807060280344576) fun M => fit (Nat.add addr o) M i with
    | 0 => none
    | n + 1 =>
      force (Nat.shiftRight N (Nat.mul 8 (Nat.succ n))) fun N' => force (Nat.add o (Nat.succ n)) fun o' =>
        walkFast tables addr N' o' ds
  | N, o, .word n (.int64 v) :: ds =>
    bif tables && (wordOk n && Nat.beq (Nat.mod N (Nat.pow 256 n)) (Nat.mod v.toBitVec.toNat (Nat.pow 256 n))) then
      force (Nat.shiftRight N (Nat.mul 8 n)) fun N' => force (Nat.add o n) fun o' => walkFast tables addr N' o' ds
    else none
  | N, o, .byteArray arr :: ds =>
    if (tables && Nat.ble arr.size 1024) = true ∧ leBytes arr.size N = arr.data.toList.map UInt8.toNat then
      force (Nat.shiftRight N (Nat.mul 8 arr.size)) fun N' => force (Nat.add o arr.size) fun o' =>
        walkFast tables addr N' o' ds
    else none
  | _, _, _ => none

theorem word_image_aux (n : Nat) (hn : n = 8 ∨ n = 1 ∨ n = 2 ∨ n = 4) (i : Int) (x : Nat) (hx : x < 2 ^ 64)
    (hi : i = x ∨ i = (x : Int) - 2 ^ 64) :
    (Int.toBytes n i).map (·.toBitVec) = (leBytes n (x % 256 ^ n)).map (BitVec.ofNat 8) := by
  have e (m : Nat) : (m.toUInt8).toBitVec = BitVec.ofNat 8 m := rfl
  rcases hn with rfl | rfl | rfl | rfl
  · simp only [Int.toBytes, leBytes, List.map, Int.take, e, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply congrArg; omega)
  · simp only [Int.toBytes, leBytes, List.map, Int.take, e, List.cons.injEq, and_true]
    apply congrArg; omega
  · simp only [Int.toBytes, leBytes, List.map, Int.take, e, List.cons.injEq, and_true]
    refine ⟨?_, ?_⟩ <;> (apply congrArg; omega)
  · simp only [Int.toBytes, leBytes, List.map, Int.take, e, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply congrArg; omega)

/-- **The image of a data word that holds a number**, of 1, 2, 4 or 8 bytes: the low bytes of the number. -/
theorem word_image [Labels] (n : Nat) (hn : n = 8 ∨ n = 1 ∨ n = 2 ∨ n = 4) (v a : Int64) :
    dirImage (.word n (.int64 v)) a = (leBytes n (v.toBitVec.toNat % 256 ^ n)).map (BitVec.ofNat 8) := by
  have hi : v.toInt = v.toBitVec.toNat ∨ v.toInt = (v.toBitVec.toNat : Int) - 2 ^ 64 := by
    rw [Int64.toInt, BitVec.toInt_eq_toNat_cond]
    split <;> simp
  exact word_image_aux n hn v.toInt _ v.toBitVec.isLt hi

/-- The bytes of the number `N`, `m` of them, are the bytes of the section from the offset `o` on. -/
def Reads (s : Section) (o m N : Nat) : Prop := ∀ j, j < m → N / 256 ^ j % 256 = s.byte (o + j)

theorem Reads.low {s : Section} {o m N n : Nat} (h : Reads s o m N) (hn : n ≤ m) :
    leBytes n (N % 256 ^ n) = s.bytes o n := by
  refine leBytes_eq_bytes fun j hj => ?_
  rw [← h j (by omega)]
  have hd : (256 : Nat) ∣ 256 ^ (n - j) := ⟨256 ^ (n - j - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
  rw [show (256 : Nat) ^ n = 256 ^ j * 256 ^ (n - j) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]

theorem Reads.low' {s : Section} {o m N n : Nat} (h : Reads s o m N) (hn : n ≤ m) : leBytes n N = s.bytes o n :=
  leBytes_eq_bytes fun j hj => h j (by omega)

theorem Reads.shift {s : Section} {o m N n : Nat} (h : Reads s o m N) (hn : n ≤ m) :
    Reads s (o + n) (m - n) (N >>> (8 * n)) := by
  intro j hj
  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (8 * n) = 256 ^ n by rw [Nat.pow_mul], Nat.div_div_eq_div_mul,
    ← Nat.pow_add, h (n + j) (by omega), Nat.add_assoc]

theorem walkFast_le [Labels] {tables : Bool} {addr : Nat} : ∀ {ds : Program} {N o o' : Nat}, walkFast tables addr N o ds = some o' → o ≤ o'
  | [], _, _, _, h => by
    simp only [walkFast, Option.some.injEq] at h
    omega
  | .label l :: ds, N, o, o', h => by
    simp only [walkFast] at h
    split at h
    · exact walkFast_le h
    · cases h
  | .instr i :: ds, N, o, o', h => by
    simp only [walkFast, force_eq] at h
    cases tables <;> simp only [Bool.cond_true, Bool.cond_false] at h <;> try cases h
    split at h
    · cases h
    · exact Nat.le_trans (Nat.le_add_right _ _) (walkFast_le h)
  | .word n c :: ds, N, o, o', h => by
    cases c <;> simp only [walkFast, force_eq] at h <;> try cases h
    cases hc : (tables && (wordOk n && Nat.beq _ _)) <;> rw [hc] at h
    · cases h
    · exact Nat.le_trans (Nat.le_add_right _ _) (walkFast_le h)
  | .byteArray arr :: ds, N, o, o', h => by
    simp only [walkFast, force_eq] at h
    split at h
    · exact Nat.le_trans (Nat.le_add_right _ _) (walkFast_le h)
    · cases h

theorem walk_of_fast [Labels] {tables : Bool} {s : Section} : ∀ {ds : Program} {N o o' m : Nat}, Reads s o m N → o' + 15 ≤ o + m →
    walkFast tables s.addr N o ds = some o' → walk s o ds = some o'
  | [], _, _, _, _, _, _, h => h
  | .label l :: ds, N, o, o', m, hr, hm, h => by
    simp only [walkFast] at h
    split at h
    · rename_i hl
      have hl' : label? l = some (s.at o) := hl
      have hs : step s o (.label l) = some o := by
        simp only [step]
        exact ite_eq_left hl'
      simp only [walk, hs, Option.bind_some]
      exact walk_of_fast hr hm h
    · cases h
  | .instr i :: ds, N, o, o', m, hr, hm, h => by
    have hle := walkFast_le h
    simp only [walkFast, force_eq] at h
    cases tables <;> simp only [Bool.cond_true, Bool.cond_false] at h <;> try cases h
    split at h
    · cases h
    · rename_i n hf
      obtain ⟨d, hd, hres⟩ := fit_sound hf (Nat.succ_ne_zero n)
      have hb : leBytes 15 (Nat.mod N 1329227995784915872903807060280344576) = s.bytes o 15 :=
        hr.low (n := 15) (by omega)
      rw [hb] at hd
      have h1 : o + (n + 1) ≤ o' := walkFast_le h
      have hres' : resolve ⟨s.at o, s.at (o + (n + 1))⟩ i = some d := by
        rw [← hres]
        show _ = resolve ⟨Int64.ofNat (s.addr + o), Int64.ofNat (s.addr + o + (n + 1))⟩ i
        rw [Nat.add_assoc]
        rfl
      have hs : step s o (.instr i) = some (o + (n + 1)) := by
        simp only [step, hd]
        exact ite_eq_left hres'
      simp only [walk, hs, Option.bind_some]
      exact walk_of_fast (hr.shift (by omega)) (by omega) h
  | .word n c :: ds, N, o, o', m, hr, hm, h => by
    cases c <;> simp only [walkFast, force_eq] at h <;> try cases h
    rename_i v
    cases hc : (tables && (wordOk n && Nat.beq _ _)) <;> rw [hc] at h
    · cases h
    · simp only [Bool.cond_true] at h
      have h1 : o + n ≤ o' := walkFast_le h
      simp only [Bool.and_eq_true, wordOk, Bool.or_eq_true, Nat.beq_eq] at hc
      have hn : n = 8 ∨ n = 1 ∨ n = 2 ∨ n = 4 := by omega
      have hv : N % 256 ^ n = v.toBitVec.toNat % 256 ^ n := hc.2.2
      have him := word_image n hn v (s.at o)
      have hs : step s o (.word n (.int64 v)) = some (o + n) := by
        simp only [step, him, List.length_map, leBytes_length]
        rw [← hr.low (n := n) (by omega), hv]
        exact ite_eq_left rfl
      simp only [walk, hs, Option.bind_some]
      exact walk_of_fast (hr.shift (by omega)) (by omega) h
  | .byteArray arr :: ds, N, o, o', m, hr, hm, h => by
    simp only [walkFast, force_eq] at h
    split at h
    · rename_i hb
      have h1 : o + arr.size ≤ o' := walkFast_le h
      have him : dirImage (.byteArray arr) (s.at o) = arr.data.toList.map (·.toBitVec) := rfl
      have hl : (arr.data.toList.map (·.toBitVec)).length = arr.size := by
        rw [List.length_map, Array.length_toList]
        rfl
      have hs : step s o (.byteArray arr) = some (o + arr.size) := by
        simp only [step, him, hl]
        rw [← hr.low' (n := arr.size) (by omega), hb.2, List.map_map]
        refine ite_eq_left ?_
        apply List.map_congr_left
        intro x _
        show BitVec.ofNat 8 x.toNat = x.toBitVec
        simp
      simp only [walk, hs, Option.bind_some]
      exact walk_of_fast (hr.shift (by omega)) (by omega) h
    · cases h

/-- A directive of a part of tables, or of code. -/
def dirOk (tables : Bool) (d : Directive) : Bool := bif tables then isTableDir d else isCodeDir d

/-- What the fast way finds are directives of one kind. -/
theorem dirs_of_fast [Labels] {tables : Bool} {addr : Nat} : ∀ {ds : Program} {N o o' : Nat},
    walkFast tables addr N o ds = some o' → ∀ d ∈ ds, dirOk tables d = true
  | [], _, _, _, _, _, hd => nomatch hd
  | .label l :: ds, N, o, o', h, d, hd => by
    simp only [walkFast] at h
    split at h
    · rcases List.mem_cons.mp hd with rfl | hd
      · cases tables <;> rfl
      · exact dirs_of_fast h d hd
    · cases h
  | .instr i :: ds, N, o, o', h, d, hd => by
    simp only [walkFast, force_eq] at h
    cases tables <;> simp only [Bool.cond_true, Bool.cond_false] at h <;> try cases h
    split at h
    · cases h
    · rcases List.mem_cons.mp hd with rfl | hd
      · rfl
      · exact dirs_of_fast h d hd
  | .word n c :: ds, N, o, o', h, d, hd => by
    cases c <;> simp only [walkFast, force_eq] at h <;> try cases h
    cases hc : (tables && (wordOk n && Nat.beq _ _)) <;> rw [hc] at h
    · cases h
    · rcases List.mem_cons.mp hd with rfl | hd
      · simp only [Bool.and_eq_true, wordOk, Bool.or_eq_true, Nat.beq_eq] at hc
        obtain ⟨rfl, hn, -⟩ := hc
        exact decide_eq_true (show n ≤ 1024 by omega)
      · exact dirs_of_fast h d hd
  | .byteArray arr :: ds, N, o, o', h, d, hd => by
    simp only [walkFast, force_eq] at h
    split at h
    · rename_i hb
      rcases List.mem_cons.mp hd with rfl | hd
      · have hb := hb.1
        simp only [Bool.and_eq_true] at hb
        obtain ⟨rfl, hn⟩ := hb
        exact decide_eq_true (Nat.le_of_ble_eq_true hn)
      · exact dirs_of_fast h d hd
    · cases h

/-- **A part of a text over a section**: the section holds the directives `ds` from the offset `o` to the offset `o'`, and
they are all of one kind, tables or code. -/
structure Laid (tables : Bool) (L : Labels) (s : Section) (o : Nat) (ds : Program) (o' : Nat) : Prop where
  holds : Holds L s o ds o'
  dirs : ∀ d ∈ ds, dirOk tables d = true

/-- Two parts that follow each other in the section make one part. -/
theorem Laid.append {tables : Bool} {L : Labels} {s : Section} {o o' o'' : Nat} {ds es : Program}
    (h₁ : Laid tables L s o ds o') (h₂ : Laid tables L s o' es o'') : Laid tables L s o (ds ++ es) o'' :=
  ⟨h₁.holds.append h₂.holds, fun d hd => (List.mem_append.mp hd).elim (h₁.dirs d) (h₂.dirs d)⟩

/-- **The fast check of a part**: the directives `ds`, laid over the section from the offset `o`, end at the offset
`o'`, and the file goes on for 15 bytes more (an instruction is read from 15 bytes). -/
def fastCheck (tables : Bool) (L : Labels) (s : Section) (o : Nat) (ds : Program) (o' : Nat) : Bool :=
  Nat.ble (s.offset + o' + 15) s.file.size &&
    match @walkFast L tables s.addr (s.window o (Nat.sub (Nat.add o' 15) o)) o ds with
    | some e => Nat.beq e o'
    | none => false

/-- **What the fast way finds.** -/
theorem Laid.of_fast {tables : Bool} {L : Labels} {s : Section} (hw : s.file.WF) {o o' : Nat} {ds : Program}
    (h : fastCheck tables L s o ds o' = true) : Laid tables L s o ds o' := by
  simp only [fastCheck, Bool.and_eq_true] at h
  obtain ⟨hsz, h⟩ := h
  have hsz : s.offset + o' + 15 ≤ s.file.size := Nat.le_of_ble_eq_true hsz
  cases hc : @walkFast L tables s.addr (s.window o (Nat.sub (Nat.add o' 15) o)) o ds with
  | none => rw [hc] at h; cases h
  | some e =>
    rw [hc] at h
    obtain rfl : e = o' := Nat.eq_of_beq_eq_true h
    have hle : o ≤ e := @walkFast_le L _ _ _ _ _ _ hc
    have hd : Nat.sub (Nat.add e 15) o = e + 15 - o := rfl
    refine ⟨?_, @dirs_of_fast L _ _ _ _ _ _ hc⟩
    rw [hd] at hc
    exact @walk_of_fast L tables s ds _ o e (e + 15 - o) (fun j hj => s.window_byte hw hj (by omega)) (by omega) hc

end Doppio.Bytes
