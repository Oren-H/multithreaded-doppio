module

public import Doppio.Headline.Layer
public import Doppio.Start.Mem

open Kraken.X64

/-!
# A state in which the operating system starts the process exists

THE THEOREM: `entry_exists`. The statement about the binary (`Doppio/Headline/Statement.lean`) says what every run does
from a state `p` with `Entry f args p`. This file proves that there is such a state for every command line, so that the
statement is not about nothing: for every program file `f` whose loaded segments lie one after the other and end at
`2 ^ 32` or below, and every list `args` of fewer than `2 ^ 32` arguments, none with a zero byte, with fewer than
`2 ^ 32` bytes together.

The state (`entryState`): `pc` is the file's entry address; `rsp` is `0x7ff000000000`, an address where Linux puts a
stack, and every other register is 0; every flag is clear; no file has been opened. The memory is a list of blocks of
bytes, each pair of them apart (`store`), and nothing else is mapped:

* each loaded segment of `f` at its address: its bytes in the file, then zeros up to its size in memory (`segBytes`);
* 8 zero bytes below `rsp`;
* at `rsp` the number of arguments, then the address of each argument, then a zero word, eight bytes each (`words`);
* after them the arguments one after another, each followed by a zero byte (`names`).

For the command line `leap f` the words are 2, `0x7ff000000020`, `0x7ff000000025` and 0, and the seven bytes at
`0x7ff000000020` are `leap`, a zero byte, `f` and a zero byte. The largest command line ends below `2 ^ 47`, the end of
the addresses that Linux gives a process.

Nothing in this file is trusted.
-/

public section

namespace Doppio.Witness

open Std Std.ExtHashMap
open ConLecheX86.Start

/-! ## A memory of blocks -/

/-- **The memory that holds the blocks** (an address and the bytes from there on), and nothing else. -/
def store : List (Nat × List UInt8) → DataMem
  | [] => ∅
  | b :: bs => Mem.storeBytes (store bs) (BitVec.ofNat 64 b.1) b.2

/-- Two blocks are apart. -/
def Apart (b c : Nat × List UInt8) : Prop := b.1 + b.2.length ≤ c.1 ∨ c.1 + c.2.length ≤ b.1

/-- **The byte `i` of a block is at its address plus `i`**, when the blocks are pairwise apart and end at `2 ^ 64` or
below. -/
theorem store_get : ∀ {bs : List (Nat × List UInt8)}, bs.Pairwise Apart → (∀ b ∈ bs, b.1 + b.2.length ≤ 2 ^ 64) →
    ∀ {b : Nat × List UInt8}, b ∈ bs → ∀ {i : Nat}, i < b.2.length →
      (store bs)[BitVec.ofNat 64 (b.1 + i)]? = b.2[i]?
  | [], _, _, _, hb, _, _ => absurd hb List.not_mem_nil
  | c :: bs, hp, hf, b, hb, i, hi => by
    obtain ⟨hc, hp⟩ := List.pairwise_cons.mp hp
    have hfc := hf c List.mem_cons_self
    rw [store]
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [BitVec.ofNat_add, List.getElem?_eq_getElem hi]
      exact getElem?_storeBytes_in (by omega) hi
    · have hfb := hf b hb
      have ha := hc b hb'
      rw [getElem?_storeBytes_out (by omega) fun hlt => ?_]
      · exact store_get hp (fun d hd => hf d (List.mem_cons_of_mem _ hd)) hb' hi
      · unfold Apart at ha
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.1 + i < 2 ^ 64)]
          at hlt
        rcases Nat.lt_or_ge c.1 (2 ^ 64) with h | h
        · rw [Nat.mod_eq_of_lt h] at hlt
          omega
        · omega

/-- The bytes `bs` are at the address `a` in a memory that holds each of them at its place. -/
theorem hasAt_of {m : DataMem} {a : Nat} {bs : List UInt8}
    (h : ∀ j, j < bs.length → m[BitVec.ofNat 64 (a + j)]? = bs[j]?) : HasAt m (BitVec.ofNat 64 a) bs := by
  intro j hj
  rw [← BitVec.ofNat_add, h j hj, List.getElem?_eq_getElem hj]

/-- A number between 0 and `2 ^ 64`, as an address, is not the address 0. -/
theorem ofNat_ne_zero {a : Nat} (h0 : 0 < a) (h : a < 2 ^ 64) : BitVec.ofNat 64 a ≠ 0#64 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  omega

/-- The 8 bytes below the address `a`. -/
theorem ofNat_sub_8 {a : Nat} (h1 : 8 ≤ a) (h2 : a < 2 ^ 64) :
    BitVec.ofNat 64 a - 8#64 = BitVec.ofNat 64 (a - 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- An address in the `n` bytes at `a`, as a number. -/
theorem in_block {a n : Nat} (h : a + n ≤ 2 ^ 64) {x : BitVec 64} (hx : (x - BitVec.ofNat 64 a).toNat < n) :
    a ≤ x.toNat ∧ x.toNat < a + n := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hx
  have := x.isLt
  rcases Nat.lt_or_ge a (2 ^ 64) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hx
    omega
  · omega

/-! ## The bytes of a segment and of a command line -/

/-- **The bytes of a segment in memory**: those of the file, then zeros. -/
def segBytes (f : File) (g : Segment) : List UInt8 :=
  (List.range g.memsz).map fun i => if i < g.filesz then UInt8.ofNat (f.byte (g.offset + i)) else 0

theorem segBytes_length (f : File) (g : Segment) : (segBytes f g).length = g.memsz := by
  rw [segBytes, List.length_map, List.length_range]

theorem segBytes_get (f : File) (g : Segment) {i : Nat} (h : i < g.memsz) :
    (segBytes f g)[i]? = some (if i < g.filesz then UInt8.ofNat (f.byte (g.offset + i)) else 0) := by
  rw [segBytes, List.getElem?_map, List.getElem?_range h, Option.map_some]

/-- **The names of a command line**: the bytes of each argument and then a zero byte, one argument after
another. -/
def names : List (List UInt8) → List UInt8
  | [] => []
  | a :: as => (a ++ [0]) ++ names as

/-- The offset of the argument `i` in `names`. -/
def nameOff : List (List UInt8) → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | a :: as, i + 1 => a.length + 1 + nameOff as i

/-- The addresses of the arguments, eight bytes each, when the names begin at the address `q`. -/
def nameAddrs : List (List UInt8) → Nat → List UInt8
  | [], _ => []
  | a :: as, q => Int.toBytes 8 (BitVec.ofNat 64 q).toInt ++ nameAddrs as (q + (a.length + 1))

/-- **The words of a command line** whose names begin at the address `q`: the number of arguments, the address
of each argument, and a zero word, eight bytes each. -/
def words (args : List (List UInt8)) (q : Nat) : List UInt8 :=
  Int.toBytes 8 args.length ++ (nameAddrs args q ++ Int.toBytes 8 0)

/-- The names are as long as the arguments together, and one byte more for each. -/
theorem names_length : ∀ args : List (List UInt8), (names args).length = (args.map List.length).sum + args.length
  | [] => rfl
  | a :: as => by
    rw [names, List.length_append, List.length_append, List.length_singleton, names_length as, List.map_cons,
      List.sum_cons, List.length_cons]
    omega

/-- The name `i` ends inside `names`. -/
theorem nameOff_le : ∀ (args : List (List UInt8)) (i : Nat) (h : i < args.length),
    nameOff args i + (args[i].length + 1) ≤ (names args).length
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | a :: as, 0, _ => by
    show 0 + (a.length + 1) ≤ ((a ++ [0]) ++ names as).length
    rw [List.length_append, List.length_append, List.length_singleton]
    omega
  | a :: as, i + 1, h => by
    have hi : i < as.length := Nat.lt_of_succ_lt_succ h
    have ih := nameOff_le as i hi
    show a.length + 1 + nameOff as i + (as[i].length + 1) ≤ ((a ++ [0]) ++ names as).length
    rw [List.length_append, List.length_append, List.length_singleton]
    omega

/-- The bytes of the argument `i` and its zero byte are in `names` at its offset. -/
theorem names_get : ∀ (args : List (List UInt8)) (i : Nat) (h : i < args.length) (j : Nat),
    j < args[i].length + 1 → (names args)[nameOff args i + j]? = (args[i] ++ [0])[j]?
  | [], i, h, _, _ => absurd h (Nat.not_lt_zero i)
  | a :: as, 0, _, j, hj => by
    show ((a ++ [0]) ++ names as)[0 + j]? = (a ++ [0])[j]?
    rw [Nat.zero_add]
    exact List.getElem?_append_left (by rw [List.length_append, List.length_singleton]; exact hj)
  | a :: as, i + 1, h, j, hj => by
    have hi : i < as.length := Nat.lt_of_succ_lt_succ h
    have ih := names_get as i hi j hj
    show ((a ++ [0]) ++ names as)[a.length + 1 + nameOff as i + j]? = (as[i] ++ [0])[j]?
    rw [List.getElem?_append_right (by rw [List.length_append, List.length_singleton]; omega),
      List.length_append, List.length_singleton,
      show a.length + 1 + nameOff as i + j - (a.length + 1) = nameOff as i + j by omega]
    exact ih

/-- The addresses are eight bytes for each argument. -/
theorem nameAddrs_length : ∀ (args : List (List UInt8)) (q : Nat), (nameAddrs args q).length = 8 * args.length
  | [], _ => rfl
  | a :: as, q => by
    rw [nameAddrs, List.length_append, Int.toBytes_length, nameAddrs_length as, List.length_cons]
    omega

/-- The eight bytes `i` of the addresses are the address of the name `i`. -/
theorem nameAddrs_get : ∀ (args : List (List UInt8)) (q i : Nat), i < args.length → ∀ j, j < 8 →
    (nameAddrs args q)[8 * i + j]? = (Int.toBytes 8 (BitVec.ofNat 64 (q + nameOff args i)).toInt)[j]?
  | [], _, i, h, _, _ => absurd h (Nat.not_lt_zero i)
  | a :: as, q, 0, _, j, hj => by
    show (Int.toBytes 8 (BitVec.ofNat 64 q).toInt ++ nameAddrs as (q + (a.length + 1)))[8 * 0 + j]? =
      (Int.toBytes 8 (BitVec.ofNat 64 (q + 0)).toInt)[j]?
    rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    exact List.getElem?_append_left (by rw [Int.toBytes_length]; exact hj)
  | a :: as, q, i + 1, h, j, hj => by
    have ih := nameAddrs_get as (q + (a.length + 1)) i (Nat.lt_of_succ_lt_succ h) j hj
    show (Int.toBytes 8 (BitVec.ofNat 64 q).toInt ++ nameAddrs as (q + (a.length + 1)))[8 * (i + 1) + j]? =
      (Int.toBytes 8 (BitVec.ofNat 64 (q + (a.length + 1 + nameOff as i))).toInt)[j]?
    rw [List.getElem?_append_right (by rw [Int.toBytes_length]; omega), Int.toBytes_length,
      show 8 * (i + 1) + j - 8 = 8 * i + j by omega, ih, Nat.add_assoc]

/-- The words are eight bytes for each argument and sixteen more. -/
theorem words_length (args : List (List UInt8)) (q : Nat) : (words args q).length = 8 * (args.length + 2) := by
  rw [words, List.length_append, List.length_append, Int.toBytes_length, Int.toBytes_length, nameAddrs_length]
  omega

/-- The first eight bytes of the words are the number of arguments. -/
theorem words_count (args : List (List UInt8)) (q : Nat) {j : Nat} (hj : j < 8) :
    (words args q)[j]? = (Int.toBytes 8 args.length)[j]? := by
  rw [words]
  exact List.getElem?_append_left (by rw [Int.toBytes_length]; exact hj)

/-- The eight bytes `i` after them are the address of the name `i`. -/
theorem words_addr (args : List (List UInt8)) (q : Nat) {i : Nat} (hi : i < args.length) {j : Nat}
    (hj : j < 8) :
    (words args q)[8 + 8 * i + j]? = (Int.toBytes 8 (BitVec.ofNat 64 (q + nameOff args i)).toInt)[j]? := by
  rw [words, List.getElem?_append_right (by rw [Int.toBytes_length]; omega), Int.toBytes_length,
    show 8 + 8 * i + j - 8 = 8 * i + j by omega,
    List.getElem?_append_left (by rw [nameAddrs_length]; omega)]
  exact nameAddrs_get args q i hi j hj

/-! ## The state -/

/-- The stack pointer of the state. -/
def sp : Nat := 0x7ff000000000

/-- Where the names of the command line begin. -/
def namesAt (args : List (List UInt8)) : Nat := sp + 8 * (args.length + 2)

/-- The three blocks of the stack: 8 zero bytes below `sp`, the words, the names. -/
def stackBlocks (args : List (List UInt8)) : List (Nat × List UInt8) :=
  [(sp - 8, List.replicate 8 0), (sp, words args (namesAt args)), (namesAt args, names args)]

/-- **The blocks of the memory**: the loaded segments of the file, and the stack. -/
def blocks (f : File) (args : List (List UInt8)) : List (Nat × List UInt8) :=
  (f.loaded.map fun g => (g.addr, segBytes f g)) ++ stackBlocks args

/-- **The state**: `pc` is the entry address, `rsp` is `sp`, every other register is 0, every flag is clear, the memory
holds the blocks, and no file has been opened. -/
def entryState (f : File) (args : List (List UInt8)) : Proc where
  m := { data := { regs := { rsp := UInt64.ofBitVec (BitVec.ofNat 64 sp) }, dmem := store (blocks f args) },
         pc := Int64.ofNat f.entry }
  input := none

section

variable {f : File} {args : List (List UInt8)}

theorem stack_apart : (stackBlocks args).Pairwise Apart := by
  have hw := words_length args (namesAt args)
  have hr : (List.replicate 8 (0 : UInt8)).length = 8 := List.length_replicate
  have hs : sp = 0x7ff000000000 := rfl
  have hn : namesAt args = sp + 8 * (args.length + 2) := rfl
  refine List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_singleton _ _⟩⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl (by dsimp only; omega)
    · rw [List.mem_singleton.mp hb]
      exact .inl (by dsimp only; omega)
  · rw [List.mem_singleton.mp hb]
    exact .inl (by dsimp only; omega)

variable (hdis : f.loaded.Pairwise fun g h => g.addr + g.memsz ≤ h.addr)
  (hend : ∀ g ∈ f.loaded, g.addr + g.memsz ≤ 2 ^ 32) (hn : args.length < 2 ^ 32)
  (hl : (args.map List.length).sum < 2 ^ 32)

/-- Every block of the stack lies between `sp - 8` and `2 ^ 47`. -/
theorem stack_range (hn : args.length < 2 ^ 32) (hl : (args.map List.length).sum < 2 ^ 32) :
    ∀ b ∈ stackBlocks args, sp - 8 ≤ b.1 ∧ b.1 + b.2.length ≤ 2 ^ 47 := by
  have hw := words_length args (namesAt args)
  have hm := names_length args
  have hr : (List.replicate 8 (0 : UInt8)).length = 8 := List.length_replicate
  have hs : sp = 0x7ff000000000 := rfl
  have hna : namesAt args = sp + 8 * (args.length + 2) := rfl
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · dsimp only; omega
  rcases List.mem_cons.mp hb with rfl | hb
  · dsimp only; omega
  rw [List.mem_singleton.mp hb]
  dsimp only; omega

include hdis hend hn hl

theorem blocks_apart : (blocks f args).Pairwise Apart := by
  refine List.pairwise_append.mpr ⟨?_, stack_apart, fun b hb c hc => ?_⟩
  · refine List.pairwise_map.mpr (hdis.imp fun h => .inl ?_)
    rw [segBytes_length]
    exact h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
    have h1 := hend g hg
    have h2 := (stack_range hn hl c hc).1
    have hs : sp = 0x7ff000000000 := rfl
    refine .inl ?_
    rw [segBytes_length]
    omega

omit hdis in
theorem blocks_fit : ∀ b ∈ blocks f args, b.1 + b.2.length ≤ 2 ^ 64 := by
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
    have h1 := hend g hg
    rw [segBytes_length]
    omega
  · have := (stack_range hn hl b hb).2
    omega

/-- The byte `i` of a block of the memory. -/
theorem mem_get {b : Nat × List UInt8} (hb : b ∈ blocks f args) {i : Nat} (hi : i < b.2.length) :
    (store (blocks f args))[BitVec.ofNat 64 (b.1 + i)]? = b.2[i]? :=
  store_get (blocks_apart hdis hend hn hl) (blocks_fit hend hn hl) hb hi

/-- **The command line is in the memory at `sp`, as the operating system leaves it.** -/
theorem args_at (h0 : ∀ a ∈ args, (0 : UInt8) ∉ a) : ArgsAt (store (blocks f args)) (BitVec.ofNat 64 sp) args := by
  have hs : sp = 0x7ff000000000 := rfl
  have hna : namesAt args = sp + 8 * (args.length + 2) := rfl
  have hw := words_length args (namesAt args)
  have hm := names_length args
  have word : ∀ j, j < 8 * (args.length + 2) →
      (store (blocks f args))[BitVec.ofNat 64 (sp + j)]? = (words args (namesAt args))[j]? := fun j hj =>
    mem_get hdis hend hn hl (b := (sp, words args (namesAt args))) (List.mem_append_right _ (by simp [stackBlocks]))
      (by dsimp only; omega)
  have name : ∀ j, j < (names args).length →
      (store (blocks f args))[BitVec.ofNat 64 (namesAt args + j)]? = (names args)[j]? := fun j hj =>
    mem_get hdis hend hn hl (b := (namesAt args, names args)) (List.mem_append_right _ (by simp [stackBlocks])) hj
  unfold ArgsAt CStr
  refine ⟨?_, hasAt_of fun j hj => ?_, fun i hi => ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Int.toBytes_length] at hj
    rw [word j (by omega), words_count _ _ hj]
  · have hle := nameOff_le args i hi
    refine ⟨BitVec.ofNat 64 (namesAt args + nameOff args i), ?_,
      ⟨hasAt_of fun j hj => ?_, h0 _ (List.getElem_mem hi), ?_⟩, ofNat_ne_zero (by omega) (by omega),
      fun x hx hs' => ?_⟩
    · rw [← BitVec.ofNat_add]
      refine hasAt_of fun j hj => ?_
      rw [Int.toBytes_length] at hj
      rw [Nat.add_assoc, word _ (by omega), words_addr _ _ hi hj]
    · rw [List.length_append, List.length_singleton] at hj
      rw [Nat.add_assoc, name _ (by omega), names_get args i hi j hj]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [ofNat_sub_8 (by omega) (by omega)] at hs'
      have a1 := in_block (a := namesAt args + nameOff args i) (n := args[i].length + 1)
        (by omega) (Nat.lt_succ_of_le hx)
      have a2 := in_block (a := sp - 8) (n := 8) (by omega) hs'
      omega

end

/-- **A state in which the operating system starts a process of `f` with the command line `args` exists.** -/
theorem _root_.Doppio.entry_exists (f : File) (hdis : f.loaded.Pairwise fun g h => g.addr + g.memsz ≤ h.addr)
    (hend : ∀ g ∈ f.loaded, g.addr + g.memsz ≤ 2 ^ 32) (args : List (List UInt8)) (h0 : ∀ a ∈ args, 0 ∉ a)
    (hn : args.length < 2 ^ 32) (hl : (args.map List.length).sum < 2 ^ 32) : ∃ p, Entry f args p := by
  have hs : sp = 0x7ff000000000 := rfl
  have e : BitVec.ofNat 64 sp - 8#64 = BitVec.ofNat 64 (sp - 8) := ofNat_sub_8 (by omega) (by omega)
  refine ⟨entryState f args, ⟨rfl, rfl, fun g hg i hi => ?_, (by decide : sp % 16 = 0),
    fun x hx => ?_,
    args_at hdis hend hn hl h0, rfl⟩⟩
  · show (store (blocks f args))[BitVec.ofNat 64 (g.addr + i)]? = _
    rw [← segBytes_get f g hi]
    exact mem_get hdis hend hn hl (b := (g.addr, segBytes f g))
      (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)) (by rw [segBytes_length]; exact hi)
  · have hx' : (x - (BitVec.ofNat 64 sp - 8#64)).toNat < 8 := hx
    rw [e] at hx'
    have a := in_block (a := sp - 8) (n := 8) (by omega) hx'
    refine ⟨?_, ?_⟩
    · show x ∈ store (blocks f args)
      have h := mem_get hdis hend hn hl (b := (sp - 8, List.replicate 8 0))
        (List.mem_append_right _ (by simp [stackBlocks])) (i := (x - BitVec.ofNat 64 (sp - 8)).toNat)
        (by rw [List.length_replicate]; exact hx')
      rw [BitVec.ofNat_add, ← eq_add_of_sub] at h
      refine mem_iff_isSome_getElem?.mpr ?_
      rw [h, List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hx')]
      rfl
    · rintro ⟨g, hg, h1, h2⟩
      have := hend g hg
      omega

/-- **The same for a program file with a `Layer`**: its segments lie one after the other and end below `2 ^ 32`. -/
theorem _root_.Doppio.Layer.entry_exists {f : File} {code ro : Program} (Λ : Layer f code ro)
    (args : List (List UInt8)) (h0 : ∀ a ∈ args, 0 ∉ a) (hn : args.length < 2 ^ 32)
    (hl : (args.map List.length).sum < 2 ^ 32) : ∃ p, Entry f args p := by
  obtain ⟨h1, h2, h3, h4⟩ := Λ.order
  have hm := Λ.memsz_eq
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
  obtain ⟨m1, m2, m3, m4⟩ := hm
  refine Doppio.entry_exists f ?_ ?_ args h0 hn hl
  · rw [Λ.loaded_eq]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, false_implies, implies_true]
    omega
  · rw [Λ.loaded_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega

/-- The words of `leap f` in that state: 2, the addresses `0x7ff000000020` and `0x7ff000000025`, and 0. -/
example : words [[108, 101, 97, 112], [102]] (namesAt [[108, 101, 97, 112], [102]]) =
    [2, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 240, 127, 0, 0, 37, 0, 0, 0, 240, 127, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Its names: `leap`, a zero byte, `f`, a zero byte. -/
example : names [[108, 101, 97, 112], [102]] = [108, 101, 97, 112, 0, 102, 0] := by decide

end Doppio.Witness
