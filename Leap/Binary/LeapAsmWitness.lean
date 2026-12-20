module

public import Leap.Binary.LeapAsm
public import Leap.Bytes.PlaceImage
public import Leap.Start.Mem

/-!
# A kernel's entry state of `leap-asm` exists

THE THEOREMS: `asm_entry_exists_of`, `asm_entry_exists`. The theorems of `Leap/Binary/LeapAsmProof.lean` say what
every run of the process does from a state `p` with `AsmEntry args p` (`Leap/Binary/LeapAsm.lean`): the state in
which the kernel enters a process of `checker/bin/leap-asm` with the command line `args`. This file proves that
such a state exists, so the premise `AsmEntry args p` of those theorems can be met.

* `asm_entry_exists_of`: for every command line `args` whose arguments hold no zero byte, with fewer than `2 ^ 32`
  arguments and fewer than `2 ^ 32` bytes in all the arguments together, there is a state `p` with
  `AsmEntry args p`. The two bounds keep every address of the command line below `2 ^ 64`.
* `asm_entry_exists`: the same for the command line `leap f`, whose FILE is `f` (`asm_entry_file`).

The state (`entryState`): `pc` is the address of the first byte of `.text`; `rsp` is `0x7fff0000` and every other
register is 0; every flag is clear; no file is open. Its memory (`entryMem`) holds four blocks of bytes and nothing
else:

* the bytes of `.hand.rodata` at the section's address;
* 152 zero bytes below `rsp`;
* at `rsp` the number of arguments, then the address of each argument, then a zero word, eight bytes each
  (`words`);
* after them the arguments one after another, each followed by a zero byte (`names`).

For `leap f` the words are 2, `0x7fff0020`, `0x7fff0025` and 0, and the seven bytes at `0x7fff0020` are `leap`, a
zero byte, `f` and a zero byte.

The memory holds no environment after the command line and no byte of the other three sections: `AsmEntry` asks
for neither.

The lemmas about the memory are proved for any section and any stack pointer, from inequalities between numbers
(`entry_exists`). `leap-asm` is put in at the end, where the inequalities are about the addresses and the sizes of
its four sections; Lean evaluates none of their bytes.

Nothing in this file is trusted.
-/

public section

namespace Leap.Machine

open Std Std.ExtHashMap
open Leap.Bytes
open ConLecheX86.Start

/-! ## Addresses that are numbers -/

/-- A store of bytes at the address `a` puts the byte `i` of them at the address `a + i`. -/
theorem store_in {m : DataMem} {a : Nat} {bs : List UInt8} (hl : bs.length ≤ 2 ^ 64) {i : Nat}
    (hi : i < bs.length) : (Mem.storeBytes m (BitVec.ofNat 64 a) bs)[BitVec.ofNat 64 (a + i)]? = bs[i]? := by
  rw [BitVec.ofNat_add, List.getElem?_eq_getElem hi]
  exact getElem?_storeBytes_in hl hi

/-- A store of bytes at the address `a` leaves what is at an address below `a` or past the last of them. -/
theorem store_out {m : DataMem} {a x : Nat} {bs : List UInt8} (ha : a + bs.length ≤ 2 ^ 64) (hx : x < 2 ^ 64)
    (h : x < a ∨ a + bs.length ≤ x) :
    (Mem.storeBytes m (BitVec.ofNat 64 a) bs)[BitVec.ofNat 64 x]? = m[BitVec.ofNat 64 x]? := by
  refine getElem?_storeBytes_out (by omega) fun hlt => ?_
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)] at hlt
  omega

/-- The addresses of the bytes of a store are mapped after it. -/
theorem mem_store {m : DataMem} {a x : BitVec 64} {bs : List UInt8} (hl : bs.length ≤ 2 ^ 64)
    (h : (x - a).toNat < bs.length) : x ∈ Mem.storeBytes m a bs := by
  have hs := getElem?_storeBytes_in (m := m) (a := a) hl h
  rw [← eq_add_of_sub] at hs
  exact mem_iff_isSome_getElem?.mpr (by rw [hs]; rfl)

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

/-- The address 152 below the address `a`, for `a` from 152 on. -/
theorem ofNat_sub_152 {a : Nat} (h1 : 152 ≤ a) (h2 : a < 2 ^ 64) :
    BitVec.ofNat 64 a - 152#64 = BitVec.ofNat 64 (a - 152) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## The bytes of a section and of a command line -/

/-- **The bytes of a section**, one by one. -/
def sectionBytes (s : Section) : List UInt8 :=
  (List.range s.size).map fun i => UInt8.ofBitVec (byteAt s i)

/-- They are as many as the section's size says. -/
theorem sectionBytes_length (s : Section) : (sectionBytes s).length = s.size := by
  rw [sectionBytes, List.length_map, List.length_range]

/-- The byte `i` of them is the byte at the offset `i` of the section. -/
theorem sectionBytes_get (s : Section) {i : Nat} (h : i < s.size) :
    (sectionBytes s)[i]? = some (UInt8.ofBitVec (byteAt s i)) := by
  rw [sectionBytes, List.getElem?_map, List.getElem?_range h, Option.map_some]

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

/-! ## The memory -/

/-- **The memory at the kernel's entry** with the stack pointer `sp` and the command line `args`, for a binary
whose section `s` the loader maps: the bytes of `s` at its address; 152 zero bytes below `sp`; the words of the
command line at `sp`; its names after the words. -/
def entryMem (s : Section) (sp : Nat) (args : List (List UInt8)) : DataMem :=
  Mem.storeBytes
    (Mem.storeBytes
      (Mem.storeBytes
        (Mem.storeBytes ∅ (BitVec.ofNat 64 s.addr) (sectionBytes s))
        (BitVec.ofNat 64 (sp - 152)) (List.replicate 152 0))
      (BitVec.ofNat 64 sp) (words args (sp + 8 * (args.length + 2))))
    (BitVec.ofNat 64 (sp + 8 * (args.length + 2))) (names args)

section

variable {s : Section} {sp : Nat} {args : List (List UInt8)}

/-- The bytes of the section are in the memory at the section's address, when the section ends below the 152
bytes of stack and the command line ends below `2 ^ 64`. -/
theorem entryMem_section (hsec : s.addr + s.size + 152 ≤ sp)
    (hend : sp + 8 * (args.length + 2) + (names args).length < 2 ^ 64) {i : Nat} (hi : i < s.size) :
    (entryMem s sp args)[BitVec.ofNat 64 (s.addr + i)]? = some (UInt8.ofBitVec (byteAt s i)) := by
  rw [entryMem, store_out (by omega) (by omega) (Or.inl (by omega)),
    store_out (by rw [words_length]; omega) (by omega) (Or.inl (by omega)),
    store_out (by rw [List.length_replicate]; omega) (by omega) (Or.inl (by omega)),
    store_in (by rw [sectionBytes_length]; omega) (by rw [sectionBytes_length]; exact hi), sectionBytes_get s hi]

/-- The 152 bytes below `sp` are mapped. -/
theorem entryMem_stack {x : BitVec 64} (hx : (x - BitVec.ofNat 64 (sp - 152)).toNat < 152) :
    x ∈ entryMem s sp args := by
  rw [entryMem]
  exact mem_storeBytes (mem_storeBytes (mem_store (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; exact hx)))

/-- The words of the command line are in the memory at `sp`. -/
theorem entryMem_words (hend : sp + 8 * (args.length + 2) + (names args).length < 2 ^ 64) {j : Nat}
    (hj : j < 8 * (args.length + 2)) :
    (entryMem s sp args)[BitVec.ofNat 64 (sp + j)]? = (words args (sp + 8 * (args.length + 2)))[j]? := by
  rw [entryMem, store_out (by omega) (by omega) (Or.inl (by omega)),
    store_in (by rw [words_length]; omega) (by rw [words_length]; exact hj)]

/-- The names of the command line are in the memory after the words. -/
theorem entryMem_names (hend : sp + 8 * (args.length + 2) + (names args).length < 2 ^ 64) {j : Nat}
    (hj : j < (names args).length) :
    (entryMem s sp args)[BitVec.ofNat 64 (sp + 8 * (args.length + 2) + j)]? = (names args)[j]? := by
  rw [entryMem]
  exact store_in (by omega) hj

/-- **The command line is in the memory at `sp`, as the kernel leaves it.** -/
theorem entryMem_args (h0 : ∀ a ∈ args, (0 : UInt8) ∉ a) (hsec : s.addr + s.size + 152 ≤ sp)
    (hend : sp + 8 * (args.length + 2) + (names args).length < 2 ^ 64) :
    ArgsAt (entryMem s sp args) (BitVec.ofNat 64 sp) args := by
  unfold ArgsAt CStr
  refine ⟨?_, hasAt_of fun j hj => ?_, fun i hi => ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Int.toBytes_length] at hj
    rw [entryMem_words hend (by omega), words_count _ _ hj]
  · have hle := nameOff_le args i hi
    refine ⟨BitVec.ofNat 64 (sp + 8 * (args.length + 2) + nameOff args i), ?_,
      ⟨hasAt_of fun j hj => ?_, h0 _ (List.getElem_mem hi), ?_⟩, ofNat_ne_zero (by omega) (by omega),
      fun x hx hs => ?_⟩
    · rw [← BitVec.ofNat_add]
      refine hasAt_of fun j hj => ?_
      rw [Int.toBytes_length] at hj
      rw [Nat.add_assoc, entryMem_words hend (by omega), words_addr _ _ hi hj]
    · rw [List.length_append, List.length_singleton] at hj
      rw [Nat.add_assoc, entryMem_names hend (by omega), names_get args i hi j hj]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [ofNat_sub_152 (by omega) (by omega)] at hs
      have a1 := in_block (a := sp + 8 * (args.length + 2) + nameOff args i) (n := args[i].length + 1)
        (by omega) (Nat.lt_succ_of_le hx)
      have a2 := in_block (a := sp - 152) (n := 152) (by omega) hs
      omega

end

/-! ## The state -/

/-- **The state at the kernel's entry**: `pc` is the entry address; `rsp` is `sp` and every other register is
0; every flag is clear; the memory is `entryMem`; no file is open. -/
def entryState (s : Section) (pc : Int64) (sp : Nat) (args : List (List UInt8)) : Proc where
  m := { data := { regs := { rsp := UInt64.ofBitVec (BitVec.ofNat 64 sp) }, dmem := entryMem s sp args },
         pc := pc }
  file := none

/-- **An entry state exists**, for a binary whose section `s` the loader maps, whose entry address is `pc` and
whose image is `image`: what `AsmEntry` says of `leap-asm`, with the stack pointer `sp`. The stack pointer is
16-byte aligned, the section ends below the 152 bytes of stack, none of those bytes is a byte of the image, and
the words and the names of the command line end below `2 ^ 64`. -/
theorem entry_exists (s : Section) (image : Nat → Prop) (pc : Int64) (sp : Nat) (args : List (List UInt8))
    (h0 : ∀ a ∈ args, (0 : UInt8) ∉ a) (h16 : sp % 16 = 0) (hsec : s.addr + s.size + 152 ≤ sp)
    (hend : sp + 8 * (args.length + 2) + ((args.map List.length).sum + args.length) < 2 ^ 64)
    (himg : ∀ x, sp - 152 ≤ x → x < sp → ¬ image x) :
    ∃ p : Proc, p.m.pc = pc ∧ p.m.data.df = false ∧ p.m.data.regs.rsp.toBitVec.toNat % 16 = 0 ∧
      (∀ x : BitVec 64, (x - (p.m.data.regs.rsp.toBitVec - 152#64)).toNat < 152 → x ∈ p.m.data.dmem) ∧
      (∀ x : BitVec 64, (x - (p.m.data.regs.rsp.toBitVec - 152#64)).toNat < 152 → ¬ image x.toNat) ∧
      (∀ i, i < s.size →
        p.m.data.dmem[BitVec.ofNat 64 (s.addr + i)]? = some (UInt8.ofBitVec (byteAt s i))) ∧
      ArgsAt p.m.data.dmem p.m.data.regs.rsp.toBitVec args ∧ p.file = none := by
  have hend' : sp + 8 * (args.length + 2) + (names args).length < 2 ^ 64 := by
    rw [names_length]
    exact hend
  have e : BitVec.ofNat 64 sp - 152#64 = BitVec.ofNat 64 (sp - 152) := ofNat_sub_152 (by omega) (by omega)
  refine ⟨entryState s pc sp args, rfl, rfl, ?_, fun x hx => ?_, fun x hx => ?_,
    fun i hi => entryMem_section hsec hend' hi, entryMem_args h0 hsec hend', rfl⟩
  · show (BitVec.ofNat 64 sp).toNat % 16 = 0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sp < 2 ^ 64)]
    exact h16
  · have hx' : (x - (BitVec.ofNat 64 sp - 152#64)).toNat < 152 := hx
    rw [e] at hx'
    exact entryMem_stack hx'
  · have hx' : (x - (BitVec.ofNat 64 sp - 152#64)).toNat < 152 := hx
    rw [e] at hx'
    have a := in_block (a := sp - 152) (n := 152) (by omega) hx'
    exact himg _ a.1 (by omega)

/-! ## The entry state of `leap-asm` -/

/-- No section of a list has a byte at an address from `lo` on, when each of them ends at `lo` or below. -/
theorem above_sections {secs : List Section} {lo : Nat} (h : ∀ s ∈ secs, s.addr + s.size ≤ lo) {x : Nat}
    (hx : lo ≤ x) : ¬ ∃ s ∈ secs, s.addr ≤ x ∧ x < s.addr + s.size := by
  rintro ⟨s, hs, -, h2⟩
  have := h s hs
  omega

/-- The four sections of `leap-asm` end below the 152 bytes under the address `0x7fff0000`. -/
theorem asm_sections_below :
    ∀ s ∈ [LeapAsm.startText, LeapAsm.startRodata, LeapAsm.text, LeapAsm.rodata],
      s.addr + s.size ≤ 0x7fff0000 - 152 := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · decide
  rcases List.mem_cons.mp hs with rfl | hs
  · decide
  rcases List.mem_cons.mp hs with rfl | hs
  · decide
  rcases List.mem_cons.mp hs with rfl | hs
  · decide
  · exact absurd hs List.not_mem_nil

/-- **A kernel's entry state of `leap-asm` exists, for every command line** whose arguments hold no zero byte,
with fewer than `2 ^ 32` arguments and fewer than `2 ^ 32` bytes in all of them together. -/
theorem asm_entry_exists_of (args : List (List UInt8)) (h0 : ∀ a ∈ args, (0 : UInt8) ∉ a)
    (hn : args.length < 2 ^ 32) (hl : (args.map List.length).sum < 2 ^ 32) :
    ∃ p : Proc, AsmEntry args p := by
  obtain ⟨p, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    entry_exists LeapAsm.rodata asmImage (LeapAsm.startText.at 0) 0x7fff0000 args h0 (by decide) (by decide)
      (by omega) (fun _ hx _ => above_sections asm_sections_below hx)
  exact ⟨p, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **A kernel's entry state of `leap-asm` exists**, for the command line `leap f`. -/
theorem asm_entry_exists : ∃ p : Proc, AsmEntry [[108, 101, 97, 112], [102]] p :=
  asm_entry_exists_of _ (by decide) (by decide) (by decide)

/-- The FILE of the command line `leap f` is `f`. -/
theorem asm_entry_file : fileArg ([[108, 101, 97, 112], [102]].drop 1) = some [102] := by decide

/-- The words of `leap f` in that state: 2, the addresses `0x7fff0020` and `0x7fff0025`, and 0. -/
example : words [[108, 101, 97, 112], [102]] (0x7fff0000 + 8 * (2 + 2)) =
    [2, 0, 0, 0, 0, 0, 0, 0, 32, 0, 255, 127, 0, 0, 0, 0, 37, 0, 255, 127, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Its names: `leap`, a zero byte, `f`, a zero byte. -/
example : names [[108, 101, 97, 112], [102]] = [108, 101, 97, 112, 0, 102, 0] := by decide

end Leap.Machine
