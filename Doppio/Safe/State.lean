module

public import Doppio.Safe.Step
public import Doppio.Start.Args

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Start.Safe

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap
open Doppio (BlockIn)

/-- **What holds of the sets all along.** `M0` is the memory at the entry. -/
structure Sets (H : Host) (image Ow Ar Rd Wr : Nat → Prop) (M0 : DataMem) : Prop where
  ow_wr : ∀ x, Ow x → Wr x
  wr_rd : ∀ x, Wr x → Rd x
  im_rd : ∀ x, image x → Rd x
  ar_rd : ∀ x, Ar x → Rd x
  /-- A byte that was not mapped at the entry is memory the process mapped itself. -/
  fresh : ∀ x : BitVec 64, x ∉ M0 → Ow x.toNat
  /-- The texts that the start code prints are bytes of the image. -/
  doppio : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__doppio").toBitVec 8
  no_map : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__why_no_map").toBitVec 58
  bad_number : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__why_bad_number").toBitVec 44
  unknown : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__why_unknown").toBitVec 16
  no_file : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__why_no_file").toBitVec 13
  no_open : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__why_no_open").toBitVec 26
  no_read : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__why_no_read").toBitVec 26
  too_large : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__why_too_large").toBitVec 58
  parse_accept : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__why_parse_accept").toBitVec 55
  no_give_back : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__why_no_give_back").toBitVec 34
  bad_code : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__why_bad_code").toBitVec 60
  usage : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__usage").toBitVec 35
  verdict : BlockIn image (@Kraken.Labels.label! (@Host.exe H).labels "_start__verdict").toBitVec 64

/-! ## Blocks -/

theorem blockIn_mono {S S' : Nat → Prop} (h : ∀ x, S x → S' x) {a : BitVec 64} {n : Nat} (hb : BlockIn S a n) :
    BlockIn S' a n := fun i hi => h _ (hb i hi)

/-- A block inside a block. -/
theorem BlockIn.sub {S : Nat → Prop} {a : BitVec 64} {n : Nat} (h : BlockIn S a n) (off len : Nat)
    (hle : off + len ≤ n) : BlockIn S (a + BitVec.ofNat 64 off) len := by
  intro i hi
  have e := h (off + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at e

/-- A block, from its bytes as addresses. -/
theorem blockIn_of_lt {S : Nat → Prop} {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64)
    (h : ∀ x : BitVec 64, (x - a).toNat < n → S x.toNat) : BlockIn S a n :=
  fun i hi => h _ (by rw [sub_add_ofNat (by omega)]; exact hi)

/-- The bytes of a block, as addresses. -/
theorem BlockIn.lt {S : Nat → Prop} {a : BitVec 64} {n : Nat} (h : BlockIn S a n) (x : BitVec 64)
    (hx : (x - a).toNat < n) : S x.toNat := by
  have := h _ hx
  rwa [← eq_add_of_sub] at this

/-- The 8 bytes below the stack pointer after a routine's return are those before the call. -/
theorem slot_back {S : Nat → Prop} {x : BitVec 64} (h : BlockIn S (x - 8#64) 8) :
    BlockIn S (x - 8#64 + 8#64 - 8#64) 8 := by
  rw [sub_add_sub]
  exact h

/-- The address of `label(%rip)`, as Kraken computes it at an instruction that ends at `a`. -/
theorem addr_rip (a l : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 a.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (l - a).toInt) =
      l.toBitVec := by
  have e1 : BitVec.ofInt 64 a.toInt = a.toBitVec := by rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
  have e2 : BitVec.ofInt 64 (l - a).toInt = l.toBitVec - a.toBitVec := by
    rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt, Int64.toBitVec_sub]
  rw [e1, e2, BitVec.setWidth_eq]
  bv_omega

/-- A block at `label(%rip)`. -/
theorem blockIn_rip {S : Nat → Prop} {a l : Int64} {n : Nat} (h : BlockIn S l.toBitVec n) :
    BlockIn S (BitVec.setWidth 64 (BitVec.ofInt 64 a.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (l - a).toInt))
      n := by
  rw [addr_rip]
  exact h

/-! ## What holds of a state -/

/-- **What the checked proofs carry of a state**: the 8 bytes below `rsp` lie in `Wr`; every byte that was mapped in
the entry memory `M0` is mapped. -/
structure Inv (Wr : Nat → Prop) (M0 : DataMem) (d : MachineData) : Prop where
  slot : BlockIn Wr (d.regs.rsp.toBitVec - 8#64) 8
  mono : ∀ x : BitVec 64, x ∈ M0 → x ∈ d.dmem

/-- The same of a state with the same stack pointer and a memory that keeps what was mapped. -/
theorem Inv.keeps {Wr : Nat → Prop} {M0 : DataMem} {d d' : MachineData} (h : Inv Wr M0 d)
    (hsp : d'.regs.rsp.toBitVec = d.regs.rsp.toBitVec) (hm : ∀ x : BitVec 64, x ∈ d.dmem → x ∈ d'.dmem) :
    Inv Wr M0 d' :=
  ⟨hsp ▸ h.slot, fun x hx => hm x (h.mono x hx)⟩

/-- **The bytes of the name at `rbx` lie in `Ar`**, when `rbx` is not 0. -/
def NamedA (Ar : Nat → Prop) (m : DataMem) (rbx : BitVec 64) : Prop :=
  rbx ≠ 0#64 → ∀ path : List UInt8, CStr m rbx path →
    ∀ x : BitVec 64, (x - rbx).toNat ≤ path.length → Ar x.toNat

/-- **The bytes of the command line lie in `Ar`**: the number of arguments and the addresses of the arguments at `sp`,
and the bytes of each argument, its zero byte counted. -/
structure ArgsA (Ar : Nat → Prop) (args : List (List UInt8)) (sp : BitVec 64) (m : DataMem) : Prop where
  cells : ∀ x : BitVec 64, (x - sp).toNat < 8 * (args.length + 1) → Ar x.toNat
  bytes : ∀ (j : Nat) (h : j < args.length) (p : BitVec 64),
    HasAt m (sp + BitVec.ofNat 64 (8 + 8 * j)) (Int.toBytes 8 p.toInt) →
    ∀ x : BitVec 64, (x - p).toNat ≤ args[j].length → Ar x.toNat

end ConLecheX86.Start.Safe
