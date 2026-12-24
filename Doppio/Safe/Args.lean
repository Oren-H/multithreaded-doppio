module

public import Doppio.Start.Args
public import Doppio.Safe.Fail
import all Doppio.Start.Text
import Doppio.Safe.Tactic
import Kraken.Tactics
import Kraken.X64.Sep

open Kraken.X64

@[expose] public section

namespace ConLecheX86.Start.Safe

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap
open Doppio (BlockIn)

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image Ow Ar Rd Wr : Nat → Prop)
  (M0 : DataMem) (isFile : ZeroMeans)

/-- **What the checked proof carries of the memory `m` while the command line is read.** -/
structure ReadingA (Ar Wr : Nat → Prop) (M0 : DataMem) (args : List (List UInt8)) (sp : BitVec 64) (m : DataMem) :
    Prop where
  slot : BlockIn Wr (sp - 8#64) 8
  mono : ∀ x : BitVec 64, x ∈ M0 → x ∈ m
  args : ArgsA Ar args sp m

/-- The 8 bytes below `rsp` lie in `Wr`. -/
theorem ReadingA.slotAt {Ar Wr : Nat → Prop} {M0 : DataMem} {args : List (List UInt8)} {sp : BitVec 64}
    {m : DataMem} (h : ReadingA Ar Wr M0 args sp m) {r : Reg64s} (hsp : r.rsp.toBitVec = sp) :
    BlockIn Wr (r.rsp.toBitVec - 8#64) 8 := hsp ▸ h.slot

def ArgPost (himg : X86WP.Heap.Heap) (inp : Option Input) (q : Proc) : Prop :=
  @Ended (host rest) isFile q ∨
    (q.m.pc = (Start.code ++ rest).toExecutable.addrOf 62 ∧ q.input = inp ∧
      Parsed image isFile himg q.m.data ∧ NamedA Ar q.m.data.dmem q.m.data.regs.rbx.toBitVec ∧
      Inv Wr M0 q.m.data)

/-- **The reading of the command line, checked.** -/
def ArgsRead : Prop :=
  ∀ (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (p : Proc), StartState rest image himg args p →
    ReadingA Ar Wr M0 args p.m.data.regs.rsp.toBitVec p.m.data.dmem →
    (∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path) →
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg none) p

/-- A run that ends is a run that ends the reading of the command line. -/
theorem die_goal {himg : X86WP.Heap.Heap} {inp : Option Input} {p : Proc}
    (h : Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (@Ended (host rest) isFile) p) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp) p :=
  eventually_weaken _ _ _ _ (fun _ h => Or.inl h) h

/-- **The byte `k` of the string at a register may be read**: the access of a `cmpb` or `movzbl` at the address
Kraken computes for `k(%reg)`. -/
theorem str_acc {S : Nat → Prop} {m : DataMem} {p : UInt64} {s : List UInt8} (hc : CStr m p.toBitVec s)
    (hsA : ∀ x : BitVec 64, (x - p.toBitVec).toNat ≤ s.length → S x.toNat) (K : Int64) {k : Nat}
    (hK : K.toBitVec = BitVec.ofNat 64 k) (hk : k ≤ s.length) :
    BlockIn S (BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 p.toNat).toInt +
        BitVec.ofInt 64 0 + BitVec.ofInt 64 K.toInt)) 1 := by
  rw [addr_disp p K, hK]
  have hb := hc.2.2
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  have e : p.toBitVec + BitVec.ofNat 64 k + BitVec.ofNat 64 0 = p.toBitVec + BitVec.ofNat 64 k := by simp
  rw [e]
  exact hsA _ (by rw [sub_add_ofNat (by omega)]; exact hk)

/-- The bytes of the rest of a string after its first byte are bytes of the string. -/
theorem tail_in {S : Nat → Prop} {m : DataMem} {p : BitVec 64} {c : UInt8} {t : List UInt8}
    (hc : CStr m p (c :: t)) (hsA : ∀ x : BitVec 64, (x - p).toNat ≤ (c :: t).length → S x.toNat) :
    ∀ x : BitVec 64, (x - (p + 1#64)).toNat ≤ t.length → S x.toNat := by
  intro x hx
  refine hsA x ?_
  have hb := hc.2.2
  simp only [List.length_cons] at hb ⊢
  have e1 := BitVec.toNat_sub x (p + 1#64)
  have e2 := BitVec.toNat_sub x p
  have e3 := BitVec.toNat_add p 1#64
  have e4 : (1#64 : BitVec 64).toNat = 1 := rfl
  have := x.isLt
  have := p.isLt
  omega

variable {image} in
/-- **`Reading.arg_sep` with what the checked proof needs besides**: the cell of the argument's address may be read,
and the bytes of the argument lie in `Ar`. -/
theorem arg_sepS (G : Sets (host rest) image Ow Ar Rd Wr M0) {himg : X86WP.Heap.Heap} {args : List (List UInt8)}
    {sp : BitVec 64} {r : Reg64s} {df : Bool} {m : DataMem} (h : Reading image himg args sp r df m)
    (hA : ReadingA Ar Wr M0 args sp m) {j : Nat} (hj : j < args.length) (hbp : r.rbp.toNat = j) :
    ∃ p : BitVec 64, CStr m p args[j] ∧ p ≠ 0#64 ∧
      (∀ x : BitVec 64, (x - p).toNat ≤ args[j].length → ¬ (x - (sp - 8#64)).toNat < 8) ∧
      (∀ x : BitVec 64, (x - p).toNat ≤ args[j].length → Ar x.toNat) ∧
      BlockIn Rd (BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 r.rsp.toNat).toInt +
          BitVec.ofInt 64 ((BitVec.ofNat 64 r.rbp.toNat).toInt * ((8 : Nat) : Int)) +
          BitVec.ofInt 64 (Int64.toInt 8))) 8 ∧
      (Eq ((Int.toBytes 8 p.toInt).At (BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 r.rsp.toNat).toInt +
          BitVec.ofInt 64 ((BitVec.ofNat 64 r.rbp.toNat).toInt * ((8 : Nat) : Int)) +
          BitVec.ofInt 64 (Int64.toInt 8)))) ⋆
        Eq (without m (BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 r.rsp.toNat).toInt +
          BitVec.ofInt 64 ((BitVec.ofNat 64 r.rbp.toNat).toInt * ((8 : Nat) : Int)) +
          BitVec.ofInt 64 (Int64.toInt 8))) 8)) m := by
  obtain ⟨hb, -, hall⟩ := h.argv
  obtain ⟨p, hp, hc, hnz, hoff⟩ := hall j hj
  refine ⟨p, hc, hnz, hoff, hA.args.bytes j hj p hp, ?_, ?_⟩
  all_goals
    have hy : r.rbp.toBitVec = BitVec.ofNat 64 j := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hbp)
    have ea : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 r.rsp.toNat).toInt +
        BitVec.ofInt 64 ((BitVec.ofNat 64 r.rbp.toNat).toInt * ((8 : Nat) : Int)) +
        BitVec.ofInt 64 (Int64.toInt 8)) = sp + BitVec.ofNat 64 (8 + 8 * j) := by
      rw [addr_bid r.rsp r.rbp 8, h.rsp, hy]
      have e8 : (8 : Int64).toBitVec = 8#64 := rfl
      rw [e8]
      bv_omega
    rw [ea]
  · refine blockIn_of_lt (by omega) fun x hx => G.ar_rd _ (hA.args.cells x ?_)
    have e1 := BitVec.toNat_sub x (sp + BitVec.ofNat 64 (8 + 8 * j))
    have e2 := BitVec.toNat_sub x sp
    have e3 := BitVec.toNat_add sp (BitVec.ofNat 64 (8 + 8 * j))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 + 8 * j < 2 ^ 64 by omega)] at e3
    have := x.isLt
    have := sp.isLt
    omega
  · have := focus hp (by rw [Int.toBytes_length]; omega)
    rwa [Int.toBytes_length] at this

def Next (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (inp : Option Input) (i : Nat) :
    Prop :=
  ∀ d' : MachineData, Reading image himg args sp d'.regs d'.df d'.dmem →
    ReadingA Ar Wr M0 args sp d'.dmem → NamedA Ar d'.dmem d'.regs.rbx.toBitVec →
    (1 ≤ d'.regs.r12.toNat ∧ d'.regs.r12.toNat ≤ 65536) →
    i < d'.regs.rbp.toNat → Named args sp d'.dmem d'.regs.rbx.toBitVec d'.regs.rbp.toNat →
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d', (Start.code ++ rest).toExecutable.addrOf 5⟩, inp⟩

/-- 59 (`_start__next`): the next argument: `incq %rbp`, and back to the loop's head. -/
theorem next_run (E : @OsEntries (host rest)) (d : MachineData) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem) (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hg : 1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536)
    (hi : i ≤ d.regs.rbp.toNat) (hlt : d.regs.rbp.toNat < args.length)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 59⟩, inp⟩ := by
  have hb := hR.argv.1
  apply sysS_run rest E
  sym =>
  kstep 2
  tactic =>
  try rw [lbl_arg rest]
  rename_i vr str
  have hvr : vr = d.regs.rbp.toBitVec + 1 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1 : (1 : BitVec 64).toNat = 1 := rfl
  have e2 : d.regs.rbp.toNat = d.regs.rbp.toBitVec.toNat := rfl
  have hidx : vr.toNat = d.regs.rbp.toNat + 1 := by
    rw [hvr, BitVec.toNat_add, e1]
    omega
  refine .done _ (hnext _ (hR.regs rfl rfl) hA hNA hg ?_ ?_)
  · show i < vr.toNat
    omega
  · show Named args sp d.dmem d.regs.rbx.toBitVec vr.toNat
    rw [hidx]
    exact hN

/-- 55 (`_start__file`): an argument that does not begin with `-`: a failure if a file was named already. Else
it is the FILE of the command line, and `rbx` becomes its address; then the next argument. -/
theorem file_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hd : s.head? ≠ some 45)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 55⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.rbx.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  refine allS_ite (fun _ => ?_) (fun hz => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have h0 : d.regs.rbx.toBitVec = 0#64 := by
      rw [← hvt]
      apply Classical.byContradiction
      intro hn
      apply hz
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]
      exact hn
    sym =>
    kstep 1
    tactic =>
    refine .done _ (next_run rest image Ow Ar Rd Wr M0 isFile E _ inp himg args sp i (hR.toReading.regs rfl rfl)
      hA ?_ hR.gib (Nat.le_of_eq hR.idx.symm) (by rw [hR.idx]; exact hR.lt) ?_ hnext)
    · show NamedA Ar d.dmem d.regs.rsi.toBitVec
      intro _ path hc x hx
      exact hsA x (by rw [CStr.unique hR.str hc]; exact hx)
    · show Named args sp d.dmem d.regs.rsi.toBitVec (d.regs.rbp.toNat + 1)
      rw [hR.idx]
      exact hR.named.file h0 hR.arg hd hR.str hR.nz hR.off

/-- 49 (`_start__number`): the end of the number of GiB: 0 or above 65536 is a failure; else the next
argument. -/
theorem number_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem) (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hi : i ≤ d.regs.rbp.toNat) (hlt : d.regs.rbp.toNat < args.length)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 49⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = d.regs.r12.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  refine allS_ite (fun _ => ?_) (fun hz => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_bad_number rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.cell (hA.slotAt hR.rsp)))
  · have hpos : 1 ≤ d.regs.r12.toBitVec.toNat := by
      apply Classical.byContradiction
      intro hn
      apply hz
      rw [hvt, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [show (BitVec.zero 64).toNat = 0 from rfl]
      omega
    sym =>
    kstep 2
    tactic =>
    rename_i v st
    have hv : v = d.regs.r12.toBitVec - 65536#64 := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    clear_value v st
    subst hv
    rw [ja_cond]
    by_cases hgt : (65536#64 : BitVec 64).toNat < d.regs.r12.toBitVec.toNat
    · simp only [hgt, decide_true, ↓reduceIte]
      exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
        (die_bad_number rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.cell (hA.slotAt hR.rsp)))
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      try rw [lbl_next rest]
      have e : (65536#64 : BitVec 64).toNat = 65536 := rfl
      exact .done _ (next_run rest image Ow Ar Rd Wr M0 isFile E _ inp himg args sp i (hR.regs rfl rfl) hA hNA
        ⟨hpos, by show d.regs.r12.toBitVec.toNat ≤ 65536; omega⟩ hi hlt hN hnext)

/-- 36 (`_start__digit`), one round of the loop over the bytes of the number of GiB. -/
theorem digit_body (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (t : List UInt8) (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem) (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hi : i ≤ d.regs.rbp.toNat) (hlt : d.regs.rbp.toNat < args.length)
    (hs : CStr d.dmem d.regs.rsi.toBitVec t)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ t.length → Ar x.toNat)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i)
    (hloop : ∀ (c : UInt8) (t' : List UInt8) (d' : MachineData), t = c :: t' →
      Reading image himg args sp d'.regs d'.df d'.dmem →
      ReadingA Ar Wr M0 args sp d'.dmem → NamedA Ar d'.dmem d'.regs.rbx.toBitVec → i ≤ d'.regs.rbp.toNat →
      d'.regs.rbp.toNat < args.length → CStr d'.dmem d'.regs.rsi.toBitVec t' →
      (∀ x : BitVec 64, (x - d'.regs.rsi.toBitVec).toNat ≤ t'.length → Ar x.toNat) →
      Named args sp d'.dmem d'.regs.rbx.toBitVec (d'.regs.rbp.toNat + 1) →
      Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
        ⟨⟨d', (Start.code ++ rest).toExecutable.addrOf 36⟩, inp⟩) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 36⟩, inp⟩ := by
  have hfs := hs.sep (K := 0) (k := 0) rfl (Nat.zero_le _)
  have hacc := str_acc hs (fun x hx => G.ar_rd _ (hsA x hx)) (K := 0) (k := 0) rfl (Nat.zero_le _)
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 2
  tactic =>
  refine allS_ite (fun hz => ?_) (fun hz => ?_)
  · exact .done _ (number_run rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i (hR.regs rfl rfl) hA hNA
      hi hlt hN hnext)
  · rename_i vt _
    have hvt : vt = BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.ofInt 8 (Int.ofBytes [cbyte t 0])))) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.and_self]
    have hne : (cbyte t 0).toBitVec ≠ 0#8 := by
      intro h0
      apply hz
      rw [hvt, byte_val, h0]
      rfl
    have hlen : 0 + 1 ≤ t.length := cbyte_lt rfl hne
    obtain ⟨c, t', rfl⟩ : ∃ c t', t = c :: t' := by
      cases t with
      | nil => exact absurd hlen (by simp)
      | cons c t' => exact ⟨c, t', rfl⟩
    sym =>
    kstep 3
    tactic =>
    refine allS_ite (fun _ => ?_) (fun _ => ?_)
    · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
        (die_bad_number rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.cell (hA.slotAt hR.rsp)))
    · sym =>
      kstep 2
      tactic =>
      refine allS_ite (fun _ => ?_) (fun _ => ?_)
      · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
          (die_bad_number rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.cell (hA.slotAt hR.rsp)))
      · sym =>
        kstep 4
        tactic =>
        try rw [lbl_digit rest]
        refine .done _ (hloop c t' _ rfl (hR.regs rfl rfl) hA hNA hi hlt ?_ ?_ hN)
        · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
            BitVec.setWidth_eq]
          exact hs.tail
        · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
            BitVec.setWidth_eq]
          exact tail_in hs hsA

/-- 36 (`_start__digit`): the loop over the bytes of the number of GiB ends the reading of the command line, by
induction on the bytes left. -/
theorem digit_loop (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) (t : List UInt8) :
    ∀ d : MachineData, Reading image himg args sp d.regs d.df d.dmem →
      ReadingA Ar Wr M0 args sp d.dmem → NamedA Ar d.dmem d.regs.rbx.toBitVec → i ≤ d.regs.rbp.toNat →
      d.regs.rbp.toNat < args.length → CStr d.dmem d.regs.rsi.toBitVec t →
      (∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ t.length → Ar x.toNat) →
      Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1) →
      Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
        ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 36⟩, inp⟩ := by
  induction t with
  | nil =>
    intro d hR hA hNA hi hlt hs hsA hN
    exact digit_body rest image Ow Ar Rd Wr M0 isFile G E d inp himg args sp i [] hR hA hNA hi hlt hs hsA hN hnext
      (fun c t' d' he => absurd he (by simp))
  | cons c t ih =>
    intro d hR hA hNA hi hlt hs hsA hN
    refine digit_body rest image Ow Ar Rd Wr M0 isFile G E d inp himg args sp i (c :: t) hR hA hNA hi hlt hs hsA
      hN hnext ?_
    intro c' t' d' he hR' hA' hNA' hi' hlt' hs' hsA' hN'
    obtain ⟨-, rfl⟩ := List.cons.inj he
    exact ih d' hR' hA' hNA' hi' hlt' hs' hsA' hN'

/-- 32: after `--work-gib`: no argument follows: a failure. Else the next argument is the number: its address
is read, the number starts at 0, and the loop over its bytes begins (`digit_loop`). -/
theorem work_arg_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem) (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hi : i ≤ d.regs.rbp.toNat)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec (d.regs.rbp.toNat + 1))
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 32⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 2
  tactic =>
  rename_i v st
  have hv : v = d.regs.rbp.toBitVec - d.regs.r14.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [jae_cond]
  by_cases hge : d.regs.r14.toBitVec.toNat ≤ d.regs.rbp.toBitVec.toNat
  · simp only [hge, decide_true, ↓reduceIte]
    exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.cell (hA.slotAt hR.rsp)))
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt : d.regs.rbp.toNat < args.length := by
      have h1 : d.regs.r14.toBitVec.toNat = args.length := hR.argc
      have h2 : d.regs.rbp.toNat = d.regs.rbp.toBitVec.toNat := rfl
      omega
    obtain ⟨p, hc, -, -, hpA, hacc, hsep⟩ := arg_sepS rest Ow Ar Rd Wr M0 G hR hA hlt rfl
    sym =>
    kstep 1
    case h_mem => tactic => exact hsep
    case h_len => tactic => exact Int.toBytes_length _ _
    case h_acc => tactic => exact hacc
    kstep 1
    tactic =>
    refine .done _ (digit_loop rest image Ow Ar Rd Wr M0 isFile G E inp himg args sp i hnext
      (args[d.regs.rbp.toNat]'hlt) _ (hR.regs rfl rfl) hA hNA hi hlt ?_ ?_ hN)
    · show CStr d.dmem (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))) _
      rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
      exact hc
    · show ∀ x : BitVec 64, (x - BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))).toNat ≤ _ → _
      rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
      exact hpA

/-- 31: `--work-gib` was read: `incq %rbp`, then `work_arg_run`. -/
theorem work_inc_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem) (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hidx : d.regs.rbp.toNat = i)
    (hlt : i < args.length) (hN : Named args sp d.dmem d.regs.rbx.toBitVec (i + 2))
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 31⟩, inp⟩ := by
  have hb := hR.argv.1
  apply sysS_run rest E
  sym =>
  kstep 1
  tactic =>
  rename_i vr str
  have hvr : vr = d.regs.rbp.toBitVec + 1 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1 : (1 : BitVec 64).toNat = 1 := rfl
  have e2 : d.regs.rbp.toNat = d.regs.rbp.toBitVec.toNat := rfl
  have hidx' : vr.toNat = i + 1 := by
    rw [hvr, BitVec.toNat_add, e1]
    omega
  refine .done _ (work_arg_run rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i (hR.regs rfl rfl) hA hNA
    ?_ ?_ hnext)
  · show i ≤ vr.toNat
    omega
  · show Named args sp d.dmem d.regs.rbx.toBitVec (vr.toNat + 1)
    rw [hidx']
    exact hN

/-- 29: the byte 10 of the argument against the zero byte of `--work-gib`; another byte is a failure. -/
theorem cmp_b10 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 10 ≤ s.length)
    (hp : Pre s workGib 10)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 29⟩, inp⟩ := by
  have hfs := hR.str.sep (10 : Int64) (k := 10) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (10 : Int64) (k := 10) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 10).toBitVec = 0#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 10) 0#8).trans (decide_eq_true hn))
    have hs : s = workGib := eq_of_pre hR.str.2.1 (by decide) (hp.succ hbc rfl)
    exact .done _ (work_inc_run rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i hR.toReading hA
      hNA hR.idx hR.lt (hR.named.work (hs ▸ hR.arg)) hnext)

/-- 27: the byte 9 of the argument against 'b' of `--work-gib`; another byte is a failure. -/
theorem cmp_b9 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 9 ≤ s.length)
    (hp : Pre s workGib 9)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 27⟩, inp⟩ := by
  have hfs := hR.str.sep (9 : Int64) (k := 9) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (9 : Int64) (k := 9) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 9).toBitVec = 98#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 9) 98#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b10 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 25: the byte 8 of the argument against 'i' of `--work-gib`; another byte is a failure. -/
theorem cmp_b8 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 8 ≤ s.length)
    (hp : Pre s workGib 8)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 25⟩, inp⟩ := by
  have hfs := hR.str.sep (8 : Int64) (k := 8) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (8 : Int64) (k := 8) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 8).toBitVec = 105#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 8) 105#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b9 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 23: the byte 7 of the argument against 'g' of `--work-gib`; another byte is a failure. -/
theorem cmp_b7 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 7 ≤ s.length)
    (hp : Pre s workGib 7)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 23⟩, inp⟩ := by
  have hfs := hR.str.sep (7 : Int64) (k := 7) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (7 : Int64) (k := 7) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 7).toBitVec = 103#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 7) 103#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b8 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 21: the byte 6 of the argument against '-' of `--work-gib`; another byte is a failure. -/
theorem cmp_b6 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 6 ≤ s.length)
    (hp : Pre s workGib 6)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 21⟩, inp⟩ := by
  have hfs := hR.str.sep (6 : Int64) (k := 6) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (6 : Int64) (k := 6) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 6).toBitVec = 45#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 6) 45#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b7 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 19: the byte 5 of the argument against 'k' of `--work-gib`; another byte is a failure. -/
theorem cmp_b5 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 5 ≤ s.length)
    (hp : Pre s workGib 5)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 19⟩, inp⟩ := by
  have hfs := hR.str.sep (5 : Int64) (k := 5) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (5 : Int64) (k := 5) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 5).toBitVec = 107#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 5) 107#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b6 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 17: the byte 4 of the argument against 'r' of `--work-gib`; another byte is a failure. -/
theorem cmp_b4 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 4 ≤ s.length)
    (hp : Pre s workGib 4)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 17⟩, inp⟩ := by
  have hfs := hR.str.sep (4 : Int64) (k := 4) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (4 : Int64) (k := 4) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 4).toBitVec = 114#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 4) 114#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b5 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 15: the byte 3 of the argument against 'o' of `--work-gib`; another byte is a failure. -/
theorem cmp_b3 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 3 ≤ s.length)
    (hp : Pre s workGib 3)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 15⟩, inp⟩ := by
  have hfs := hR.str.sep (3 : Int64) (k := 3) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (3 : Int64) (k := 3) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 3).toBitVec = 111#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 3) 111#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b4 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 13: the byte 2 of the argument against 'w'; another byte is a failure. -/
theorem cmp_b2 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 2 ≤ s.length)
    (hp : Pre s workGib 2)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 13⟩, inp⟩ := by
  have hfs := hR.str.sep (2 : Int64) (k := 2) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (2 : Int64) (k := 2) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 2).toBitVec = 119#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 2) 119#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b3 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 11: the byte 1 of the argument against '-'; another byte is a failure. -/
theorem cmp_b1 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 1 ≤ s.length)
    (hp : Pre s workGib 1)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 11⟩, inp⟩ := by
  have hfs := hR.str.sep (1 : Int64) (k := 1) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (1 : Int64) (k := 1) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun _ => ?_) (fun hc => ?_)
  · exact .done _ (die_goal rest image Ow Ar Rd Wr M0 isFile
      (die_unknown rest image Ow Ar Rd Wr M0 isFile G E _ inp hR.toReading.cell (hA.slotAt hR.rsp)))
  · have hbc : (cbyte s 1).toBitVec = 45#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 1) 45#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b2 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) (hp.succ hbc rfl) hnext)

/-- 9: the byte 0 of the argument against '-'; another byte: the argument does not begin with `-`
(`file_run`). -/
theorem cmp_b0 (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64) (i : Nat)
    (s : List UInt8) (hR : Round image himg args sp i s d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hsA : ∀ x : BitVec 64, (x - d.regs.rsi.toBitVec).toNat ≤ s.length → Ar x.toNat)
    (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hk : 0 ≤ s.length)
    (hnext : Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp i) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 9⟩, inp⟩ := by
  have hfs := hR.str.sep (0 : Int64) (k := 0) rfl hk
  have hacc := str_acc hR.str (fun x hx => G.ar_rd _ (hsA x hx)) (0 : Int64) (k := 0) rfl hk
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => rfl
  case h_acc => tactic => exact hacc
  kstep 1
  tactic =>
  refine allS_ite (fun hne => ?_) (fun hc => ?_)
  · have hd : (cbyte s 0).toBitVec ≠ 45#8 := of_decide_eq_true ((jne_cond (cbyte s 0) 45#8).symm.trans hne)
    exact .done _ (file_run rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA (head_ne hd)
      hnext)
  · have hbc : (cbyte s 0).toBitVec = 45#8 :=
      Classical.byContradiction fun hn => hc ((jne_cond (cbyte s 0) 45#8).trans (decide_eq_true hn))
    exact .done _ (cmp_b1 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp i s hR hA hsA hNA
      (cbyte_lt hbc (by decide)) ((Pre.zero s workGib).succ hbc rfl) hnext)

/-- 5 (`_start__arg`), one round of the loop over the arguments: no argument is left: `_start__parsed`, in the
state `Parsed`. Else the argument's address is read and its bytes are compared (`cmp_b0`). -/
theorem arg_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64)
    (hR : Reading image himg args sp d.regs d.df d.dmem)
    (hA : ReadingA Ar Wr M0 args sp d.dmem) (hNA : NamedA Ar d.dmem d.regs.rbx.toBitVec)
    (hg : 1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536)
    (hN : Named args sp d.dmem d.regs.rbx.toBitVec d.regs.rbp.toNat)
    (hfile : ∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path)
    (hnext : d.regs.rbp.toNat < args.length →
      Next rest image Ow Ar Rd Wr M0 isFile himg args sp inp d.regs.rbp.toNat) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 5⟩, inp⟩ := by
  apply sysS_run rest E
  sym =>
  kstep 2
  tactic =>
  rename_i v st
  have hv : v = d.regs.rbp.toBitVec - d.regs.r14.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v st
  subst hv
  rw [jae_cond]
  by_cases hge : d.regs.r14.toBitVec.toNat ≤ d.regs.rbp.toBitVec.toNat
  · simp only [hge, decide_true, ↓reduceIte]
    exact .done _ (.done _ (Or.inr ⟨rfl, rfl, Reading.parsed
      (d := { regs := d.regs, zmms := d.zmms, status := st, df := d.df, dmem := d.dmem }) hR hg hN hfile,
      hNA, hA.slotAt hR.rsp, hA.mono⟩))
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt : d.regs.rbp.toNat < args.length := by
      have h1 : d.regs.r14.toBitVec.toNat = args.length := hR.argc
      have h2 : d.regs.rbp.toNat = d.regs.rbp.toBitVec.toNat := rfl
      omega
    obtain ⟨p, hc, hnz, hoff, hpA, hacc, hsep⟩ := arg_sepS rest Ow Ar Rd Wr M0 G hR hA hlt rfl
    sym =>
    kstep 1
    case h_mem => tactic => exact hsep
    case h_len => tactic => exact Int.toBytes_length _ _
    case h_acc => tactic => exact hacc
    kstep 0
    tactic =>
    have e : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt)) = p := BitVec.ofInt_ofBytes_toBytes 64 8 rfl p
    refine .done _ (cmp_b0 rest image Ow Ar Rd Wr M0 isFile G E _ inp himg args sp _
      (args[d.regs.rbp.toNat]'hlt)
      ⟨hR.regs rfl rfl, hg, rfl, hlt, ?_, List.getElem?_eq_getElem hlt, ?_, ?_, hN⟩ hA ?_ hNA (Nat.zero_le _)
      (hnext hlt))
    · show CStr d.dmem (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))) _
      rw [e]
      exact hc
    · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt)) ≠ 0#64
      rw [e]
      exact hnz
    · show ∀ x : BitVec 64, (x - BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))).toNat ≤ _ → _
      rw [e]
      exact hoff
    · show ∀ x : BitVec 64, (x - BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 p.toInt))).toNat ≤ _ → _
      rw [e]
      exact hpA

/-- 5 (`_start__arg`): the loop over the arguments ends the reading of the command line, by induction on the
arguments left. -/
theorem arg_loop (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (inp : Option Input)
    (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64)
    (hfile : ∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path) (n : Nat) :
    ∀ d : MachineData, Reading image himg args sp d.regs d.df d.dmem →
      ReadingA Ar Wr M0 args sp d.dmem → NamedA Ar d.dmem d.regs.rbx.toBitVec →
      (1 ≤ d.regs.r12.toNat ∧ d.regs.r12.toNat ≤ 65536) →
      Named args sp d.dmem d.regs.rbx.toBitVec d.regs.rbp.toNat →
      args.length ≤ d.regs.rbp.toNat + n →
      Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
        ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 5⟩, inp⟩ := by
  induction n with
  | zero =>
    intro d hR hA hNA hg hN hn
    exact arg_run rest image Ow Ar Rd Wr M0 isFile G E d inp himg args sp hR hA hNA hg hN hfile
      fun hlt => absurd hlt (by omega)
  | succ n ih =>
    intro d hR hA hNA hg hN hn
    exact arg_run rest image Ow Ar Rd Wr M0 isFile G E d inp himg args sp hR hA hNA hg hN hfile
      fun _ d' hR' hA' hNA' hg' hi' hN' => ih d' hR' hA' hNA' hg' hN' (by omega)

/-- 0 (`_start`), the kernel's entry: the number of arguments is read; no file, 21 GiB; the argument index 1;
then the loop over the arguments (`arg_loop`). -/
theorem start_run (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) (d : MachineData)
    (inp : Option Input) (himg : X86WP.Heap.Heap) (args : List (List UInt8)) (sp : BitVec 64)
    (hrsp : d.regs.rsp.toBitVec = sp) (hdf : d.df = false) (hal : sp.toNat % 16 = 0)
    (hstack : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → x ∈ d.dmem)
    (hapart : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → ¬ image x.toNat)
    (htab : himg.KMatches d.dmem)
    (htoff : ∀ x : BitVec 64, (x - (sp - 8#64)).toNat < 8 → himg.phys x = none)
    (hargs : ArgsAt d.dmem sp args)
    (hA : ReadingA Ar Wr M0 args sp d.dmem)
    (hfile : ∀ path : List UInt8, fileArg (args.drop 1) = some path → isFile path) :
    Eventually (@sysStepS (host rest) image Ow Ar Rd Wr) (ArgPost rest image Ar Wr M0 isFile himg inp)
      ⟨⟨d, (Start.code ++ rest).toExecutable.addrOf 0⟩, inp⟩ := by
  have hb := hargs.1
  have hfs := focus hargs.2.1 (by rw [Int.toBytes_length]; omega)
  have hacc : BlockIn Rd sp 8 := blockIn_of_lt (by omega) fun x hx => G.ar_rd _ (hA.args.cells x (by omega))
  have ea : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 d.regs.rsp.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 0)) = sp := by
    rw [addr_disp d.regs.rsp 0, hrsp]
    exact BitVec.add_zero _
  rw [← ea] at hfs hacc
  apply sysS_run rest E
  sym =>
  kstep 1
  case h_mem => tactic => exact hfs
  case h_len => tactic => exact Int.toBytes_length _ _
  case h_acc => tactic => exact hacc
  kstep 3
  tactic =>
  refine .done _ (arg_loop rest image Ow Ar Rd Wr M0 isFile G E inp himg args sp hfile args.length _
    ⟨hrsp, hdf, hal, hstack, hapart, htab, htoff, hargs, size_roundtrip args.length (by omega)⟩ hA ?_ ?_ ?_ ?_)
  · rename_i vb _
    have hb0 : BitVec.setWidth 64 vb = 0#64 := by simp (config := { zetaDelta := true })
    intro hne
    exact absurd hb0 hne
  · show 1 ≤ (21#64 : BitVec 64).toNat ∧ (21#64 : BitVec 64).toNat ≤ 65536
    decide
  · rename_i vb _
    have hb0 : BitVec.setWidth 64 vb = 0#64 := by simp (config := { zetaDelta := true })
    exact Or.inl ⟨hb0, rfl⟩
  · omega

/-- **The reading of the command line, checked**: from the kernel's entry state every run of the checked process ends
with a failure line and the exit status 125, or reaches `_start__parsed` in the state `Parsed`. -/
theorem args_read (G : Sets (host rest) image Ow Ar Rd Wr M0) (E : @OsEntries (host rest)) :
    ArgsRead rest image Ow Ar Rd Wr M0 isFile := by
  rintro himg args ⟨⟨d, pc⟩, inp⟩ hs hA hfile
  have hpc : pc = (Start.code ++ rest).toExecutable.addrOf 0 := hs.pc
  subst hpc
  have hinp : inp = none := hs.input
  subst hinp
  exact start_run rest image Ow Ar Rd Wr M0 isFile G E d none himg args d.regs.rsp.toBitVec rfl hs.df hs.aligned
    hs.stack hs.stackApart hs.tablesIn hs.tablesOff hs.argv hA hfile

end ConLecheX86.Start.Safe
