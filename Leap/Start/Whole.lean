module

public import Leap.Start.Run

/-!
# The whole run, from the kernel's entry

ONE STATEMENT OF THIS FILE IS NOT PROVED: `ArgsRead`, a definition. It says that the first 85 directives of the
start code (the reading of the command line, two loops over the arguments' bytes) take the process from the
kernel's entry state either to its end with the exit status 125 or to the directive `_start__parsed` in the state
`Parsed`. No theorem of the repository proves it; the binary's behaviour on the command line is tested
(`checker/start/README.md`).

What is proved here, `start_ends`: IF `ArgsRead` holds, then from the kernel's entry state every run of the process
ends at `os_exit`, and with the exit status 0 only if con-leche's pure checker accepts the bytes of the file the
process has opened. The part after the command line is proved without that assumption
(`parsed_ends`, `Leap/Start/Run.lean`).

* `ArgsAt`: the command line in memory, as the kernel leaves it: the count at `rsp`, then the addresses of the
  arguments, each the address of its bytes and a zero byte.
* `StartState`: the kernel's entry state: the first directive of the start code, the direction flag clear, `rsp`
  16-byte aligned, 152 bytes of mapped stack below it (apart from the binary's own image and from the text's
  image), the text's image in memory, the command line at `rsp`.
-/

@[expose] public section

namespace ConLecheX86.Start

open Kraken (WellFormedLayout Labels)
open ConLecheX86.Text ConLecheX86.Check
open Std Std.ExtHashMap

/-- The bytes `s` and then a zero byte are at `p`; `s` holds no zero byte. -/
def CStr (m : DataMem) (p : BitVec 64) (s : List UInt8) : Prop :=
  HasAt m p (s ++ [0]) ∧ (0 : UInt8) ∉ s ∧ p.toNat + s.length < 2 ^ 64

/-- **The command line at the kernel's entry**: at `sp` the number of arguments, then the address of each
argument's bytes. -/
def ArgsAt (m : DataMem) (sp : BitVec 64) (args : List (List UInt8)) : Prop :=
  sp.toNat + 8 * (args.length + 2) ≤ 2 ^ 64 ∧
  HasAt m sp (Int.toBytes 8 args.length) ∧
  ∀ (i : Nat) (h : i < args.length), ∃ p : BitVec 64,
    HasAt m (sp + BitVec.ofNat 64 (8 + 8 * i)) (Int.toBytes 8 p.toInt) ∧ CStr m p args[i]

variable (rest : Program) [L : WellFormedLayout (Start.code ++ rest)] (image : Nat → Prop)

/-- **The kernel's entry state.** -/
structure StartState (himg : X86WP.Heap.Heap) (p : Proc) : Prop where
  pc : p.m.pc = (Start.code ++ rest).toExecutable.addrOf 0
  df : p.m.data.df = false
  aligned : p.m.data.regs.rsp.toBitVec.toNat % 16 = 0
  stack : ∀ x : BitVec 64, (x - (p.m.data.regs.rsp.toBitVec - 152#64)).toNat < 152 → x ∈ p.m.data.dmem
  stackApart : ∀ x : BitVec 64, (x - (p.m.data.regs.rsp.toBitVec - 152#64)).toNat < 152 → ¬ image x.toNat
  tablesIn : himg.KMatches p.m.data.dmem
  tablesOff : ∀ x : BitVec 64, (x - (p.m.data.regs.rsp.toBitVec - 152#64)).toNat < 152 → himg.phys x = none
  args : ∃ args : List (List UInt8), ArgsAt p.m.data.dmem p.m.data.regs.rsp.toBitVec args

/-- **NOT PROVED: the reading of the command line.** From the kernel's entry state every run of the process ends
(a failure line and the exit status 125) or reaches `_start__parsed` in the state `Parsed`. -/
def ArgsRead : Prop :=
  ∀ (himg : X86WP.Heap.Heap) (p : Proc), StartState rest image himg p →
    Eventually (@sysStep (host rest) image)
      (fun q => @Ended (host rest) q ∨
        (q.m.pc = (Start.code ++ rest).toExecutable.addrOf 85 ∧ Parsed image himg q.m.data)) p

/-- **From the kernel's entry state every run of the process ends at `os_exit`**, with one of the four answers or
125 in `rdi`, and with 0 only if con-leche's pure checker, with its own prelude and pin list and the `And` pin
test, accepts the bytes of the file the process has opened: IF the command line is read as `ArgsRead` says (not
proved), the checker's text meets its two statements (proved in the export of `VERIFY.md`), and the operating
system does what `Leap/Start/Os.lean` says. -/
theorem start_ends (E : @OsEntries (host rest)) {code ro : Program} {k0 k1 : Nat}
    (hcode : @Code (host rest) code k0) (hro : @Code (host rest) ro k1)
    (himage : ∀ x : Nat, @V2.CodeSet (host rest) code k0 x → image x)
    (hacc : Strong.AcceptStatementOf code ro) (htwo : Strong.TwoStepStatementOf code ro)
    (h64 : System.Platform.numBits = 64) (hargs : ArgsRead rest image)
    (himg : X86WP.Heap.Heap) (hI : (@textImage (host rest) code ro k0 k1).holds himg)
    (p : Proc) (hs : StartState rest image himg p) :
    Eventually (@sysStep (host rest) image) (@Ended (host rest)) p := by
  refine eventually_trans _ _ _ _ (hargs himg p hs) ?_
  rintro ⟨⟨d, pc⟩, file⟩ (h | ⟨hpc, hp⟩)
  · exact .done _ h
  · dsimp only at hpc hp
    subst hpc
    exact parsed_ends rest image E hcode hro himage hacc htwo h64 d file himg hI hp

end ConLecheX86.Start
