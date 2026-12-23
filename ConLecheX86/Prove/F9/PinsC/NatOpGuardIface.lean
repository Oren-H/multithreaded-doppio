import ConLecheX86.Prove.F9.PinsC.Iface
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86Text.F9PinsC1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F9.PinsC

/-! ## The table `nat_op_tbl` -/

/-- One 48-byte entry of `nat_op_tbl`: `+0` the BI slot offset (from `S`) of the op's name, `+4` the
flags (bit 0: the `Bool` constructor guard; bit 1: the `Bool` codomain; bits 8..15: the op's place in
`natDivModNames`), `+8` the BI slot offset of the pinned type, `+12` the BI slot offset of its data (equations or
certificate), `+16` the number of deps, `+20..` the deps' BI slot offsets (7 slots, the unused ones 0). -/
structure OpEntry where
  nm : Nat
  flags : Nat
  ty : Nat
  dat : Nat
  deps : List Nat
  deriving DecidableEq, Repr

def natOpTbl : List OpEntry :=
  [ ⟨8300, 0, 8488, 14336, [8300]⟩,
    ⟨8304, 0, 8552, 14400, [8304]⟩,
    ⟨8308, 0, 8552, 14464, [8300, 8308]⟩,
    ⟨8312, 0, 8552, 14528, [8304, 8312]⟩,
    ⟨8316, 0, 8552, 14592, [8304, 8312, 8316]⟩,
    ⟨8320, 3, 8556, 14656, [8320]⟩,
    ⟨8324, 3, 8556, 14720, [8324]⟩,
    ⟨8328, 1, 8552, 11392, [8300, 8308, 8324, 8328]⟩,
    ⟨8332, 257, 8552, 11456, [8300, 8308, 8324, 8332]⟩,
    ⟨8336, 513, 8552, 11520, [8324, 8332, 8336]⟩,
    ⟨8340, 769, 8552, 11584, [8304, 8312, 8324, 8328, 8332, 8340]⟩,
    ⟨8344, 1025, 8552, 11648, [8304, 8308, 8312, 8324, 8328, 8332, 8344]⟩,
    ⟨8348, 1281, 8552, 11712, [8304, 8312, 8324, 8328, 8332, 8348]⟩,
    ⟨8352, 1537, 8552, 11776, [8308, 8312, 8324, 8352]⟩,
    ⟨8356, 1793, 8552, 11840, [8308, 8324, 8328, 8356]⟩ ]

/-- The 12 u32 numbers of an entry (the deps padded with 0 to 7 slots). -/
def OpEntry.nums (e : OpEntry) : List Nat :=
  [e.nm, e.flags, e.ty, e.dat, e.deps.length] ++ e.deps ++ List.replicate (7 - e.deps.length) 0

/-- The table's 180 u32 words, in memory order. -/
def natOpWords : List (BitVec 32) := (natOpTbl.flatMap OpEntry.nums).map (BitVec.ofNat 32)

theorem rodata_eq : ConLecheX86.Text.F9PinsC1.rodata.take 181 =
    Kraken.Directive.label "nat_op_tbl" ::
      (natOpTbl.flatMap OpEntry.nums).map
        (fun n => Kraken.Directive.word 4 (ConstExpr.int64 (Int64.ofNat n))) := by
  decide +kernel

theorem natOpTbl_length : natOpTbl.length = 15 := rfl
theorem natOpWords_length : natOpWords.length = 180 := by decide +kernel

/-- The address of `nat_op_tbl` (a label of the text's `.rodata`), as `leaq nat_op_tbl(%rip)` computes it. -/
abbrev tblAddr [XHost] : BitVec 64 := (Kraken.Labels.label! "nat_op_tbl").toBitVec

/-- The table's cells: its 180 u32 words at `tblAddr`, read-only. -/
def NatOpTblCells [XHost] : SepProp := tblAddr ↦₃₂ᵣ* natOpWords

/-! ## The arguments and the signature -/

structure NOGArgs where
  S : BitVec 64
  d : DeclImg
  k : Nat
  cv : CValH
  v : Handle
  hh : ReducibilityHint

/-- The record of the ghost. -/
abbrev NOGArgs.r (a : NOGArgs) : DeclH := .defnDecl a.cv a.v a.hh

/-- The stack bytes below the entry `rsp` before any guard: the four pushes and the 8 bytes of alignment (40), a
callee's return cell (8), and `nat_shape`'s own `need` (32; `env_find` uses only its return cell). -/
def nogNeed : Nat := 40 + 8 + 32

def sigNOG [XHost] (T : Tables) : QSig T NOGArgs where
  regs x a t := a.S = x.S ∧ t.regs.rdi.toBitVec = BitVec.ofNat 64 a.k ∧ a.k < 2 ^ 32 ∧ a.k < a.d.n ∧
    ConLecheX86.Prove.F9.Decl.DeclShape a.d ∧ RecAt a.d.dw a.d.bw a.d.top a.k a.r ∧
    (∃ ent, x.st.nodes[a.cv.name]? = some ent) ∧ (∃ ent, x.st.nodes[a.cv.type]? = some ent) ∧
    a.d.top ≤ a.d.bw.length
  xcells a := DeclCells a.S a.d ∗ NatOpTblCells
  xacc a := DeclAcc a.S a.d ∧ RdOK tblAddr (4 * natOpWords.length)
  need := nogNeed

/-! ## The model -/

/-- The H slot at byte offset `off` from `S` (`movl off(%r14)` / `movl (%r14,%rax)`), as a number. -/
def hof (hs : List (BitVec 32)) (off : Nat) : Nat := hslot hs ((off - 8192) / 4)

/-- (0) The index of the first entry whose name slot holds `c` (the scan `nat_op_guard__find`). -/
def nogIdx (hs : List (BitVec 32)) (c : Nat) : Option Nat := natOpTbl.findIdx? (fun e => hof hs e.nm == c)

/-- (1) `natLitSupportedH` as the code asks it: `nat_shape(Nat, 4, Sort 1, 1)`, `nat_shape(Nat.zero, 5, const Nat [],
1)`, `nat_shape(Nat.succ, 5, Nat → Nat, 1)` (H slots 8204, 8208, 8212; 8484, 8468, 8488). -/
def nogLit {T : Tables} (x : QX T) : Bool :=
  natShapeM x (hof x.hs 8204) 4 (hof x.hs 8484) 1 && natShapeM x (hof x.hs 8208) 5 (hof x.hs 8468) 1 &&
    natShapeM x (hof x.hs 8212) 5 (hof x.hs 8488) 1

/-- (2) `allFoundH V2 (natOpDeps N)` as the code asks it: each dep's name is `c` (the overlay entry) or `env_find`
finds it at the view. -/
def nogDeps {T : Tables} (x : QX T) (c : Nat) (e : OpEntry) : Bool :=
  e.deps.all (fun o => hof x.hs o == c || (x.V.findV x.st (hof x.hs o)).isSome)

/-- (3) With flag bit 0: `nat_shape(Bool.true, 0, const Bool [], 1)` and `nat_shape(Bool.false, 0, const Bool [], 1)`
(H slots 8364, 8368; 8516). -/
def nogBool {T : Tables} (x : QX T) (e : OpEntry) : Bool :=
  e.flags % 2 == 0 ||
    (natShapeM x (hof x.hs 8364) 0 (hof x.hs 8516) 1 && natShapeM x (hof x.hs 8368) 0 (hof x.hs 8516) 1)

def nogStored {T : Tables} (x : QX T) (a : NOGArgs) (e : OpEntry) : Bool :=
  a.cv.lps.isEmpty && hof x.hs e.ty == a.cv.type &&
    (e.flags / 2 % 2 == 0 || natShapeM x (hof x.hs 8360) 0 (hof x.hs 8484) 1)

def natOpGuardM {T : Tables} (x : QX T) (a : NOGArgs) : Option Bool :=
  match nogIdx x.hs a.cv.name with
  | none => none
  | some j =>
    let e := natOpTbl.getD j ⟨0, 0, 0, 0, []⟩
    some (nogLit x && nogDeps x a.cv.name e && nogBool x e && nogStored x a e)

/-! ## The contract -/

variable [XHost]

/-- **`nat_op_guard`**: the check form `qC` with its model, and `rdx` = the address of the entry `j` holding `c`
(both answers; the caller reads the entry's data at `[rdx + 12]`, `[rdx + 16]`, ...). -/
def natOpGuardC (T : Tables) : Contract (QArgs T NOGArgs) :=
  { qC (sigNOG T) natOpGuardM with
    res := fun c t s => (qC (sigNOG T) natOpGuardM).res c t s ∧
      ∃ j, nogIdx c.x.hs c.a.cv.name = some j ∧ s.regs.rdx.toBitVec = tblAddr + BitVec.ofNat 64 (48 * j) }

end ConLecheX86.Prove.F9.PinsC
