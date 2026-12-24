import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Env.Halves
open ConLecheX86.Prove.Env.LitRes (litSlots hsl)
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.Store (pack)

namespace ConLecheX86.F2.Prove.Env.InstallCv

/-- The ghost values of a call. -/
structure Args where
  /-- the arena units (`r15`) -/
  us : List (BitVec 32)
  /-- the H slots (`S + 8192`) -/
  hs : List (BitVec 32)
  /-- the word at `S + 704` -/
  lr : BitVec 64
  /-- `S_ENV_BASE` -/
  eb : BitVec 64
  /-- `S_ENV_TOP = eb + 8 et` -/
  et : Nat
  /-- the ENV words from `S_ENV_TOP` to `S_ENV_LIMIT` (the free room) -/
  fr : List (BitVec 64)
  /-- the u32 cells at `rsi`: the count `p`, then the `p` handles (and anything after) -/
  ls : List (BitVec 32)
  /-- the name handle (`rdi`) -/
  n : Nat

/-- `S_ENV_TOP`. -/
def top (x : Args) : BitVec 64 := x.eb + BitVec.ofNat 64 (8 * x.et)

/-- `S_ENV_LIMIT`. -/
def lim (x : Args) : BitVec 64 := top x + BitVec.ofNat 64 (8 * x.fr.length)

/-- The count `p` of the lps list. -/
def cnt (x : Args) : Nat := (x.ls.getD 0 0#32).toNat

/-- The CREC's words: 6 header words and the list's words. -/
def size (x : Args) : Nat := 6 + (cnt x + 2) / 2

/-- The arena after the name word store: unit `n + 4` is `et`. -/
def nameSet (us : List (BitVec 32)) (n et : Nat) : List (BitVec 32) :=
  us.set (n + 4) (BitVec.ofNat 32 et)

/-- The u32 cells the copy writes: the count and the `p` handles, a zero pad when `p` is even. -/
def cells (x : Args) : List (BitVec 32) := x.ls.take (cnt x + 1) ++ (if cnt x % 2 = 0 then [0#32] else [])

/-- The six header words. -/
def hdr (t : MachineData) (x : Args) : List (BitVec 64) :=
  [pack (t.regs.rdx.toBitVec.toNat % 2 ^ 32) (size x), pack x.n (x.et + 6),
    pack (t.regs.rcx.toBitVec.toNat % 2 ^ 32) (t.regs.r8.toBitVec.toNat % 2 ^ 32), t.regs.r9.toBitVec, 0#64, 0#64]

/-- **The CREC's words** (`size` words). -/
def crec (t : MachineData) (x : Args) : List (BitVec 64) := hdr t x ++ join32 (cells x)

/-- The cells the function reads or writes: the arena units, state words of `S` and the two lists. -/
def cellsPre (x : Args) (t : MachineData) : SepProp :=
  X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ ((t.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗
    ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr) ∗ ((t.regs.r14.toBitVec + 1248#64) ↦₆₄ x.eb) ∗
    ((t.regs.r14.toBitVec + 1256#64) ↦₆₄ top x) ∗ ((t.regs.r14.toBitVec + 1264#64) ↦₆₄ lim x) ∗
    (top x ↦₆₄* x.fr) ∗ (t.regs.rsi.toBitVec ↦₃₂* x.ls)

/-- The cells after a successful install. -/
def cellsPost (x : Args) (t : MachineData) : SepProp :=
  X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (nameSet x.us x.n x.et) ∗
    ((t.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗
    ((t.regs.r14.toBitVec + 704#64) ↦₆₄
      ConLecheX86.F2.Prove.Env.LitRes.litWord x.lr (nameSet x.us x.n x.et) x.hs x.n) ∗
    ((t.regs.r14.toBitVec + 1248#64) ↦₆₄ x.eb) ∗
    ((t.regs.r14.toBitVec + 1256#64) ↦₆₄ (top x + BitVec.ofNat 64 (8 * size x))) ∗
    ((t.regs.r14.toBitVec + 1264#64) ↦₆₄ lim x) ∗
    (top x ↦₆₄* (crec t x ++ x.fr.drop (size x))) ∗ (t.regs.rsi.toBitVec ↦₃₂* x.ls)

variable [XHost]

def envCvC : Contract Args where
  pre x t := cellsPre x t
  args x t := t.regs.rdi.toBitVec.toNat = x.n ∧ x.n < 2 ^ 32 ∧ x.n + 5 ≤ x.us.length ∧ 101 ≤ x.hs.length ∧
    (∀ i ∈ litSlots, hsl x.hs i + 5 ≤ x.us.length) ∧ cnt x + 1 ≤ x.ls.length ∧
    8 * (x.et + x.fr.length) < 2 ^ 64 ∧ x.et + x.fr.length ≤ 2 ^ 32 ∧ 4 * x.ls.length < 2 ^ 64
  post x t _ := cellsPost x t
  res x t s := s.regs.rax.toBitVec = top x ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧
    s.regs.r9 = t.regs.r9 ∧ size x ≤ x.fr.length
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.us.length) ∧ RdOK (t.regs.r14.toBitVec + 8192#64) (4 * x.hs.length) ∧
    WrOK (t.regs.r14.toBitVec + 704#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 1248#64) 8 ∧
    WrOK (t.regs.r14.toBitVec + 1256#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 1264#64) 8 ∧
    WrOK (top x) (8 * x.fr.length) ∧ RdOK t.regs.rsi.toBitVec (4 * x.ls.length) ∧
    WrOK (t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.n + 16)) 4

theorem envCvC_pre (x : Args) (u : MachineData) : envCvC.pre x u = cellsPre x u := rfl

end ConLecheX86.F2.Prove.Env.InstallCv
