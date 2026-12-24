import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinListPass2Spec

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.F2.Prove.F9.PinList
open_if_ns ConLecheX86.Prove.F9.PinList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinList

variable [XHost]

/-! ## The values PASS 2 reads from the frame -/

/-- The block's header word (its three counts). -/
def hw (x : LArgs) : Nat := hdrW x.d.bw x.o

/-- The header's TYPE count. -/
def nTv (x : LArgs) : Nat := cntT (hw x)

/-- The header's TYPE and CTOR counts together. -/
def ntcv (x : LArgs) : Nat := cntT (hw x) + cntC (hw x)

/-- The word index of member `i` of the block. -/
def memb (x : LArgs) (i : Nat) : Nat := memW x.d.bw x.o (ntcv x) i

/-- The word index of member `i`'s level-parameter list (the high half of its word 1). -/
def Lv (x : LArgs) (i : Nat) : Nat := hi32 x.d.bw (memb x i + 1)

def nRv (x : LArgs) (i : Nat) : Nat := sl x.hs (recBase (x.r0 + i) + 9)

/-- The address of pin record `r0` (`rsi` at the call, `[rsp+32]`). -/
def Pb (x : LArgs) : BitVec 64 := x.S + BitVec.ofNat 64 (8192 + 4 * recBase x.r0)

/-- The address of the block's header word (`rdi` at the call, `[rsp+24]`). -/
def Hb (x : LArgs) : BitVec 64 := x.d.bb + BitVec.ofNat 64 (8 * x.o)

/-! ## The frame -/

/-- **The frame of `pin_list_ok` at `rsp`**: PASS 1's map (bytes 0..23, untouched by PASS 2), the five values
PASS 2 reads, the three scratch words (`j` the rule counter, `lp0` member 0's list address, `tt` the found
constructor index) and the four pushed callee-saved registers, as the epilogue pops them. -/
def Frame (x : LArgs) (rsp : BitVec 64) (t : MachineData) (j lp0 tt : BitVec 64) : SepProp :=
  memRegion rsp 24 ∗ ((rsp + 24#64) ↦₆₄ Hb x) ∗ ((rsp + 32#64) ↦₆₄ Pb x) ∗
    ((rsp + 40#64) ↦₆₄ BitVec.ofNat 64 x.n) ∗ ((rsp + 48#64) ↦₆₄ BitVec.ofNat 64 (nTv x)) ∗
    ((rsp + 56#64) ↦₆₄ BitVec.ofNat 64 (ntcv x)) ∗ ((rsp + 64#64) ↦₆₄ j) ∗ ((rsp + 72#64) ↦₆₄ lp0) ∗
    ((rsp + 80#64) ↦₆₄ tt) ∗ ((rsp + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((rsp + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((rsp + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((rsp + 112#64) ↦₆₄ t.regs.rbx.toBitVec)

/-- The memory at a cut of PASS 2: the caller's return cell, the frame, the contract's cells at the CURRENT
`rsp` (the stack area `[lo, rsp)` is what the callees' return cells come from), and the caller's rest `R`. -/
def M2 (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (rsp : BitVec 64) (j lp0 tt : BitVec 64) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Frame x rsp t j lp0 tt ∗ (LCells x rsp ∗ R)

/-! ## The frame is given back to the stack area -/

/-- **The frame's cells are 120 bytes of stack.** -/
theorem frame_region {x : LArgs} {t : MachineData} (rsp : BitVec 64) (j lp0 tt : BitVec 64) :
    Frame x rsp t j lp0 tt ⊢ memRegion rsp 120 := by
  rw [ConLecheX86.Prove.F9.PinList.region120, Frame]
  refine sepConj_mono (entails_refl _) ?_
  iterate 11 refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  exact pointsTo64_memRegion _ _

/-- **The frame is given back**: at the return, the 120 bytes and the stack area below them are the stack area
`[lo, rsp₀)` of the contract's `post`. -/
theorem frame_close {x : LArgs} {t : MachineData} (r : BitVec 64) (h : x.lo.toNat + 120 ≤ r.toNat)
    (j lp0 tt : BitVec 64) :
    Frame x (r - 120#64) t j lp0 tt ∗ memRegion x.lo ((r - BitVec.ofNat 64 120).toNat - x.lo.toNat) ⊢
      memRegion x.lo (r.toNat - x.lo.toNat) := by
  rw [stack_split x.lo r 120 h]
  refine entails_trans (sepConj_mono_left (frame_region (x := x) (t := t) _ j lp0 tt)) ?_
  rw [show r - BitVec.ofNat 64 120 = r - 120#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xent

/-! ## The facts that hold through PASS 2 -/

/-- What the cut predicates of PASS 2 all carry: the frame's `rsp`, the caller's registers and flags, the
contract's arguments as PASS 1 left them, the access facts, and `pass1M` (PASS 2 runs only when PASS 1 held). -/
structure Facts2 (x : LArgs) (t : MachineData) (s : MachineData) : Prop where
  /-- The frame: `rsp₀ - 120`. -/
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120#64
  /-- The state block and the arena base are the caller's (`r14`, `r15` are callee-saved). -/
  r14 : s.regs.r14.toBitVec = x.S
  r15 : s.regs.r15.toBitVec = x.B
  /-- The direction flag is clear (the System V entry condition, kept). -/
  df : s.df = false
  /-- The caller's callee-saved registers are in the frame or unchanged (`Kept`). -/
  kept : Kept t s
  /-- The header's counts and `n` agree (PASS 1 checked it). -/
  cnt : ntcv x + cntR (hw x) = x.n
  /-- PASS 1 held. -/
  pass1 : pass1M x.st x.d.bw x.o x.hs x.r0 x.n = true
  blockAt : BlockAt x.d.bw x.d.top x.o x.block
  /-- Its members decode. -/
  dec : x.block.mapM x.st.decCI = some x.blk
  /-- The pinned records. -/
  recs : recsG gH x.r0 x.n = some x.pins
  /-- The store is well formed and the pin view holds. -/
  wf : x.st.WF
  /-- The H area's meaning. -/
  pins : PinsOK x.st x.hs
  /-- BLOCK's words below `top` are in the list, and the list is short enough for the address arithmetic. -/
  tle : x.d.top ≤ x.d.bw.length
  blen : x.d.bw.length < 2 ^ 58
  /-- The record count fits in the 16-bit compare. -/
  n16 : x.n < 2 ^ 16
  stk : x.lo.toNat + 128 ≤ t.regs.rsp.toBitVec.toNat
  slack : x.lo.toNat + 48 ≤ x.lim.toNat
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : Kraken.X64.Stack.EntryAligned t
  t14 : t.regs.r14.toBitVec = x.S
  t15 : t.regs.r15.toBitVec = x.B
  /-- The access facts of the contract (what may be read). -/
  accB : X86WP.RdOK x.B (4 * x.img.us.length)
  accBB : X86WP.RdOK (x.S + 1112#64) 8
  accBlk : X86WP.RdOK x.d.bb (8 * x.d.bw.length)
  accH : X86WP.RdOK (x.S + 8192#64) (4 * x.hs.length)
  accLim : X86WP.RdOK (x.S + 56#64) 8

def ruleLinkM (x : LArgs) (j i : Nat) : Bool :=
  match findT x.hs x.r0 x.n (sl x.hs (recBase (x.r0 + i) + 10 + 8 * j)) with
  | none => false
  | some c => pinLinkM x.st (lpsL x.d.bw (Lv x i)) (pinLps x.hs (recBase (x.r0 + i)))
      (lpsL x.d.bw (Lv x c)) (pinLps x.hs (recBase (x.r0 + c)))

/-- `linkOkM` of a REC member is the conjunction of its rules' checks. -/
theorem linkOkM_rec {x : LArgs} {i : Nat} (hi : ntcv x ≤ i) :
    linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x) i =
      (List.range (nRv x i)).all (fun j => ruleLinkM x j i) := by
  have h1 : ¬ i < nTv x := by
    have : nTv x ≤ ntcv x := by simp only [nTv, ntcv]; lia
    lia
  have h2 : ¬ i < ntcv x := by lia
  simp only [linkOkM, h1, h2, ↓reduceIte, nRv, ruleLinkM, memb, Lv]
  rfl

/-- `linkOkM` of a TYPE member is trivially true. -/
theorem linkOkM_type {x : LArgs} {i : Nat} (hi : i < nTv x) :
    linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x) i = true := by
  simp only [linkOkM, hi, ↓reduceIte]

/-- `linkOkM` of a CTOR member is the comparison of its level-parameter list with member 0's. -/
theorem linkOkM_ctor {x : LArgs} {i : Nat} (h1 : ¬ i < nTv x) (h2 : i < ntcv x) :
    linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x) i =
      (lpsL x.d.bw (Lv x i) == lpsL x.d.bw (Lv x 0)) := by
  simp only [linkOkM, h1, h2, ↓reduceIte, Lv, memb]

/-! ## The cut table -/

/-- The common part of a loop cut: the facts, the member counter `rbp`, the member cursor `rbx`, the pin cursor
`r12` and member 0's list address in the frame. -/
def LoopRegs2 (x : LArgs) (t : MachineData) (s : MachineData) (lp0 : BitVec 64) : Prop :=
  Facts2 x t s ∧ lp0 = x.d.bb + BitVec.ofNat 64 (8 * Lv x 0) ∧
    s.regs.rbx.toBitVec = x.d.bb + BitVec.ofNat 64 (8 * memb x s.regs.rbp.toBitVec.toNat) ∧
    s.regs.r12.toBitVec = Pb x + BitVec.ofNat 64 (128 * s.regs.rbp.toBitVec.toNat) ∧
    s.regs.rbp.toBitVec.toNat ≤ x.n ∧
    ∀ i, i < s.regs.rbp.toBitVec.toNat → linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x) i = true

/-- The measure: members left, then rules left, then records left. `n < 2 ^ 16` and a rule count below `2 ^ 32`
make the weights 2 ^ 70 and 2 ^ 35 safe; the entry's `2 ^ 90` is above `n · 2 ^ 70`. -/
def meas2 (x : LArgs) : ConLecheX86.Prove.F9.PinList.Cut2 → MachineData → Nat
  | .links, _ => 2 ^ 90
  | .l, s => (x.n - s.regs.rbp.toBitVec.toNat) * 2 ^ 70
  | .lr j, s => (x.n - s.regs.rbp.toBitVec.toNat - 1) * 2 ^ 70 +
      (nRv x s.regs.rbp.toBitVec.toNat - j) * 2 ^ 35 + 2 ^ 35
  | .lt j, s => (x.n - s.regs.rbp.toBitVec.toNat - 1) * 2 ^ 70 +
      (nRv x s.regs.rbp.toBitVec.toNat - j) * 2 ^ 35 + (x.n - s.regs.rcx.toBitVec.toNat)

/-- **The cut table of PASS 2.** -/
def cuts2 (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.F9.PinList.Cut2 where
  lab
    | .links => "pin_list_ok__links"
    | .l => "pin_list_ok__l"
    | .lr _ => "pin_list_ok__lr"
    | .lt _ => "pin_list_ok__lt"
  pre
    | .links => fun s => Facts2 x t s
    | .l => fun s => ∃ lp0, LoopRegs2 x t s lp0
    | .lr j => fun s => ∃ lp0, LoopRegs2 x t s lp0 ∧ s.regs.rbp.toBitVec.toNat < x.n ∧
        ntcv x ≤ s.regs.rbp.toBitVec.toNat ∧ j ≤ nRv x s.regs.rbp.toBitVec.toNat ∧
        ∀ q, q < j → ruleLinkM x q s.regs.rbp.toBitVec.toNat = true
    | .lt j => fun s => ∃ lp0, LoopRegs2 x t s lp0 ∧ s.regs.rbp.toBitVec.toNat < x.n ∧
        ntcv x ≤ s.regs.rbp.toBitVec.toNat ∧ j < nRv x s.regs.rbp.toBitVec.toNat ∧
        (∀ q, q < j → ruleLinkM x q s.regs.rbp.toBitVec.toNat = true) ∧
        s.regs.rdi.toBitVec = BitVec.ofNat 64 (sl x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j)) ∧
        s.regs.rsi.toBitVec = Pb x ∧ s.regs.rcx.toBitVec.toNat ≤ x.n ∧
        ∀ q, q < s.regs.rcx.toBitVec.toNat →
          (sl x.hs (recBase (x.r0 + q) + 1) ==
            sl x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j)) = false
  mem
    | .links => fun s => SepProp.Satisfies (∃∗ j : BitVec 64, ∃∗ lp0 : BitVec 64, ∃∗ tt : BitVec 64,
        M2 x R ra t s.regs.rsp.toBitVec j lp0 tt)
    | .l => fun s => SepProp.Satisfies (∃∗ j : BitVec 64, ∃∗ tt : BitVec 64,
        M2 x R ra t s.regs.rsp.toBitVec j (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)
    | .lr j => fun s => SepProp.Satisfies (∃∗ tt : BitVec 64,
        M2 x R ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 j) (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)
    | .lt j => fun s => SepProp.Satisfies (∃∗ tt : BitVec 64,
        M2 x R ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 j) (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)
  meas := meas2 x

/-! ## The interface with PASS 1 -/

/-- **The registers at `pin_list_ok__links`**: what PASS 1 must establish (the cut's `pre`). -/
def Pre2 (x : LArgs) (t : MachineData) (s : MachineData) : Prop := Facts2 x t s

/-- **The memory at `pin_list_ok__links`**: what PASS 1 must establish (the cut's `mem`). -/
def Mem2 (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (s : MachineData) (m : DataMem) : Prop :=
  SepProp.Satisfies (∃∗ j : BitVec 64, ∃∗ lp0 : BitVec 64, ∃∗ tt : BitVec 64,
    M2 x R ra t s.regs.rsp.toBitVec j lp0 tt) m

/-- **The frame is 16-aligned**, which is what `wpS_call`, `wpS_callH` and `wpS_callHe` ask for at a call inside
PASS 2: from the entry alignment of the call and `rsp = rsp₀ - 120`. -/
theorem facts2_align {x : LArgs} {t s : MachineData} (h : Facts2 x t s) :
    s.regs.rsp.toBitVec.toNat % 16 = 0 := by
  have h1 : t.regs.rsp.toBitVec.toNat % 16 = 8 := h.al
  have h2 : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120#64 := h.rsp
  rw [h2]
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

abbrev pinListX : Contract LArgs := Exh.exh pinListC

def Pass2Runs (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ∀ s : MachineData, Pre2 x t s → Mem2 x R ra t s s.dmem →
    Runs (Kraken.Labels.label! "pin_list_ok__links") s (pinListX.Outcome 0 x R ra t)

end ConLecheX86.F2.Prove.F9.PinList
