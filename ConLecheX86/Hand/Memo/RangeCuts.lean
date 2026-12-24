import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.Hand.Memo.RangeTab
import ConLecheX86.Hand.Memo.RangeNum
import ConLecheX86.Hand.Kept.ImView
import ConLecheX86.Hand.Memo.RangeCode
import ConLecheX86.Hand.Memo.LowCode
import ConLecheX86.F2.Prove.Walk.WnOld
import ConLecheX86.F2.Prove.Walk.GoPBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells goDC clearC rangeWC)

theorem imT0_cells [XHost] (V : Tables2) (g : TblImg) (en : BitVec 32) (S : BitVec 64) (x : V.Img × TblImg) :
    (imT0E V g en).cells S x = (V.cells S x.1 ∗ tblCellsE S x.2 en) := rfl

/-! ## The keys -/

/-- The call's entries as numbers. -/
def vsN {V : Tables2} (x : Args V) : List Nat := x.vs.map BitVec.toNat

/-- **The first table's key**: the three words `k0`, `k1`, `k2` are `imKeyN` of the call's term, cursor and
entries. -/
def KeyOK {V : Tables2} (x : Args V) (t : MachineData) (k0 k1 k2 : BitVec 64) : Prop :=
  imKeyN t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat (vsN x) = some (k0.toNat, k1.toNat, k2.toNat)

/-- **The second table's key** of the call: seven words (`imKey2`). -/
def kw2 {V : Tables2} (x : Args V) (t : MachineData) : List Nat :=
  imKey2 t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat (vsN x)

/-- The key word `i` as a 64-bit word. -/
def kv (K : List Nat) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (K.getD i 0)

/-- The call is the second table's: five to twelve entries. -/
def TwoK {V : Tables2} (x : Args V) : Prop := 5 ≤ x.vs.length ∧ x.vs.length ≤ 12

/-! ## Slots -/

/-- A slot of the first table at the byte offset `Y`: 32-byte aligned, inside the table. -/
def SlotIn1 (m : TblImg) (Y : BitVec 64) : Prop := Y.toNat % 32 = 0 ∧ Y.toNat + 32 ≤ 8 * m.ws.length

/-- A slot of the second table at the byte offset `Y`: 64-byte aligned, inside the table. -/
def SlotIn2 (m : TblImg) (Y : BitVec 64) : Prop := Y.toNat % 64 = 0 ∧ Y.toNat + 64 ≤ 8 * m.ws2.length

/-- **The second table's slot on the hit side**: the slot's words at the key positions before `p` (`p = 4`: words
0-3; `p = 5`: and word 5; `p = 6`: and word 6) are the key's words. -/
def Hit2 (m : TblImg) (Y : BitVec 64) (K : List Nat) (p : Nat) : Prop :=
  m.ws2.getD (Y.toNat / 8) 0 = kv K 0 ∧ m.ws2.getD (Y.toNat / 8 + 1) 0 = kv K 1 ∧
    m.ws2.getD (Y.toNat / 8 + 2) 0 = kv K 2 ∧ m.ws2.getD (Y.toNat / 8 + 3) 0 = kv K 3 ∧
    (5 ≤ p → m.ws2.getD (Y.toNat / 8 + 5) 0 = kv K 4) ∧ (6 ≤ p → m.ws2.getD (Y.toNat / 8 + 6) 0 = kv K 5)

/-- **The second table's words on the miss side**: `ws` has the table's length, is the table's words outside the
slot at `Y`, and holds the key's words at the key positions before `p` (`p = 4`: words 0-3; `5`: and word 5; `6`:
and word 6; `7`: and word 7). -/
def Miss2 (m : TblImg) (Y : BitVec 64) (K : List Nat) (p : Nat) (ws : List (BitVec 64)) : Prop :=
  ws.length = m.ws2.length ∧
    (∀ n, (n < Y.toNat / 8 ∨ Y.toNat / 8 + 8 ≤ n) → ws.getD n 0 = m.ws2.getD n 0) ∧
    (4 ≤ p → ws.getD (Y.toNat / 8) 0 = kv K 0 ∧ ws.getD (Y.toNat / 8 + 1) 0 = kv K 1 ∧
      ws.getD (Y.toNat / 8 + 2) 0 = kv K 2 ∧ ws.getD (Y.toNat / 8 + 3) 0 = kv K 3) ∧
    (5 ≤ p → ws.getD (Y.toNat / 8 + 5) 0 = kv K 4) ∧ (6 ≤ p → ws.getD (Y.toNat / 8 + 6) 0 = kv K 5) ∧
    (7 ≤ p → ws.getD (Y.toNat / 8 + 7) 0 = kv K 6)

/-- **The first table's words on the miss side**: `ws` has the table's length, is the table's words outside the
slot at `Y`, and holds the call's key in the slot's first three words. -/
def Miss1 {V : Tables2} (x : Args V) (t : MachineData) (m : TblImg) (Y : BitVec 64) (ws : List (BitVec 64)) :
    Prop :=
  ws.length = m.ws.length ∧
    (∀ n, (n < Y.toNat / 8 ∨ Y.toNat / 8 + 4 ≤ n) → ws.getD n 0 = m.ws.getD n 0) ∧
    KeyOK x t (ws.getD (Y.toNat / 8) 0) (ws.getD (Y.toNat / 8 + 1) 0) (ws.getD (Y.toNat / 8 + 2) 0)

/-! ## The third table (13 to 32 entries at the depth 0) -/

/-- The call is the third table's. -/
def ThreeK {V : Tables2} (x : Args V) (t : MachineData) : Prop :=
  13 ≤ x.vs.length ∧ x.vs.length ≤ 32 ∧ t.regs.rcx.toBitVec.toNat = 0

/-- A slot of the third table at the byte offset `Y`: 144-byte aligned, inside the table. -/
def SlotIn3 (Y : BitVec 64) : Prop := Y.toNat % 144 = 0 ∧ Y.toNat + 144 ≤ 147456

/-- Word 0 of the third table's key: the term and the count. -/
def key30 {V : Tables2} (x : Args V) (t : MachineData) : BitVec 64 :=
  BitVec.ofNat 64 (x.vs.length * 2 ^ 32 + t.regs.rdi.toBitVec.toNat)

/-- The index `- i` of a loop that counts up to 0. It is not unfolded by itself. -/
@[irreducible] def negN (i : Nat) : BitVec 64 := 0#64 - BitVec.ofNat 64 i

theorem negN_eq (i : Nat) : negN i = 0#64 - BitVec.ofNat 64 i := by unfold negN; rfl

/-- **The third table's key in the slot at the word `o`** of the words `ws`, but for the pairs `1 .. i`: word 0 the term and the
count, word 2 the two oldest entries, word `18 - j` the entries `k - 2 j`, `k + 1 - 2 j` for `i < j`. -/
def Key3 {V : Tables2} (x : Args V) (t : MachineData) (ws : List (BitVec 64)) (o i : Nat) : Prop :=
  ws.getD o 0 = key30 x t ∧ ws.getD (o + 2) 0 = u64At x.vs 0 ∧
    ∀ j, i < j → j ≤ longN x.vs.length → ws.getD (o + 18 - j) 0 = u64At x.vs (x.vs.length - 2 * j)

/-- **The third table's words on the miss side**: the table's words outside the slot at `Y`, the call's key in it but for the
pairs `1 .. i`. -/
def Miss3 {V : Tables2} (x : Args V) (t : MachineData) (m : TblImg) (Y : BitVec 64) (i : Nat) (ws : List (BitVec 64)) :
    Prop :=
  ws.length = m.ws3.length ∧
    (∀ n, (n < Y.toNat / 8 ∨ Y.toNat / 8 + 18 ≤ n) → ws.getD n 0 = m.ws3.getD n 0) ∧ Key3 x t ws (Y.toNat / 8) i

/-! ## The shared miss continuation -/

inductive Pend
  | t1 (Y : BitVec 64) (ws : List (BitVec 64))
  | t2 (Y : BitVec 64) (ws : List (BitVec 64))
  /-- the third table, its base `B` -/
  | t3 (B Y : BitVec 64) (ws : List (BitVec 64))

def Pend.img (m : TblImg) : Pend → TblImg
  | .t1 _ ws => { m with ws := ws }
  | .t2 _ ws => { m with ws2 := ws }
  | .t3 _ _ ws => { m with ws3 := ws }

def Pend.P (m : TblImg) : Pend → BitVec 64
  | .t1 Y _ => m.base + Y
  | .t2 Y _ => m.base2 + Y + 8#64
  | .t3 B Y _ => B + Y - 16#64

/-- The tables' image at the walk's call: the slot word holds `P`. -/
def Pend.run (m : TblImg) (τ : Pend) : TblImg := { τ.img m with slot := τ.P m }

/-- The tables' image after the answer `w` is written (table 1: word 3 of the slot; table 2: word 4; table 3: word 1). -/
def Pend.fin (m : TblImg) (w : BitVec 64) : Pend → TblImg
  | .t1 Y ws => { m with slot := m.base + Y, ws := ws.set (Y.toNat / 8 + 3) w }
  | .t2 Y ws => { m with slot := m.base2 + Y + 8#64, ws2 := ws.set (Y.toNat / 8 + 4) w }
  | .t3 B Y ws => { m with slot := B + Y - 16#64, ws3 := ws.set (Y.toNat / 8 + 1) w }

def PendOK {V : Tables2} (x : Args V) (t : MachineData) (m : TblImg) : Pend → Prop
  | .t1 Y ws => SlotIn1 m Y ∧ Miss1 x t m Y ws
  | .t2 Y ws => SlotIn2 m Y ∧ Miss2 m Y (kw2 x t) 7 ws ∧ TwoK x
  | .t3 B Y ws => B = t.regs.r14.toBitVec + 2490368#64 ∧ SlotIn3 Y ∧ Miss3 x t m Y 0 ws ∧ ThreeK x t

/-- **The root names values of the call only**: its stored range is a number (below the saturation), at most the depth and the count. -/
def RootIn {V : Tables2} (x : Args V) (t : MachineData) : Prop :=
  x.st.lbr t.regs.rdi.toBitVec.toNat < satLbr ∧ x.st.lbr t.regs.rdi.toBitVec.toNat - t.regs.rcx.toBitVec.toNat ≤ x.vs.length

variable [XHost]

/-! ## The memory at the cuts -/

/-- The registers and facts at a cut before the frame grows: the argument registers and the callee-saved registers
as at the entry, the entry's facts, past the entry's returns, the cursor below the saturation. -/
abbrev Flat {V : Tables2} {G : TblImg} {en : BitVec 32} (dm dd : Nat) (lows : Gh) (x : Args (imT0E V G en)) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
    s.regs.rcx = t.regs.rcx ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    FactsN (imT0E V G en) dm dd lows x t ∧ Live x t ∧ t.regs.rcx.toBitVec.toNat < satLbr

abbrev FlatW {V : Tables2} {G : TblImg} {en : BitVec 32} (dm dd : Nat) (lows : Gh) (x : Args (imT0E V G en)) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
    s.regs.rcx = t.regs.rcx ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    FactsN (imT0E V G en) dm dd lows x t ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat = false ∧
    t.regs.rcx.toBitVec.toNat < satLbr

omit [XHost] in
/-- The test `k - 1 > c` (unsigned; `leaq -1(%rdx), %r8; cmpq $c, %r8; ja`) taken: `k = 0` or `k > c + 1`. -/
theorem km1_gt {d : BitVec 64} {c : Nat} (hc : c < 4294967296)
    (h : (BitVec.ofNat 64 c).ult (d - 1#64) = true) : d.toNat = 0 ∨ c + 1 < d.toNat := by
  have h1 := ult_eq h
  simp only [decide_eq_true_eq] at h1
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The test `k - 1 > c` not taken: `1 ≤ k ≤ c + 1`. -/
theorem km1_le {d : BitVec 64} {c : Nat} (hc : c < 4294967296)
    (h : (BitVec.ofNat 64 c).ult (d - 1#64) = false) : d.toNat ≠ 0 ∧ d.toNat ≤ c + 1 := by
  have h1 := ult_eq h
  simp only [decide_eq_false_iff_not, Nat.not_lt] at h1
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The memory before the frame grows (`s.rsp = t.rsp`): the return cell, the grant, the store's cells, `V`'s
cells, the tables' cells at the image `m`, the call's cells as on entry, the frame. -/
def MemF {V : Tables2} {G : TblImg} {en : BitVec 32} (dd : Nat) (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t s : MachineData)
    (m : TblImg) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
    ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
      (V.cells s.regs.r14.toBitVec x.vi.1 ∗ tblCellsE s.regs.r14.toBitVec m en) ∗
      Cells s.regs.r14.toBitVec t.regs.rsi.toBitVec x x.top0 x.k0 x.gen x.ws x.c0) ∗ R)

def AtCallP (t s : MachineData) : Prop :=
  AtCall t s ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx

def CallMemE {V : Tables2} {G : TblImg} {en : BitVec 32} (dd : Nat) (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64)
    (t s : MachineData) (gen : BitVec 32) (ws : List (BitVec 64)) (c : BitVec 64) (m : TblImg) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbp.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16) ∗
    ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
      (V.cells s.regs.r14.toBitVec x.vi.1 ∗ tblCellsE s.regs.r14.toBitVec m en) ∗
      Cells s.regs.r14.toBitVec t.regs.rsi.toBitVec x x.top0 x.k0 gen ws c) ∗
      R)

/-- The registers at a call of `inst_rev_go_n` (`run`, `mmrun`): `rsp` 24 below the entry's (the words of the
pushed `rbp` and `r13`, the pad word), the depth `d` in `rbp`, the other callee-saved registers the entry's. -/
def AtCallR (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rcx ∧
    s.regs.rbx = t.regs.rbx ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The memory at a call of `inst_rev_go_n` (`s.rsp = t.rsp - 24`): the return cell, the words of the pushed `rbp`
and `r13`, the pad word, the callee's return slot and grant `dd - 32`, the store's cells, `V`'s cells, the tables'
cells at the image `m`, the call's cells (`S_IR_TOP = top`, `S_IR_K = k`, the cell 3840 = `c`), the frame. -/
def CallMemR {V : Tables2} {G : TblImg} {en : BitVec 32} (dd : Nat) (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64)
    (t s : MachineData) (gen : BitVec 32) (ws : List (BitVec 64)) (c : BitVec 64) (m : TblImg) : SepProp :=
  ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
    memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗
    ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
      (V.cells s.regs.r14.toBitVec x.vi.1 ∗ tblCellsE s.regs.r14.toBitVec m en) ∗
      Cells s.regs.r14.toBitVec t.regs.rsi.toBitVec x t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length) gen ws c) ∗
      R)

/-! ## The cut table -/

inductive CutF
  | entry | go | low | kept | ima
  | miss1 (Y : BitVec 64)
  | imrun (τ : Pend)
  | mmrun (τ : Pend) (c : NumSt)
  | mmplain (τ : Pend)
  | kb | kba
  | kz5 (Y : BitVec 64) | kz6 (Y : BitVec 64)
  | kc (Y : BitVec 64) | kc4 (Y : BitVec 64) | kc5 (Y : BitVec 64) | kc6 (Y : BitVec 64)
  | kbobs (Y : BitVec 64)
  | kzm4 (Y : BitVec 64) (ws : List (BitVec 64)) | kzm5 (Y : BitVec 64) (ws : List (BitVec 64))
  | kzm6 (Y : BitVec 64) (ws : List (BitVec 64))
  | kcobs (Y : BitVec 64) (ws : List (BitVec 64))
  | kcm4 (Y : BitVec 64) (ws : List (BitVec 64)) | kcm5 (Y : BitVec 64) (ws : List (BitVec 64))
  | kcm6 (Y : BitVec 64) (ws : List (BitVec 64))
  | kl
  | klcmp (Y : BitVec 64) (i : Nat)
  | klobs (Y : BitVec 64)
  | klput (Y : BitVec 64) (i : Nat) (ws : List (BitVec 64))
  | base
  | run (c : NumSt)
  | plain
  /-- the root may name more than the call's values, or its range is not known: the older walk -/
  | gen
  | genm (τ : Pend)

def cutsF (V : Tables2) (G : TblImg) {en : BitVec 32} (dm dd : Nat) (lows : Gh) (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts CutF where
  lab
    | .entry => "inst_rev_range_c"
    | .go => "inst_rev_range_c__go"
    | .low => "inst_low"
    | .kept => "inst_rev_range_c__kept"
    | .ima => "inst_rev_range_c__ima"
    | .miss1 _ => "inst_rev_range_c__imobs"
    | .imrun _ => "inst_rev_range_c__imrun"
    | .mmrun _ _ => "inst_rev_range_c__mmrun"
    | .mmplain _ => "inst_rev_range_c__mmplain"
    | .kb => "inst_rev_range_c__kb"
    | .kba => "inst_rev_range_c__kba"
    | .kz5 _ => "inst_rev_range_c__kz5"
    | .kz6 _ => "inst_rev_range_c__kz6"
    | .kc _ => "inst_rev_range_c__kc"
    | .kc4 _ => "inst_rev_range_c__kc4"
    | .kc5 _ => "inst_rev_range_c__kc5"
    | .kc6 _ => "inst_rev_range_c__kc6"
    | .kbobs _ => "inst_rev_range_c__kbobs"
    | .kzm4 _ _ => "inst_rev_range_c__kzm4"
    | .kzm5 _ _ => "inst_rev_range_c__kzm5"
    | .kzm6 _ _ => "inst_rev_range_c__kzm6"
    | .kcobs _ _ => "inst_rev_range_c__kcobs"
    | .kcm4 _ _ => "inst_rev_range_c__kcm4"
    | .kcm5 _ _ => "inst_rev_range_c__kcm5"
    | .kcm6 _ _ => "inst_rev_range_c__kcm6"
    | .kl => "inst_rev_range_c__kl"
    | .klcmp _ _ => "inst_rev_range_c__klcmp"
    | .klobs _ => "inst_rev_range_c__klobs"
    | .klput _ _ _ => "inst_rev_range_c__klput"
    | .base => "inst_rev_range_c__base"
    | .run _ => "inst_rev_range_c__run"
    | .plain => "inst_rev_range_c__plain"
    | .gen => "inst_rev_range_c__gen"
    | .genm _ => "inst_rev_range_c__genm"
  pre
    | .entry => fun s => s = t ∧ FactsN (imT0E V G en) dm dd lows x t
    | .go | .kept => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ FactsN (imT0E V G en) dm dd lows x t ∧
        lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat = false ∧ t.regs.rcx.toBitVec.toNat < satLbr
    | .low => fun s => FlatW dm dd lows x t s ∧ (markOf x.img.us t.regs.rdi.toBitVec.toNat).toNat < 240
    | .ima => fun s => Flat dm dd lows x t s ∧ x.vs.length ≤ 4 ∧
        KeyOK x t s.regs.r10.toBitVec s.regs.r11.toBitVec s.regs.rax.toBitVec
    | .miss1 Y => fun s => Flat dm dd lows x t s ∧ x.vs.length ≤ 4 ∧
        KeyOK x t s.regs.r10.toBitVec s.regs.r11.toBitVec s.regs.rax.toBitVec ∧ SlotIn1 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base + Y
    | .imrun τ => fun s => Flat dm dd lows x t s ∧ x.vs.length ≤ 32 ∧ s.regs.r9.toBitVec = τ.P x.vi.2 ∧
        PendOK x t x.vi.2 τ
    | .mmrun _ _ => fun _ => False
    | .mmplain τ => fun s => AtCallP t s ∧ FactsN (imT0E V G en) dm dd lows x t ∧ (Live x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 4096) ∧
        t.regs.rcx.toBitVec.toNat < satLbr ∧ x.vs.length ≤ 32 ∧ (markOf x.img.us t.regs.rdi.toBitVec.toNat).toNat < 240 ∧ PendOK x t x.vi.2 τ ∧ RootIn x t
    | .kb => fun s => FlatW dm dd lows x t s ∧ (x.vs.length = 0 ∨ 4 < x.vs.length) ∧
        s.regs.r8.toBitVec = s.regs.rdx.toBitVec - 1#64
    | .kba => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ s.regs.r10.toBitVec = kv (kw2 x t) 0 ∧
        s.regs.r11.toBitVec = kv (kw2 x t) 1 ∧ s.regs.rax.toBitVec = kv (kw2 x t) 2 ∧
        s.regs.r8.toBitVec = kv (kw2 x t) 3
    | .kz5 Y => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ x.vs.length ≤ 8 ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Hit2 x.vi.2 Y (kw2 x t) 5
    | .kz6 Y => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ x.vs.length ≤ 10 ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Hit2 x.vi.2 Y (kw2 x t) 6
    | .kc Y => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ 7 ≤ x.vs.length ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Hit2 x.vi.2 Y (kw2 x t) 4
    | .kc4 Y => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ 7 ≤ x.vs.length ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Hit2 x.vi.2 Y (kw2 x t) 4 ∧ s.regs.r8.toBitVec = kv (kw2 x t) 4
    | .kc5 Y => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ 9 ≤ x.vs.length ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Hit2 x.vi.2 Y (kw2 x t) 5 ∧ s.regs.r8.toBitVec = kv (kw2 x t) 5
    | .kc6 Y => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ 11 ≤ x.vs.length ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Hit2 x.vi.2 Y (kw2 x t) 6 ∧ s.regs.r8.toBitVec = kv (kw2 x t) 6
    | .kbobs Y => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ SlotIn2 x.vi.2 Y ∧ s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧
        s.regs.r10.toBitVec = kv (kw2 x t) 0 ∧ s.regs.r11.toBitVec = kv (kw2 x t) 1 ∧
        s.regs.rax.toBitVec = kv (kw2 x t) 2 ∧ s.regs.r8.toBitVec = kv (kw2 x t) 3
    | .kzm4 Y ws => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ x.vs.length ≤ 6 ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Miss2 x.vi.2 Y (kw2 x t) 4 ws
    | .kzm5 Y ws => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ x.vs.length ≤ 8 ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Miss2 x.vi.2 Y (kw2 x t) 5 ws
    | .kzm6 Y ws => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ x.vs.length ≤ 10 ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Miss2 x.vi.2 Y (kw2 x t) 6 ws
    | .kcobs Y ws => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ 7 ≤ x.vs.length ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Miss2 x.vi.2 Y (kw2 x t) 4 ws
    | .kcm4 Y ws => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ 7 ≤ x.vs.length ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Miss2 x.vi.2 Y (kw2 x t) 4 ws ∧
        s.regs.r8.toBitVec = kv (kw2 x t) 4
    | .kcm5 Y ws => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ 9 ≤ x.vs.length ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Miss2 x.vi.2 Y (kw2 x t) 5 ws ∧
        s.regs.r8.toBitVec = kv (kw2 x t) 5
    | .kcm6 Y ws => fun s => Flat dm dd lows x t s ∧ TwoK x ∧ 11 ≤ x.vs.length ∧ SlotIn2 x.vi.2 Y ∧
        s.regs.r9.toBitVec = x.vi.2.base2 + Y ∧ Miss2 x.vi.2 Y (kw2 x t) 6 ws ∧
        s.regs.r8.toBitVec = kv (kw2 x t) 6
    | .kl => fun s => FlatW dm dd lows x t s ∧ (x.vs.length = 0 ∨ 12 < x.vs.length) ∧
        s.regs.r8.toBitVec = s.regs.rdx.toBitVec - 1#64
    | .klcmp Y i => fun s => Flat dm dd lows x t s ∧ ThreeK x t ∧ SlotIn3 Y ∧
        s.regs.r9.toBitVec = t.regs.r14.toBitVec + 2490368#64 + Y ∧ s.regs.r11.toBitVec = negN i ∧
        1 ≤ i ∧ i ≤ longN x.vs.length ∧ Key3 x t x.vi.2.ws3 (Y.toNat / 8) i
    | .klobs Y => fun s => Flat dm dd lows x t s ∧ ThreeK x t ∧ SlotIn3 Y ∧
        s.regs.r9.toBitVec = t.regs.r14.toBitVec + 2490368#64 + Y ∧
        s.regs.r11.toBitVec = negN (longN x.vs.length) ∧ s.regs.r10.toBitVec = key30 x t ∧
        s.regs.rax.toBitVec = u64At x.vs 0
    | .klput Y i ws => fun s => Flat dm dd lows x t s ∧ ThreeK x t ∧ SlotIn3 Y ∧
        s.regs.r9.toBitVec = t.regs.r14.toBitVec + 2490368#64 + Y ∧ s.regs.r11.toBitVec = negN i ∧
        1 ≤ i ∧ i ≤ longN x.vs.length ∧ Miss3 x t x.vi.2 Y i ws
    | .base => fun s => FlatW dm dd lows x t s
    | .run _ => fun _ => False
    | .plain => fun s => AtCallP t s ∧ FactsN (imT0E V G en) dm dd lows x t ∧ (Live x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 4096) ∧ t.regs.rcx.toBitVec.toNat < satLbr ∧
        (markOf x.img.us t.regs.rdi.toBitVec.toNat).toNat < 240 ∧ RootIn x t
    | .gen | .genm _ => fun _ => False
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((rangeN (imT0E V G en) dm dd lows).pre x t.noMem ∗ R))
    | .go | .low | .kept => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .ima => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .miss1 _ => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .imrun τ => fun s => SepProp.Satisfies (MemF dd x R ra t s (τ.img x.vi.2))
    | .mmrun _ _ => fun _ _ => False
    | .mmplain τ => fun s => SepProp.Satisfies (CallMemE dd x R ra t s x.gen x.ws x.c0 (τ.run x.vi.2))
    | .kb => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .kba => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .kz5 _ => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .kz6 _ => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .kc _ => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .kc4 _ => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .kc5 _ => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .kc6 _ => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .kbobs _ => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .kzm4 _ ws => fun s => SepProp.Satisfies (MemF dd x R ra t s { x.vi.2 with ws2 := ws })
    | .kzm5 _ ws => fun s => SepProp.Satisfies (MemF dd x R ra t s { x.vi.2 with ws2 := ws })
    | .kzm6 _ ws => fun s => SepProp.Satisfies (MemF dd x R ra t s { x.vi.2 with ws2 := ws })
    | .kcobs _ ws => fun s => SepProp.Satisfies (MemF dd x R ra t s { x.vi.2 with ws2 := ws })
    | .kcm4 _ ws => fun s => SepProp.Satisfies (MemF dd x R ra t s { x.vi.2 with ws2 := ws })
    | .kcm5 _ ws => fun s => SepProp.Satisfies (MemF dd x R ra t s { x.vi.2 with ws2 := ws })
    | .kcm6 _ ws => fun s => SepProp.Satisfies (MemF dd x R ra t s { x.vi.2 with ws2 := ws })
    | .kl => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .klcmp _ _ => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .klobs _ => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .klput _ _ ws => fun s => SepProp.Satisfies (MemF dd x R ra t s { x.vi.2 with ws3 := ws })
    | .base => fun s => SepProp.Satisfies (MemF dd x R ra t s x.vi.2)
    | .run _ => fun _ _ => False
    | .plain => fun s => SepProp.Satisfies (CallMemE dd x R ra t s x.gen x.ws x.c0 x.vi.2)
    | .gen | .genm _ => fun _ _ => False
  meas
    | .entry => fun _ => 142
    | .go => fun _ => 141
    | .low => fun _ => 140
    | .kept => fun _ => 139
    | .ima => fun _ => 30
    | .miss1 _ => fun _ => 29
    | .kb => fun _ => 135
    | .kl => fun _ => 134
    | .klcmp _ i => fun _ => 80 + i
    | .klobs _ => fun _ => 70
    | .klput _ i _ => fun _ => 40 + i
    | .kba => fun _ => 28
    | .kc _ => fun _ => 27
    | .kc4 _ => fun _ => 26
    | .kc5 _ => fun _ => 24
    | .kz5 _ => fun _ => 23
    | .kc6 _ => fun _ => 22
    | .kz6 _ => fun _ => 21
    | .kbobs _ => fun _ => 20
    | .kcobs _ _ => fun _ => 19
    | .kcm4 _ _ => fun _ => 18
    | .kzm4 _ _ => fun _ => 17
    | .kcm5 _ _ => fun _ => 16
    | .kzm5 _ _ => fun _ => 15
    | .kcm6 _ _ => fun _ => 14
    | .kzm6 _ _ => fun _ => 13
    | .base => fun _ => 10
    | .imrun _ => fun _ => 5
    | .mmrun _ _ => fun _ => 2
    | .mmplain _ => fun _ => 2
    | .run _ => fun _ => 1
    | .plain => fun _ => 1
    | .gen => fun _ => 1
    | .genm _ => fun _ => 2

/-- **The same cuts with the opened walks**: the frame is the counter's cells with those of `lows` and the call's own `R`; at `mmrun` and `run` the counter holds the opened
walk's state `c`; `gen` and `genm` touch the counter's word for the older table. -/
def cutsN (V : Tables2) (G : TblImg) {en : BitVec 32} (dm dd : Nat) (lows : Gh) (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutF where
  lab := (cutsF V G dm dd lows x (frameN lows x t R) ra t).lab
  pre
    | .mmrun τ c => fun s => AtCallR t s ∧ FactsN (imT0E V G en) dm dd lows x t ∧ (Live x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 4096) ∧ t.regs.rcx.toBitVec.toNat < satLbr ∧ x.vs.length ≤ 32 ∧
        240 ≤ (markOf x.img.us t.regs.rdi.toBitVec.toNat).toNat ∧ NumRun lows x c ∧ PendOK x t x.vi.2 τ ∧ RootIn x t
    | .run c => fun s => AtCallR t s ∧ FactsN (imT0E V G en) dm dd lows x t ∧ (Live x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 4096) ∧ t.regs.rcx.toBitVec.toNat < satLbr ∧
        240 ≤ (markOf x.img.us t.regs.rdi.toBitVec.toNat).toNat ∧ NumRun lows x c ∧ RootIn x t
    | .gen => fun s => AtCallP t s ∧ FactsN (imT0E V G en) dm dd lows x t ∧ (Live x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 4096) ∧ t.regs.rcx.toBitVec.toNat < satLbr
    | .genm τ => fun s => AtCallP t s ∧ FactsN (imT0E V G en) dm dd lows x t ∧ (Live x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 4096) ∧ t.regs.rcx.toBitVec.toNat < satLbr ∧
        x.vs.length ≤ 32 ∧ PendOK x t x.vi.2 τ
    | i => (cutsF V G dm dd lows x (frameN lows x t R) ra t).pre i
  mem
    | .mmrun τ c => fun s => SepProp.Satisfies (CallMemR dd x (NumCells t.regs.r14.toBitVec c ∗ (lowCells t.regs.rsi.toBitVec lows.lows x.vs ∗ R)) ra t s
        x.gen x.ws x.c0 (τ.run x.vi.2))
    | .run c => fun s => SepProp.Satisfies (CallMemR dd x (NumCells t.regs.r14.toBitVec c ∗ (lowCells t.regs.rsi.toBitVec lows.lows x.vs ∗ R)) ra t s
        x.gen x.ws x.c0 x.vi.2)
    | .gen => fun s => SepProp.Satisfies (CallMemE dd x (frameN lows x t R) ra t s x.gen x.ws x.c0 x.vi.2)
    | .genm τ => fun s => SepProp.Satisfies (CallMemE dd x (frameN lows x t R) ra t s x.gen x.ws x.c0 (τ.run x.vi.2))
    | i => (cutsF V G dm dd lows x (frameN lows x t R) ra t).mem i
  meas := (cutsF V G dm dd lows x (frameN lows x t R) ra t).meas

/-- **A region that opens no walk** holds among the cuts with the opened walks, and with an end that its own gives. -/
theorem region_lift {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd : Nat} {lows : Gh} {x : Args (imT0E V G en)} {R : SepProp} {ra : Int64} {t : MachineData}
    {P Q : MachineState → Prop} {i : CutF} (hPQ : ∀ st, P st → Q st) (h : (cutsF V G dm dd lows x (frameN lows x t R) ra t).Region P i)
    (hp : (cutsN V G dm dd lows x R ra t).pre i = (cutsF V G dm dd lows x (frameN lows x t R) ra t).pre i)
    (hm : (cutsN V G dm dd lows x R ra t).mem i = (cutsF V G dm dd lows x (frameN lows x t R) ra t).mem i) :
    (cutsN V G dm dd lows x R ra t).Region Q i := by
  intro s hs m hms
  rw [hp] at hs
  rw [hm] at hms
  refine (h s hs m hms).mono fun st hT => ?_
  rcases hT with hT | ⟨j, hpc, hP, hlt⟩
  · exact Or.inl (hPQ st hT)
  · refine Or.inr ⟨j, hpc, ?_, hlt⟩
    cases j with
    | mmrun τ c => exact hP.1.elim
    | run c => exact hP.1.elim
    | gen => exact hP.1.elim
    | genm τ => exact hP.1.elim
    | _ => exact hP

/-! ## The stack under the opening's call -/

omit [XHost] in
theorem sub16_16r (r : BitVec 64) : r - 16#64 - 16#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The 16 bytes that `inst_rev_n_clear` uses below its return address. -/
theorem region16r (r : BitVec 64) : memRegion (r - 32#64) 16 = (memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8) := by
  have h := memRegion_split (r - 32#64) 8 8 (by decide)
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  exact h

/-- The stack under a call made 8 bytes below the entry, for a callee that uses 16. -/
theorem stk_call16 {dd : Nat} {t : MachineData} (h : StackOK dd t) (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64) (_h : 32 ≤ dd) :
    StackAt 16 (t.regs.rsp.toBitVec - 8#64 - 8) := by
  obtain ⟨hr, hw⟩ := h
  exact ⟨hr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩

/-! ## The regions' statements -/

/-- The region of a cut `c` of the table, for every call. -/
def RegionStmt (c : CutF) : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh} (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData),
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) c

/-- The region of a cut with a slot offset `Y`. -/
def RegionStmtY (c : BitVec 64 → CutF) : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh} (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData) (Y : BitVec 64),
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) (c Y)

/-- The region of a cut with a slot offset `Y` and the second table's words `ws`. -/
def RegionStmtYW (c : BitVec 64 → List (BitVec 64) → CutF) : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh} (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData) (Y : BitVec 64) (ws : List (BitVec 64)),
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) (c Y ws)

/-! ### Table 2 (k = 5 .. 12) -/

def r_kb_stmt : Prop := RegionStmt .kb
def r_kba_stmt : Prop := RegionStmt .kba
def r_kz5_stmt : Prop := RegionStmtY .kz5
def r_kz6_stmt : Prop := RegionStmtY .kz6
def r_kc_stmt : Prop := RegionStmtY .kc
def r_kc4_stmt : Prop := RegionStmtY .kc4
def r_kc5_stmt : Prop := RegionStmtY .kc5
def r_kc6_stmt : Prop := RegionStmtY .kc6
def r_kbobs_stmt : Prop := RegionStmtY .kbobs
def r_kzm4_stmt : Prop := RegionStmtYW .kzm4
def r_kzm5_stmt : Prop := RegionStmtYW .kzm5
def r_kzm6_stmt : Prop := RegionStmtYW .kzm6
def r_kcobs_stmt : Prop := RegionStmtYW .kcobs
def r_kcm4_stmt : Prop := RegionStmtYW .kcm4
def r_kcm5_stmt : Prop := RegionStmtYW .kcm5
def r_kcm6_stmt : Prop := RegionStmtYW .kcm6

/-! ### Table 3 (k = 13 .. 32, depth 0) -/

def r_kl_stmt : Prop := RegionStmt .kl
def r_klobs_stmt : Prop := RegionStmtY .klobs
def r_klcmp_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh} (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData) (Y : BitVec 64) (i : Nat),
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) (.klcmp Y i)
def r_klput_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh} (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData) (Y : BitVec 64) (i : Nat) (ws : List (BitVec 64)),
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) (.klput Y i ws)

/-! ### Table 1, the shared continuation, the body without the memo, the entry -/

def r_entry_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k kl : Nat} {lows : Gh} (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k) (_hl : XInfixAt LowCode.code_inst_low kl)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData),
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) .entry
def r_ima_stmt : Prop := RegionStmt .ima
def r_miss1_stmt : Prop := RegionStmtY .miss1
/-- `base` (it calls `inst_rev_n_clear` when the numbers are used up). -/
def r_base_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh} (_hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear"))
    (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData),
    (cutsN V G dm dd lows x R ra t).Region ((rangeWC (imT0E V G en) dm dd lows.lows en).Outcome dd (lows.args x) R ra t) .base

def r_go_stmt : Prop := RegionStmt .go

def r_kept_stmt : Prop := RegionStmt .kept

def r_low_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd kl : Nat} {lows : Gh}
    (_hgo : (ConLecheX86.F2.Prove.Walk.GoP.goPC V dm (dd - 16)).Meets (dd - 16) (Kraken.Labels.label! "inst_rev_go_p"))
    (_hl : XInfixAt LowCode.code_inst_low kl)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData),
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) .low

/-- `imrun` (it calls `inst_rev_n_clear` when the numbers are used up). -/
def r_imrun_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh} (_hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear"))
    (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData) (τ : Pend),
    (cutsN V G dm dd lows x R ra t).Region ((rangeWC (imT0E V G en) dm dd lows.lows en).Outcome dd (lows.args x) R ra t) (.imrun τ)

/-- `mmrun` (it calls `inst_rev_go_n`). -/
def r_mmrun_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh}
    (_hgo : (goDC (ConLecheX86.Hand.Kept.WkTab.doorT V en) en (ConLecheX86.F2.Prove.Walk.classRoom dm) (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "wk_walk_n"))
    (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData) (τ : Pend) (c : NumSt),
    (cutsN V G dm dd lows x R ra t).Region ((rangeWC (imT0E V G en) dm dd lows.lows en).Outcome dd (lows.args x) R ra t) (.mmrun τ c)

/-- `mmplain` (it calls `inst_rev_go_p`). -/
def r_mmplain_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh}
    (_hgo : (ConLecheX86.F2.Prove.Walk.GoP.goPC V dm (dd - 16)).Meets (dd - 16) (Kraken.Labels.label! "inst_rev_go_p"))
    (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData) (τ : Pend),
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) (.mmplain τ)

/-- `run` (it calls `inst_rev_go_n`). -/
def r_run_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh}
    (_hgo : (goDC (ConLecheX86.Hand.Kept.WkTab.doorT V en) en (ConLecheX86.F2.Prove.Walk.classRoom dm) (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "wk_walk_n"))
    (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt),
    (cutsN V G dm dd lows x R ra t).Region ((rangeWC (imT0E V G en) dm dd lows.lows en).Outcome dd (lows.args x) R ra t) (.run c)

/-- `plain` (it calls `inst_rev_go_p`). -/
def r_plain_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh}
    (_hgo : (ConLecheX86.F2.Prove.Walk.GoP.goPC V dm (dd - 16)).Meets (dd - 16) (Kraken.Labels.label! "inst_rev_go_p"))
    (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData),
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) .plain

/-- `gen`, `genm τ`: the older walk behind `inst_rev_n_old`. -/
def r_gen_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh}
    (_hold : Pin.MeetsPin ConLecheX86.F2.Prove.Walk.Wn.oldW 16 (Kraken.Labels.label! "inst_rev_n_old"))
    (_hgo : (goMC V dm true (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "inst_rev_go_m"))
    (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData),
    (cutsN V G dm dd lows x R ra t).Region ((rangeWC (imT0E V G en) dm dd lows.lows en).Outcome dd (lows.args x) R ra t) .gen

def r_genm_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd k : Nat} {lows : Gh}
    (_hold : Pin.MeetsPin ConLecheX86.F2.Prove.Walk.Wn.oldW 16 (Kraken.Labels.label! "inst_rev_n_old"))
    (_hgo : (goMC V dm true (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "inst_rev_go_m"))
    (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k)
    (x : Args (imT0E V G en)) (R : SepProp) (ra : Int64) (t : MachineData) (τ : Pend),
    (cutsN V G dm dd lows x R ra t).Region ((rangeWC (imT0E V G en) dm dd lows.lows en).Outcome dd (lows.args x) R ra t) (.genm τ)

def rangeMF3_meets_num_stmt : Prop :=
  ∀ {k kl : Nat} (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k) (_hl : XInfixAt LowCode.code_inst_low kl) {V : Tables2} {G : TblImg} {en : BitVec 32} {dm : Nat}
    (_hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear"))
    (_hgn : ∀ dd', (goDC (ConLecheX86.Hand.Kept.WkTab.doorT V en) en (ConLecheX86.F2.Prove.Walk.classRoom dm) dd').Meets dd' (Kraken.Labels.label! "wk_walk_n"))
    (_hgp : ∀ dd', (ConLecheX86.F2.Prove.Walk.GoP.goPC V dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p"))
    (_hold : Pin.MeetsPin ConLecheX86.F2.Prove.Walk.Wn.oldW 16 (Kraken.Labels.label! "inst_rev_n_old"))
    (_hgm : ∀ dd', (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m"))
    (dd : Nat) (lows : List (BitVec 32)), (ConLecheX86.F2.Prove.Walk.Wn.rangeSC (imT0E V G en) dm dd lows en).Meets dd (Kraken.Labels.label! "inst_rev_range_c")

/-- **The final statement**: `inst_rev_range_c` meets `Wn.rangeShC`, the base's contract with the clause of the shut values, at the view `imT V G`, for every place
`G` of the tables, every reservation `dd`, on every host that holds its code at `k`. -/
def rangeMF3_meets_code_stmt : Prop :=
  ∀ {k kl : Nat} (_hk : XInfixAt RangeCodeF3.code_inst_rev_range_c k) (_hl : XInfixAt LowCode.code_inst_low kl) {V : Tables2} {G : TblImg} {dm : Nat}
    (_hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear"))
    (_hgn : ∀ (en : BitVec 32) dd', (goDC (ConLecheX86.Hand.Kept.WkTab.doorT V en) en (ConLecheX86.F2.Prove.Walk.classRoom dm) dd').Meets dd' (Kraken.Labels.label! "wk_walk_n"))
    (_hgp : ∀ dd', (ConLecheX86.F2.Prove.Walk.GoP.goPC V dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p"))
    (_hold : Pin.MeetsPin ConLecheX86.F2.Prove.Walk.Wn.oldW 16 (Kraken.Labels.label! "inst_rev_n_old"))
    (_hgm : ∀ dd', (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m"))
    (dd : Nat), (ConLecheX86.F2.Prove.Walk.Wn.rangeShC (imT V G) dm dd).Meets dd (Kraken.Labels.label! "inst_rev_range_c")

/-! ## The tables' helper statements -/

/-- **A hit in the second table**: a slot whose seven key words are the call's `imKey2` holds the memo-free
answer in its word 4, the store unchanged. -/
def hit2_stmt : Prop :=
  ∀ {st : Store} {m : TblImg} (_hm : TblOK st m) (_hwf : st.WF) {e d : Nat} {vs : List Nat}
    (_he : e < 2 ^ 32) (_hd : d < satLbr) (_hv : ∀ v ∈ vs, v < 2 ^ 32) (_h5 : 5 ≤ vs.length) (_h12 : vs.length ≤ 12)
    {Y : BitVec 64} (_hY : Y.toNat % 64 = 0),
    slotKey m.ws2 8 [0, 1, 2, 3, 5, 6, 7] (Y.toNat / 64) = imKey2 e d vs →
    instRevRangeWF2 memoNever st e vs.toArray 0 vs.length d = some ((m.ws2.getD (Y.toNat / 8 + 4) 0).toNat, st)

def pend_post_stmt : Prop :=
  ∀ {V : Tables2} {G : TblImg} {en : BitVec 32} (x : Args (imT0E V G en)) (t : MachineData) (τ : Pend),
    (imT0E V G en).ok x.st x.img x.vi → x.st.WF → ArgsDec x.st x.args x.As →
    x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E → t.regs.rdi.toBitVec.toNat < 2 ^ 32 →
    t.regs.rcx.toBitVec.toNat < satLbr → TblAcc t.regs.r14.toBitVec x.vi.2 → PendOK x t x.vi.2 τ →
    ∀ (w : BitVec 64) (st' : Store),
      instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
        some (w.toNat, st') →
      TblOK st' (τ.fin x.vi.2 w) ∧ TblKeep G (τ.fin x.vi.2 w) ∧ TblAcc t.regs.r14.toBitVec (τ.fin x.vi.2 w)

/-- The walk call's arguments at the view `V`: the call's ghost values with the other tables' image `x.vi.1`, the
generation `gen`, the area `ws`, whether the live slots hold (`mi`), the cell 3840 `c`. -/
def gArgsI {V : Tables2} {G : TblImg} {en : BitVec 32} (x : Args (imT0E V G en)) (t : MachineData) (gen : BitVec 32)
    (ws : List (BitVec 64)) (mi : Bool) (c : BitVec 64) : GoMArgs V :=
  ⟨⟨x.st, x.img, x.vi.1, x.As, x.vs, t.regs.rsi.toBitVec, x.vs.length, x.E, ws, x.wbase, gen, x.lim, mi⟩, c, ConLecheX86.F2.Prove.Walk.Rest.none⟩

def gArgsP {V : Tables2} {G : TblImg} {en : BitVec 32} (x : Args (imT0E V G en)) (t : MachineData) : ConLecheX86.F2.Prove.Walk.GoP.GoPArgs V :=
  { toGoMArgs := gArgsI x t x.gen x.ws false x.c0, sv := t.regs.r12.toBitVec, kv := x.k0 }

namespace MB

theorem cells_vi {V : Tables2} {G : TblImg} {en : BitVec 32} (S : BitVec 64) (x : Args (imT0E V G en)) :
    (imT0E V G en).cells S x.vi = (V.cells S x.vi.1 ∗ tblCellsE S x.vi.2 en) := rfl

/-- A word of a slot inside a writable table. -/
theorem slot_wr {b Y : BitVec 64} {n : Nat} (h : WrOK b n) (c : Nat) (hc : Y.toNat + c + 8 ≤ n) :
    WrOK (b + Y + BitVec.ofNat 64 c) 8 := by
  have e : b + Y + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (Y.toNat + c) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e]; exact h.sub _ _ (by lia)

omit [XHost] in
theorem toNat_add_c {Y : BitVec 64} {c : Nat} (h : Y.toNat + c < 2 ^ 64) :
    (Y + BitVec.ofNat 64 c).toNat = Y.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- The first table does not wrap. -/
theorem geom_end1 {m : TblImg} (hg : TblGeom m) : m.base.toNat + 8 * m.ws.length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, h, -, -⟩ := hg
  lia

omit [XHost] in
/-- The second table does not wrap. -/
theorem geom_end2 {m : TblImg} (hg : TblGeom m) : m.base2.toNat + 8 * m.ws2.length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, hb2, hl2, h, -, -⟩ := hg
  lia

omit [XHost] in
theorem slot2_assoc (b Y : BitVec 64) : b + Y + 8#64 = b + (Y + 8#64) := by
  rw [BitVec.add_assoc]

end MB

end ConLecheX86.F2.Prove.Kept.RangeMF3
