import ConLecheX86.Hand.Kept.NumTab
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.Hand.Memo.RangeTab
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.Shut0
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-- The key of a visit in the walk `N`. -/
def keyN (e d N : Nat) : BitVec 64 := BitVec.ofNat 64 (e + d * 2 ^ 32 + N * 2 ^ 48)

/-- A key's place: bits 30 to 46 of its product with the text's multiplier. -/
def slotN (key : BitVec 64) : Nat := (key * BitVec.ofInt 64 (-1640531535)).toNat / 2 ^ 30 % wnSlots

theorem slotN_lt (key : BitVec 64) : slotN key < wnSlots := Nat.mod_lt _ (by decide)

/-- A place's answer (its key is `nKey`). -/
def nRes (wn : List (BitVec 64)) (j : Nat) : BitVec 32 := (wn.getD (2 * j + 1) 0#64).setWidth 32

/-- **The memo of the running walk**: a slot that carries its number holds an answer that stands. -/
def NInv (args : Array Handle) (n B : Nat) (st : Store) (N : Nat) (wn : List (BitVec 64)) : Prop :=
  ∀ j, j < wnSlots → ∀ e d, nKey wn j = keyN e d N → e < 2 ^ 32 → d < 2 ^ 16 →
    d ≤ satLbr ∧ (∃ E, st.decodeE e = some E ∧ E.looseBVarsBounded (d + B) = true) ∧ lbrCut st e d = false ∧ StableAt args n n e d st (nRes wn j).toNat

/-- **The visit's node fits**: it has no variable from `d + b` on, `d` its depth; the walk's count `k` is all `n` values, or it covers these variables. -/
def Fits (n k b B d : Nat) (E : Expr) : Prop := E.looseBVarsBounded (d + b) = true ∧ b ≤ B ∧ (k = n ∨ b ≤ k)

/-- No variable from `m` on; where another walk shares the table no level name either. -/
def Bnd (q : Rest) (m : Nat) (E : Expr) : Prop := E.looseBVarsBounded m = true ∧ (q.on = true → E.hasLevelParam = false)

/-- **The visit's node fits**: every variable of it that is not bound inside names one of the first `b` values, and `b` is at most the walk's count `k`. -/
def FitsQ (q : Rest) (_n k b B d : Nat) (E : Expr) : Prop := Bnd q (d + b) E ∧ b ≤ B ∧ b ≤ k

/-- **The memo of the running number**: a slot that carries it holds, for a node of the other walk what that one says, else an answer that stands. -/
def NInvQ (q : Rest) (args : Array Handle) (n B : Nat) (st : Store) (N : Nat) (wn : List (BitVec 64)) : Prop :=
  ∀ j, j < wnSlots → ∀ e d, nKey wn j = keyN e d N → e < 2 ^ 32 → d < 2 ^ 16 →
    ∃ E, st.decodeE e = some E ∧ if q.other E = true then q.slot st e d n (nRes wn j)
      else d ≤ satLbr ∧ Bnd q (d + B) E ∧ lbrCut st e d = false ∧ StableAt args n n e d st (nRes wn j).toNat

/-- **A walk begins**: nothing in the table carries a new number. -/
theorem NFresh.start {args : Array Handle} {n B : Nat} {st : Store} {N : Nat} {wn : List (BitVec 64)} (h : NFresh N wn) (hN : N + 1 < 2 ^ 16) :
    NInv args n B st (N + 1) wn := by
  intro j hj e d hk he hd
  have := h j hj
  rw [hk, keyN, BitVec.toNat_ofNat] at this
  omega

/-- **What a walk over these values may begin with**: the slots of the NEXT number are its own. No slot carries that number in the ordinary case (`NumOK.ready`); or
the number was set back by one behind a walk over the same values, whose answers then serve again. -/
structure NumReady (args : Array Handle) (n B : Nat) (st : Store) (c : NumSt) : Prop where
  num : c.num < 2 ^ 16
  old : c.old ≤ c.num
  len : c.wn.length = wnWords
  own : c.num + 1 < 2 ^ 16 → NInv args n B st (c.num + 1) c.wn ∧ NFresh (c.num + 1) c.wn

theorem NumOK.ready {args : Array Handle} {n B : Nat} {st : Store} {c : NumSt} (h : NumOK c) : NumReady args n B st c :=
  ⟨h.num, h.old, h.len, fun hN => ⟨h.fresh.start hN, h.fresh.mono (Nat.le_succ _)⟩⟩

/-- The number stepped: a walk begins. -/
theorem NumReady.step {args : Array Handle} {n B : Nat} {st : Store} {c : NumSt} (h : NumReady args n B st c) (hN : c.num + 1 < 2 ^ 16) :
    NumOK { c with num := c.num + 1 } ∧ NInv args n B st (c.num + 1) c.wn :=
  ⟨⟨hN, Nat.le_succ_of_le h.old, h.len, (h.own hN).2⟩, (h.own hN).1⟩

/-- The older table inside a walk: while its generation was taken for the running walk, its live slots are this walk's. -/
def OldOK (args : Array Handle) (n : Nat) (st : Store) (c : NumSt) (gen : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  c.old = c.num → MemoInv Rest.none args n st gen ws

/-- The ghost values of a call of `inst_rev_go_n`. -/
structure NArgs (V : Tables2) extends GoArgs V where
  c48 : BitVec 64
  nst : NumSt
  b : Nat
  B : Nat
  /-- The other walk that shares the memo. -/
  r : Rest := Rest.none

variable [XHost]

/-- **The contract of `inst_rev_go_n`** (`rdi` = the node, `rbp` = the depth, `r13 = N << 48 | d << 32`): all saved registers are given back. -/
def goNC (V : Tables2) (dm dd : Nat) : Contract (NArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    WalkCellsM t.regs.r14.toBitVec x.toGoArgs x.gen x.ws x.c48 ∗ NumCells t.regs.r14.toBitVec x.nst
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ ArgsDec x.st x.args x.As ∧ x.k ≤ x.vs.length ∧ KOK x.vs.length x.k ∧
    4 * x.vs.length ≤ x.top.toNat ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
    t.regs.rbp.toBitVec.toNat < satLbr ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat = false ∧
    t.regs.r13.toBitVec = keyN 0 t.regs.rbp.toBitVec.toNat x.nst.num ∧ 1 ≤ x.nst.num ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧ NumOK x.nst ∧
    NInvQ x.r x.args x.vs.length x.B x.st x.nst.num x.nst.wn ∧ OldOK x.args x.vs.length x.st x.nst x.gen x.ws ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat) ∧
    FitsQ x.r x.vs.length x.k x.b x.B t.regs.rbp.toBitVec.toNat x.E ∧ Shut0 x.st x.args x.vs.length x.b ∧
    dm ≤ dd ∧ dm ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64), ∃∗ c' : BitVec 64,
    ∃∗ nst' : NumSt,
    ⌜instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat { st := x.st } =
        some (s.regs.rax.toBitVec.toNat, { st := st' }) ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧
      Grow2 x.img img' ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧ nst'.num = x.nst.num ∧ NumOK nst' ∧
      NInvQ x.r x.args x.vs.length x.B st' nst'.num nst'.wn ∧ OldOK x.args x.vs.length st' nst' gen' ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      WalkCellsM t.regs.r14.toBitVec x.toGoArgs gen' ws' c' ∗ NumCells t.regs.r14.toBitVec nst')
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ WrOK x.wbase (8 * aWords) ∧
    RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) ∧ WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords)

/-- The ghost values of `inst_rev_n_old`: the values, a store, the older table and the counter's state. -/
structure OArgs where
  args : Array Handle
  n : Nat
  st : Store
  gen : BitVec 32
  wbase : BitVec 64
  ws : List (BitVec 64)
  c48 : BitVec 64
  nst : NumSt

/-- The memory of `inst_rev_n_old`. -/
def OldMem (S : BitVec 64) (x : OArgs) (gen : BitVec 32) (ws : List (BitVec 64)) (c48 : BitVec 64) (nst : NumSt) : SepProp :=
  (((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ws) ∗ ((S + 3840#64) ↦₆₄ c48)) ∗ NumCells S nst

/-- **The contract of `inst_rev_n_old`** (`rcx` = the count, `rbp` = the depth): `r13` = a generation of the older table whose live slots are this walk's, the
cell 3840 = the older key's upper half. It gives up `r13` (`Pin.MeetsPin`). -/
def oldC : Contract OArgs where
  pre x t := OldMem t.regs.r14.toBitVec x x.gen x.ws x.c48 x.nst
  args x t := x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧ NumOK x.nst ∧ 1 ≤ x.nst.num ∧
    OldOK x.args x.n x.st x.nst x.gen x.ws ∧ t.regs.rbp.toBitVec.toNat < 2 ^ 16
  post x t s := ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64),
    ⌜s.regs.r13.toBitVec = BitVec.setWidth 64 gen' ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧
      MemoInv Rest.none x.args x.n x.st gen' ws'⌝ ∗
    OldMem t.regs.r14.toBitVec x gen' ws' (kd48 t.regs.rcx.toBitVec.toNat t.regs.rbp.toBitVec.toNat) { x.nst with old := x.nst.num }
  ends _ _ _ _ := False
  acc x t := WrOK t.regs.r14.toBitVec 4096 ∧ WrOK x.wbase (8 * aWords)

/-- **The contract of `inst_rev_n_clear`**: the table empty, the number 1. -/
def clearC : Contract NumSt where
  pre x t := NumCells t.regs.r14.toBitVec x
  args x t := x.wn.length = wnWords ∧ NumGeom t.regs.r14.toBitVec
  post _ t s := ⌜s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9⌝ ∗
    NumCells t.regs.r14.toBitVec ⟨1, 0, List.replicate wnWords 0#64⟩
  ends _ _ _ _ := False
  acc _ t := WrOK t.regs.r14.toBitVec 4096 ∧ WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords)

structure RArgs (V : Tables2) extends Range.Args V where
  nst : NumSt
  b : Nat
  B : Nat

/-- **What the call asks of the counter**: the next number's slots are answers over `lows` and the call's values (none at all in the ordinary case), whose term fits; `lows`
are values that lie just under the call's own (`Range.lowCells`), none in the ordinary case. -/
def NumIn {V : Tables2} (lows : List (BitVec 32)) (x : RArgs V) (top : BitVec 64) (d : Nat) : Prop :=
  Fits (lows ++ x.vs).length x.vs.length x.b x.B d x.E ∧
    NumReady (Range.arrOf (lows ++ x.vs)) (lows ++ x.vs).length x.B x.st x.nst ∧
    (lows = [] ∨ ((lows ++ x.vs).length < 2 ^ 16 ∧ (∃ Al, ArgsDec x.st (Range.arrOf (lows ++ x.vs)) Al) ∧ 4 * (lows ++ x.vs).length ≤ top.toNat ∧
      RdOK (top - BitVec.ofNat 64 (4 * (lows ++ x.vs).length)) (4 * (lows ++ x.vs).length)))

/-- The number that the next walk opens. -/
def nextNum (N : Nat) : Nat := if N + 1 < 2 ^ 16 then N + 1 else 1

/-- **The values that the term `e` can name at the depth `d` are shut**, and at a depth above 0 the term's stored range is its own (below the saturation): what
`inst_rev_range_c` asks of its caller. Without values, or from the depth 65,535 on, only the first half is asked, and it says nothing there. -/
def ShutAt {V : Tables2} (x : Range.Args V) (e d : Nat) : Prop :=
  Shut0 x.st x.args x.vs.length (min (x.st.lbr e - d) x.vs.length) ∧ (x.vs.length ≠ 0 → d < satLbr → d = 0 ∨ x.st.lbr e < satLbr)

def rangeShC [XHost] (V : Tables2) (dm dd : Nat) : Contract (Range.Args V) :=
  { Range.rangeC V dm dd with
    args := fun x t => (Range.rangeC V dm dd).args x t ∧ ShutAt x t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat }

/-- **What became of the counter**: the number and its table stand as they were (the older walk alone was used, if any), or the call, on a term from the size mark 240 on, opened the next number, whose slots are answers over `lows` and
the call's values. -/
def NumOut {V : Tables2} (lows : List (BitVec 32)) (x : RArgs V) (e : Nat) (st' : Store) (c' : NumSt) : Prop :=
  c' = x.nst ∨ c' = { x.nst with old := x.nst.num } ∨ (240 ≤ (Range.markOf x.img.us e).toNat ∧ c'.num = nextNum x.nst.num ∧ NumOK c' ∧
    NInv (Range.arrOf (lows ++ x.vs)) (lows ++ x.vs).length x.B st' c'.num c'.wn)

def rangeWC (V : Tables2) (dm dd : Nat) (lows : List (BitVec 32)) : Contract (RArgs V) where
  pre x t := (Range.rangeC V dm dd).pre x.toArgs t ∗ Range.lowCells t.regs.rsi.toBitVec lows x.vs ∗ NumCells t.regs.r14.toBitVec x.nst
  args x t := (Range.rangeC V dm dd).args x.toArgs t ∧ NumIn lows x t.regs.rsi.toBitVec t.regs.rcx.toBitVec.toNat ∧ NumGeom t.regs.r14.toBitVec ∧
    32 ≤ dd ∧ 32 ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ tp : BitVec 64, ∃∗ kk : BitVec 64, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64), ∃∗ c' : BitVec 64, ∃∗ nst' : NumSt,
    ⌜instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
        some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ NumOut lows x t.regs.rdi.toBitVec.toNat st' nst'⌝ ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      Range.Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x.toArgs tp kk gen' ws' c') ∗ Range.lowCells t.regs.rsi.toBitVec lows x.vs ∗
        NumCells t.regs.r14.toBitVec nst')
  ends x t a s := (Range.rangeC V dm dd).ends x.toArgs t a s
  acc x t := (Range.rangeC V dm dd).acc x.toArgs t ∧ WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords)

/-- **The contract of `inst_rev_range_c`**: the values that the root can name are shut. -/
def rangeSC (V : Tables2) (dm dd : Nat) (lows : List (BitVec 32)) : Contract (RArgs V) :=
  { rangeWC V dm dd lows with
    args := fun x t => (rangeWC V dm dd lows).args x t ∧ ShutAt x.toArgs t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat }

end ConLecheX86.F2.Prove.Walk.Wn
