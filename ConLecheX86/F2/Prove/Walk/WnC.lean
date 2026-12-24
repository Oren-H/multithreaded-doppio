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
open ConLecheX86.Hand.Kept.SlotTab (IsSlot kW aW aRes)
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK WkAcc WkCells)

namespace ConLecheX86.F2.Prove.Walk.Wn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

def wnD : Nat := 2 ^ 32 + 40503

theorem wnD_ok : StepOK wnD := stepOK_low

def keyN (e d N : Nat) : BitVec 64 := keyD wnD e d N

theorem keyLe_keyN {e d N : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) : KeyLe N (keyN e d N) :=
  keyLe_key wnD_ok he (Nat.le_of_lt_succ hd) hN1 (Nat.le_refl N) hN

theorem not_keyLe_next {e d N : Nat} (he : e < 2 ^ 32) (hd : d < satLbr) (hN : N + 1 < 2 ^ 16) : ¬ KeyLe N (keyN e d (N + 1)) :=
  not_keyLe wnD_ok he (Nat.le_of_lt_succ hd) hN (Nat.lt_succ_self N)

def slotN (key : BitVec 64) : Nat := key.toNat % wnSlots

theorem slotN_lt (key : BitVec 64) : slotN key < wnSlots := Nat.mod_lt _ (by decide)

/-- A place's answer (its key is `nKey`). -/
def nRes (wn : List (BitVec 64)) (j : Nat) : BitVec 32 := (wn.getD (2 * j + 1) 0#64).setWidth 32

/-- **The memo of the running walk**: a slot that carries its number holds an answer that stands. -/
def NInv (args : Array Handle) (n B : Nat) (st : Store) (N : Nat) (wn : List (BitVec 64)) : Prop :=
  ∀ j, j < wnSlots → ∀ e d, nKey wn j = keyN e d N → e < 2 ^ 32 → d < satLbr →
    d ≤ satLbr ∧ (∃ E, st.decodeE e = some E ∧ E.looseBVarsBounded (d + B) = true) ∧ lbrCut st e d = false ∧ StableAt args n n e d st (nRes wn j).toNat

/-- **The visit's node fits**: it has no variable from `d + b` on, `d` its depth; the walk's count `k` is all `n` values, or it covers these variables. -/
def Fits (n k b B d : Nat) (E : Expr) : Prop := E.looseBVarsBounded (d + b) = true ∧ b ≤ B ∧ (k = n ∨ b ≤ k)

/-- No variable from `m` on; where another walk shares the table no level name either. -/
def Bnd (q : Rest) (m : Nat) (E : Expr) : Prop := E.looseBVarsBounded m = true ∧ (q.on = true → E.hasLevelParam = false)

/-- **The visit's node fits**: every variable of it that is not bound inside names one of the first `b` values, and `b` is at most the walk's count `k`. -/
def FitsQ (q : Rest) (_n k b B d : Nat) (E : Expr) : Prop := Bnd q (d + b) E ∧ b ≤ B ∧ b ≤ k

/-- **The memo of the running number**: a slot that carries it holds, for a node of the other walk what that one says, else an answer that stands. -/
def NInvQ (q : Rest) (args : Array Handle) (n B : Nat) (st : Store) (N : Nat) (wn : List (BitVec 64)) : Prop :=
  ∀ j, j < wnSlots → ∀ e d, nKey wn j = keyN e d N → e < 2 ^ 32 → d < satLbr →
    ∃ E, st.decodeE e = some E ∧ if q.other E = true then q.slot st e d n (nRes wn j)
      else d ≤ satLbr ∧ Bnd q (d + B) E ∧ lbrCut st e d = false ∧ StableAt args n n e d st (nRes wn j).toNat

def Says (q : Rest) (args : Array Handle) (n B : Nat) (st : Store) (e d : Nat) (r : BitVec 32) : Prop :=
  ∃ E, st.decodeE e = some E ∧ if q.other E = true then q.slot st e d n r
    else d ≤ satLbr ∧ Bnd q (d + B) E ∧ lbrCut st e d = false ∧ StableAt args n n e d st r.toNat

def MInv (C : Nat → BitVec 64 → Prop) (q : Rest) (args : Array Handle) (n B : Nat) (st : Store) (N : Nat) (l : List (BitVec 64)) : Prop :=
  ∀ p, IsSlot l p → ∀ e d, kW l p = keyN e d N → e < 2 ^ 32 → d < satLbr → C p (aW l p) → Says q args n B st e d (aRes (aW l p))

def WkInv (q : Rest) (args : Array Handle) (n B : Nat) (st : Store) (N : Nat) (w : WkSt) : Prop := MInv (fun _ => w.cnt) q args n B st N w.tab

theorem WkInv.start {q : Rest} {args : Array Handle} {n B : Nat} {st : Store} {N : Nat} {w : WkSt} (h : WkOK N w) (hN : N + 1 < 2 ^ 16) :
    WkInv q args n B st (N + 1) w := by
  intro p hp e d hk he hd hc
  have := h.fresh p hp hc
  rw [hk] at this
  exact absurd this (not_keyLe_next he hd hN)

/-- **A walk begins**: nothing in the table carries a new number. -/
theorem NFresh.start {args : Array Handle} {n B : Nat} {st : Store} {N : Nat} {wn : List (BitVec 64)} (h : NFresh N wn) (hN : N + 1 < 2 ^ 16) :
    NInv args n B st (N + 1) wn := by
  intro j hj e d hk he hd
  have := h j hj
  rw [hk] at this
  exact absurd this (not_keyLe_next he hd hN)

/-- **What a walk over these values may begin with**: the slots of the NEXT number are its own. No slot carries that number in the ordinary case (`NumOK.ready`); or
the number was set back by one behind a walk over the same values, whose answers then serve again. -/
structure NumReady (args : Array Handle) (n B : Nat) (st : Store) (c : NumSt) : Prop where
  num : c.num < 2 ^ 16
  old : c.old ≤ c.num
  len : c.wn.length = wnWords
  own : c.num + 1 < 2 ^ 16 → NInv args n B st (c.num + 1) c.wn ∧ NFresh (c.num + 1) c.wn
  wk : WkOK (c.num + 1) c.wk
  ownW : c.num + 1 < 2 ^ 16 → WkInv Rest.none args n B st (c.num + 1) c.wk

theorem NumOK.ready {args : Array Handle} {n B : Nat} {st : Store} {c : NumSt} (h : NumOK c) : NumReady args n B st c :=
  ⟨h.num, h.old, h.len, fun hN => ⟨h.fresh.start hN, h.fresh.mono (Nat.le_succ _)⟩, h.wk.mono (Nat.le_succ _), fun hN => WkInv.start h.wk hN⟩

/-- The number stepped: a walk begins. -/
theorem NumReady.step {args : Array Handle} {n B : Nat} {st : Store} {c : NumSt} (h : NumReady args n B st c) (hN : c.num + 1 < 2 ^ 16) :
    NumOK { c with num := c.num + 1 } ∧ NInv args n B st (c.num + 1) c.wn :=
  ⟨⟨hN, Nat.le_succ_of_le h.old, h.len, (h.own hN).2, h.wk⟩, (h.own hN).1⟩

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

def goWC (V : Tables2) (dm dd : Nat) : Contract (NArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    WalkCellsM t.regs.r14.toBitVec x.toGoArgs x.gen x.ws x.c48 ∗ NumCells t.regs.r14.toBitVec x.nst
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ ArgsDec x.st x.args x.As ∧ x.k ≤ x.vs.length ∧ KOK x.vs.length x.k ∧
    4 * x.vs.length ≤ x.top.toNat ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
    t.regs.rbp.toBitVec.toNat < satLbr ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat = false ∧
    t.regs.r13.toBitVec = keyN 0 t.regs.rbp.toBitVec.toNat x.nst.num ∧ 1 ≤ x.nst.num ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧ NumOK x.nst ∧
    NInvQ x.r x.args x.vs.length x.B x.st x.nst.num x.nst.wn ∧ WkInv x.r x.args x.vs.length x.B x.st x.nst.num x.nst.wk ∧ OldOK x.args x.vs.length x.st x.nst x.gen x.ws ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat) ∧
    FitsQ x.r x.vs.length x.k x.b x.B t.regs.rbp.toBitVec.toNat x.E ∧ Shut0 x.st x.args x.vs.length x.b ∧
    dm ≤ dd ∧ dm ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64), ∃∗ c' : BitVec 64,
    ∃∗ nst' : NumSt,
    ⌜instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat { st := x.st } =
        some (s.regs.rax.toBitVec.toNat, { st := st' }) ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧
      Grow2 x.img img' ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧ nst'.num = x.nst.num ∧ NumOK nst' ∧
      NInvQ x.r x.args x.vs.length x.B st' nst'.num nst'.wn ∧ WkInv x.r x.args x.vs.length x.B st' nst'.num nst'.wk ∧ OldOK x.args x.vs.length st' nst' gen' ws' ∧ nst'.wk.mark = x.nst.wk.mark⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      WalkCellsM t.regs.r14.toBitVec x.toGoArgs gen' ws' c' ∗ NumCells t.regs.r14.toBitVec nst')
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ WrOK x.wbase (8 * aWords) ∧
    RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) ∧ WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords) ∧ WkAcc t.regs.r14.toBitVec

/-- The number that the next walk opens. -/
def nextNum (N : Nat) : Nat := if N + 1 < 2 ^ 16 then N + 1 else 1

def NumRose (en : BitVec 32) (c c' : NumSt) : Prop := c'.num = c.num ∨ (en ≠ 2#32 ∧ c'.num = nextNum c.num)

def goDC (V : Tables2) (en : BitVec 32) (dm dd : Nat) : Contract (NArgs V) :=
  { goWC V dm dd with
    args := fun x t => (goWC V dm dd).args x t ∧ dm + 16 ≤ dd ∧ dm + 16 ≤ t.regs.rsp.toBitVec.toNat ∧ NumGeom t.regs.r14.toBitVec
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64), ∃∗ c' : BitVec 64, ∃∗ nst' : NumSt,
      ⌜instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat { st := x.st } = some (s.regs.rax.toBitVec.toNat, { st := st' }) ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧ NumRose en x.nst nst' ∧ NumOK nst' ∧
        NInvQ x.r x.args x.vs.length x.B st' nst'.num nst'.wn ∧ WkInv x.r x.args x.vs.length x.B st' nst'.num nst'.wk ∧ OldOK x.args x.vs.length st' nst' gen' ws'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ WalkCellsM t.regs.r14.toBitVec x.toGoArgs gen' ws' c' ∗ NumCells t.regs.r14.toBitVec nst') }

def goNC (V : Tables2) (dm dd : Nat) : Contract (NArgs V) :=
  { goWC V dm dd with args := fun x t => (goWC V dm dd).args x t ∧ x.lim.toNat ≤ x.nst.wk.mark.toNat }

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

def emptyC : Contract NumSt where
  pre x t := NumCells t.regs.r14.toBitVec x
  args x t := x.wn.length = wnWords ∧ NumGeom t.regs.r14.toBitVec
  post x t s := ⌜s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9⌝ ∗
    NumCells t.regs.r14.toBitVec ⟨1, 0, List.replicate wnWords 0#64, x.wk⟩
  ends _ _ _ _ := False
  acc _ t := WrOK t.regs.r14.toBitVec 4096 ∧ WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords)

def clearC : Contract NumSt where
  pre x t := NumCells t.regs.r14.toBitVec x
  args x t := x.wn.length = wnWords ∧ NumGeom t.regs.r14.toBitVec
  post x t s := ⌜s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧
      x.wk.turn.toNat + 1 < 2 ^ 32⌝ ∗ NumCells t.regs.r14.toBitVec x.cleared
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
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

/-- **The values that the term `e` can name at the depth `d` are shut**, and at a depth above 0 the term's stored range is its own (below the saturation): what
`inst_rev_range_c` asks of its caller. Without values, or from the depth 65,535 on, only the first half is asked, and it says nothing there. -/
def ShutAt {V : Tables2} (x : Range.Args V) (e d : Nat) : Prop :=
  Shut0 x.st x.args x.vs.length (min (x.st.lbr e - d) x.vs.length) ∧ (x.vs.length ≠ 0 → d < satLbr → d = 0 ∨ x.st.lbr e < satLbr)

def rangeShC [XHost] (V : Tables2) (dm dd : Nat) : Contract (Range.Args V) :=
  { Range.rangeC V dm dd with
    args := fun x t => (Range.rangeC V dm dd).args x t ∧ ShutAt x t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat }

def NumOut {V : Tables2} (en : BitVec 32) (lows : List (BitVec 32)) (x : RArgs V) (e : Nat) (st' : Store) (c' : NumSt) : Prop :=
  c' = x.nst ∨ c' = { x.nst with old := x.nst.num } ∨ (240 ≤ (Range.markOf x.img.us e).toNat ∧ (c'.num = nextNum x.nst.num ∨ (en ≠ 2#32 ∧ c'.num = nextNum (nextNum x.nst.num))) ∧ NumOK c' ∧
    NInv (Range.arrOf (lows ++ x.vs)) (lows ++ x.vs).length x.B st' c'.num c'.wn ∧
    WkInv Rest.none (Range.arrOf (lows ++ x.vs)) (lows ++ x.vs).length x.B st' c'.num c'.wk)

def rangeWC (V : Tables2) (dm dd : Nat) (lows : List (BitVec 32)) (en : BitVec 32) : Contract (RArgs V) where
  pre x t := (Range.rangeC V dm dd).pre x.toArgs t ∗ Range.lowCells t.regs.rsi.toBitVec lows x.vs ∗ NumCells t.regs.r14.toBitVec x.nst
  args x t := (Range.rangeC V dm dd).args x.toArgs t ∧ NumIn lows x t.regs.rsi.toBitVec t.regs.rcx.toBitVec.toNat ∧ NumGeom t.regs.r14.toBitVec ∧
    32 ≤ dd ∧ 32 ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ tp : BitVec 64, ∃∗ kk : BitVec 64, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64), ∃∗ c' : BitVec 64, ∃∗ nst' : NumSt,
    ⌜instRevRangeWF2 memoNever x.st t.regs.rdi.toBitVec.toNat x.args 0 x.vs.length t.regs.rcx.toBitVec.toNat =
        some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ NumOut en lows x t.regs.rdi.toBitVec.toNat st' nst'⌝ ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      Range.Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x.toArgs tp kk gen' ws' c') ∗ Range.lowCells t.regs.rsi.toBitVec lows x.vs ∗
        NumCells t.regs.r14.toBitVec nst')
  ends x t a s := (Range.rangeC V dm dd).ends x.toArgs t a s
  acc x t := (Range.rangeC V dm dd).acc x.toArgs t ∧ WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords) ∧ WkAcc t.regs.r14.toBitVec

/-- **The contract of `inst_rev_range_c`**: the values that the root can name are shut. -/
def rangeSC (V : Tables2) (dm dd : Nat) (lows : List (BitVec 32)) (en : BitVec 32) : Contract (RArgs V) :=
  { rangeWC V dm dd lows en with
    args := fun x t => (rangeWC V dm dd lows en).args x t ∧ ShutAt x.toArgs t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat }

end ConLecheX86.F2.Prove.Walk.Wn
