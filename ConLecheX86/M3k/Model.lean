-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3k.Iface
public import ConLecheX86.M3k.Stop
public import ConLecheX86.M3a.LevelInst
public import ConLecheX86.M4a.ResWalk
public import ConLecheX86.Level.Core

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-! ## The monad -/

/-! ## Memo tables -/

/-- A memo table: a finite partial map. -/
structure Memo (K V : Type) [BEq K] [Hashable K] where
  map : Std.HashMap K V := {}

namespace Memo

variable {K V : Type} [BEq K] [Hashable K]

instance : Inhabited (Memo K V) := ⟨{}⟩

/-- Probe. -/
@[inline] def get? (t : Memo K V) (k : K) : Option V := t.map[k]?

/-- Store (the policy of the slot: here an insert). -/
@[inline] def put (t : Memo K V) (k : K) (v : V) : Memo K V := ⟨t.map.insert k v⟩

/-- **The one law the invariant uses**: a read after a put is the put entry or an old one. -/
theorem get?_put [LawfulBEq K] {t : Memo K V} {k k' : K} {v v' : V}
    (h : (t.put k v).get? k' = some v') : (k = k' ∧ v = v') ∨ t.get? k' = some v' := by
  simp only [put, get?, Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i hk; cases h; exact Or.inl ⟨eq_of_beq hk, rfl⟩
  · exact Or.inr h

theorem get?_empty {k : K} : (({} : Memo K V)).get? k = none := by
  show (({} : Std.HashMap K V))[k]? = none
  simp

end Memo

/-- A read view of a memo: what a probe answers at each key. The kept tables of the machine are
VIEWED through it (`RState.memos`, `RState.ruleBody`, `RState.eqv`); an exact map gives its own. -/
structure MemoV (K V : Type) where
  get? : K → Option V := fun _ => none

namespace Memo

variable {K V : Type} [BEq K] [Hashable K]

/-- The view of an exact map. -/
@[inline] def view (t : Memo K V) : MemoV K V := ⟨t.get?⟩

end Memo

/-- The five handle-valued entry points that have a memo in con-leche. The cheap mode's whnfCore
memo is NOT kept by the machine: its slot stays so that
the case splits of M2 build, it is never probed or written (`Slot.kept`,
`whnfCoreLookupH`), and it goes at the next revision of the frame. -/
inductive Slot where
  | whnfCore
  | whnfCoreCheap
  | whnf
  | infer
  | inferIO
deriving Repr, DecidableEq

@[inline] def Slot.kept (_eager : Bool) : Slot → Bool
  | .whnfCore | .whnf => true
  | .whnfCoreCheap => false
  | .infer | .inferIO => true

/-- **The phase-memo id of a slot**: the
`sid` the machine's put texts pass to `lm_put` in `r9d`. The X-record slots keep their slot index (`kr_x_put`'s
phase arm passes the slot it computed): plain whnf 0, plain inferIO 1, eager whnfCore 2, eager whnf 3, eager
infer 4, eager inferIO 5; plain infer 6 (`kr_type_put`, T1's memo) and plain whnfCore 7 (`kr_wcore_put`, T2's
memo). The cheap whnfCore slot is never put (`Slot.kept`); its 0 is never used. -/
@[inline] def Slot.sid (eager : Bool) : Slot → Nat
  | .whnfCore => if eager then 2 else 7
  | .whnfCoreCheap => 0
  | .whnf => if eager then 3 else 0
  | .infer => if eager then 4 else 6
  | .inferIO => if eager then 5 else 1

/-- One tower's entry-point memos as VIEWS of the
machine's tables (`RState.memos`). -/
structure MemoSet where
  whnfCore : MemoV Handle Handle := {}
  whnfCoreCheap : MemoV Handle Handle := {}
  whnf : MemoV Handle Handle := {}
  infer : MemoV Handle Handle := {}
  inferIO : MemoV Handle Handle := {}
  defeq : MemoV (Handle × Handle) Bool := {}

instance : Inhabited MemoSet := ⟨{}⟩

namespace MemoSet

/-- The memo of a slot. -/
@[inline] def get (ms : MemoSet) : Slot → MemoV Handle Handle
  | .whnfCore => ms.whnfCore
  | .whnfCoreCheap => ms.whnfCoreCheap
  | .whnf => ms.whnf
  | .infer => ms.infer
  | .inferIO => ms.inferIO

end MemoSet

/-- The machine's multiplicative hash constant (`HC_BIN`). -/
def hcBin : Nat := 0x9E3779B97F4A7C15

/-- `ceil (log2 n)` (0 for `n ≤ 1`). -/
def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- T10 / T12 size: `clamp (clog2 (inLen >>> 10)) 10 24` (R0 `C_SIDE_DIVLOG/MINLOG/MAXLOG`). -/
def sideLogOf (inLen : Nat) : Nat := max 10 (min 24 (clog2 (inLen >>> 10)))
/-- XMAP capacity: `clamp (clog2 (inLen >>> 8)) 16 31` (R0 `C_XMAP_*`). -/
def xLogOf (inLen : Nat) : Nat := max 16 (min 31 (clog2 (inLen >>> 8)))
/-- PAIR sets: `clamp (clog2 (inLen >>> 8)) 12 26` (R0 `C_PAIR_*`). -/
def pairLogOf (inLen : Nat) : Nat := max 12 (min 26 (clog2 (inLen >>> 8)))
def localLogOf (inLen : Nat) : Nat := max 12 (min 22 (clog2 (inLen >>> 8)))

/-- The top `m` bits of a 64-bit product with `HC_BIN`. -/
@[inline] def hcTop (m x : Nat) : Nat := (x * hcBin % 2 ^ 64) >>> (64 - m)

/-- T10's cell of the key `(c, cj, us)`: `k0 = c + 2^32 us`, `h = ((k0 C) xor cj) C`. -/
def ruleSlot (m : Nat) (k : Handle × Handle × Handle) : Nat :=
  hcTop m ((k.1 + 2 ^ 32 * k.2.2) * hcBin % 2 ^ 64 ^^^ k.2.1)

/-- T12's cell of the ordered key `(u, v)`: `k0 = u + 2^32 v`. -/
def leqvSlot (m : Nat) (k : Handle × Handle) : Nat := hcTop m (k.1 + 2 ^ 32 * k.2)

/-- T7's set of the ordered key `(a, b)`. -/
def pairSet (s : Nat) (k : Handle × Handle) : Nat := hcTop s (k.1 + 2 ^ 32 * k.2)

/-- T15's set of the whole key `h | sid << 32 | gen << 35` (R0 `LM_SID_SHIFT`, `LM_GEN_SHIFT`; the set offset
`((key * HC_BIN) >> S_LOCAL_SHIFT) & LM_SET_ALIGN` with `S_LOCAL_SHIFT = 59 - m` is set `hcTop m key`). -/
def locSet (m : Nat) (h : Handle) (sid gen : Nat) : Nat := hcTop m (h + 2 ^ 32 * sid + 2 ^ 35 * gen)

/-- LBV's slot of the key `e | c << 32` (R0 `LBV_IDX_SHIFT` 38: the byte offset
`((key * HC_BIN) >> 38) & -16` of 2^22 slots of 16 bytes is slot `hcTop 22 key`). -/
def lbvSlot (e : Handle) (c : Nat) : Nat := hcTop 22 (e + 2 ^ 32 * c)

structure XRec where
  whnfP : Option Handle := none
  inferIOP : Option Handle := none
  whnfCoreE : Option Handle := none
  whnfE : Option Handle := none
  inferE : Option Handle := none
  inferIOE : Option Handle := none
  seen : Nat := 0
deriving Inhabited, Repr

/-- One way of a PAIR set: the ordered key, the tower, the verdict, and the generation of the overlay it was put
at: `gen = 0` is a LASTING entry (both keys resolve in the installed environment), `gen = g + 1` a PHASE entry, valid
only while the generation `lgen` is `g`. The machine's value word: byte 0 is `1 + r`, byte 1 the tower, plus 2
for a phase entry, bits 32 to 63 the generation `g`. -/
structure Way where
  key : Handle × Handle
  eager : Bool
  r : Bool
  gen : Nat
deriving DecidableEq, Repr

/-- A way's answer at key `k` in tower `eager` for an entry of generation `gen` (0: the lasting entries; the machine
compares the key word, the tower byte and, for a phase entry, the generation). -/
@[inline] def Way.atG? (o : Option Way) (eager : Bool) (gen : Nat) (k : Handle × Handle) : Option Bool :=
  o.bind fun w => if w.key == k && w.eager == eager && w.gen == gen then some w.r else none

/-- A way's LASTING answer at key `k` in tower `eager`. -/
@[inline] def Way.at? (o : Option Way) (eager : Bool) (k : Handle × Handle) : Option Bool :=
  Way.atG? o eager 0 k

/-- One way of a T15 set: the key handle, the memo it belongs to (`sid` 0..5 the X-record
slots, 6 plain infer, 7 plain whnfCore: R0 `LM_SID_*`), the value and the generation it was put at (the
machine's whole key word is `key | sid << 32 | gen << 35`, its value word `v`). -/
structure LWay where
  key : Handle
  sid : Nat
  v : Handle
  gen : Nat
deriving DecidableEq, Repr

/-- A T15 way's answer at handle `k`, memo `sid` and generation `gen`: the way answers only when the WHOLE
key agrees, the generation included (the machine compares the whole key word `key | sid << 32 | gen << 35`),
so a way put before an overlay change never answers - a bump of `S_OVL_GEN` empties T15 logically, which is
con-leche's flush with the table never walked. -/
@[inline] def LWay.at? (o : Option LWay) (sid gen : Nat) (k : Handle) : Option Handle :=
  o.bind fun w => if w.key == k && w.sid == sid && w.gen == gen then some w.v else none

/-- One LBV slot: the term handle `e`, the cursor `c`, the width `w` and the answer `r` of
`has_loose_bvar_in_go_m` (the machine's key word `e | c << 32`, then `w` (u32) and the answer (u32)). -/
structure LbvSlot where
  e : Handle
  c : Nat
  w : Nat
  r : Bool
deriving DecidableEq, Repr

/-- **What the head machine reads of the state block besides the kept tables**: `counts`, the words of the table that
says how often a constant's value was entered as the file has it, and `room`, the free bytes of the explicit stack. No
answer depends on either: they choose the way a head is computed. -/
structure HmSt where
  counts : List (BitVec 64) := []
  room : Nat := 0
deriving Inhabited

/-- The state's words of the head machine at the checker's entry: a table of 8,192 zero words, and `room` free bytes. -/
def HmSt.entry (room : Nat) : HmSt := { counts := List.replicate 8192 0#64, room := room }

structure RState where
  store : Store
  /-- T1: plain infer (node word 2, low half) -/
  t1 : Memo Handle Handle := {}
  /-- T2: plain whnfCore, full mode (node word 2, high half) -/
  t2 : Memo Handle Handle := {}
  /-- T3-T5: the keys with an X-record and their four slots (XMAP + X-records) -/
  xrec : Std.HashMap Handle XRec := {}
  /-- T7: the PAIR sets (set index ↦ way 0, way 1) -/
  pair : Std.HashMap Nat (Option Way × Option Way) := {}
  /-- T8: const node `const n us` ↦ the stored type of `n` at `us` (the const node's word 3, low) -/
  constTy : Memo Handle Handle := {}
  /-- T9: const node `const n us` ↦ the stored value of the definition `n` at `us` (word 3, high) -/
  constVal : Memo Handle Handle := {}
  /-- T10: the rule-body cells (cell ↦ key (recursor, constructor, level list), body) -/
  ruleC : Std.HashMap Nat ((Handle × Handle × Handle) × Handle) := {}
  /-- level ↦ `Level.simplify` of it (the level node's cell) -/
  lsimp : Memo Handle Handle := {}
  /-- level ↦ `Level.isNonZero` of it (never written: the machine keeps no such memo) -/
  lnz : Memo Handle Bool := {}
  /-- T12: the level-equivalence cells (cell ↦ ordered key, verdict; only `some b` is kept) -/
  leqvC : Std.HashMap Nat ((Handle × Handle) × Bool) := {}
  inst : Memo (Handle × List Handle × Nat) Handle := {}
  /-- the maximum `Nat` size of the declaration (con-leche `CState.maxNatSize`); only read -/
  maxNatSize : Nat := Cached.maxNatSizeDefault
  /-- log2 of the T10 / T12 cell count -/
  sideLog : Nat := 10
  xLog : Nat := 16
  /-- log2 of the PAIR set count -/
  pairLog : Nat := 12
  /-- log2 of the T15 set count -/
  localLog : Nat := 12
  /-- the T15 generation, the machine's `S_OVL_GEN`: 1 at the entry, one more at every
  overlay push and at every pop that pops; a T15 way answers only at the current generation -/
  lgen : Nat := 1
  /-- T15: the phase memo's 2-way sets (set index ↦ way 0, the newer; way 1, the older) -/
  loc : Std.HashMap Nat (Option LWay × Option LWay) := {}
  /-- LBV: the loose-bvar walk's direct-mapped slots (slot index ↦ slot) -/
  lbv : Std.HashMap Nat LbvSlot := {}
  /-- the number of X-records of the area (`S_XREC_LIMIT`; cap16): `C_XREC = 2 ^ 29` in the full map, the default, written as the numeral `536870912`
  (= `2 ^ 29`) so that `simp`'s normal form of a literal state is the literal itself; a new record needs
  its top (count + 1) below it -/
  xRecLim : Nat := 536870912
  /-- the head machine's words of the state block (`HmSt`): the counts' table and the explicit stack's free bytes -/
  hm : HmSt := {}

/-- The model's monad. -/
abbrev RM := StateT RState (Except Stop)

namespace RState

/-- The state at the checker's entry: the store, empty tables, the sizes from the input length, the head machine's words
(zero counts, an explicit stack of the full map's 2 GiB). -/
def init (st : Store) (inLen : Nat) : RState :=
  { store := st, sideLog := sideLogOf inLen, xLog := xLogOf inLen, pairLog := pairLogOf inLen,
    localLog := localLogOf inLen, hm := HmSt.entry 2147483648 }

def getU (s : RState) : Bool → Slot → Handle → Option Handle
  | false, .whnfCore, k => s.t2.get? k
  | false, .infer, k => s.t1.get? k
  | false, .whnf, k => s.xrec[k]?.bind (·.whnfP)
  | false, .inferIO, k => s.xrec[k]?.bind (·.inferIOP)
  | true, .whnfCore, k => s.xrec[k]?.bind (·.whnfCoreE)
  | true, .whnf, k => s.xrec[k]?.bind (·.whnfE)
  | true, .infer, k => s.xrec[k]?.bind (·.inferE)
  | true, .inferIO, k => s.xrec[k]?.bind (·.inferIOE)
  | _, _, _ => none

def getL (s : RState) (sid : Nat) (k : Handle) : Option Handle :=
  match s.loc[locSet s.localLog k sid s.lgen]? with
  | some (w₀, w₁) => (LWay.at? w₀ sid s.lgen k).or (LWay.at? w₁ sid s.lgen k)
  | none => none

def xPut (s : RState) (k : Handle) (f : XRec → XRec) : RState :=
  match s.xrec[k]? with
  | some x => { s with xrec := s.xrec.insert k (f x) }
  | none =>
    if s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim then
      { s with xrec := s.xrec.insert k (f {}) }
    else s

def putURaw (s : RState) : Bool → Slot → Handle → Handle → RState
  | false, .whnfCore, k, v => { s with t2 := s.t2.put k v }
  | false, .infer, k, v => { s with t1 := s.t1.put k v }
  | false, .whnf, k, v => s.xPut k fun x => { x with whnfP := some v }
  | false, .inferIO, k, v => s.xPut k fun x => { x with inferIOP := some v }
  | true, .whnfCore, k, v => s.xPut k fun x => { x with whnfCoreE := some v }
  | true, .whnf, k, v => s.xPut k fun x => { x with whnfE := some v }
  | true, .infer, k, v => s.xPut k fun x => { x with inferE := some v }
  | true, .inferIO, k, v => s.xPut k fun x => { x with inferIOE := some v }
  | _, _, _, _ => s

/-- **The defeq probe** of tower `eager` at the ordered key (way 0, then way 1): the lasting entries. -/
def getB (s : RState) (eager : Bool) (k : Handle × Handle) : Option Bool :=
  match s.pair[pairSet s.pairLog k]? with
  | some (w₀, w₁) => (Way.at? w₀ eager k).or (Way.at? w₁ eager k)
  | none => none

/-- **The phase probe** of the pair table: the entries put at the current generation (way 0, then way 1). It is not
part of `memos`, for the reason `getL` gives: such an entry's keys need not resolve in the installed environment. -/
def getP (s : RState) (eager : Bool) (k : Handle × Handle) : Option Bool :=
  match s.pair[pairSet s.pairLog k]? with
  | some (w₀, w₁) => (Way.atG? w₀ eager (s.lgen + 1) k).or (Way.atG? w₁ eager (s.lgen + 1) k)
  | none => none

/-- **The pair table's write** (no guard) of an entry of generation `gen`: way 0 shifts to way 1, the new way is
way 0. -/
def putWay (s : RState) (eager : Bool) (gen : Nat) (k : Handle × Handle) (r : Bool) : RState :=
  let i := pairSet s.pairLog k
  let w₀ := match s.pair[i]? with | some (w, _) => w | none => none
  { s with pair := s.pair.insert i (some ⟨k, eager, r, gen⟩, w₀) }

/-- **The defeq write** (no guard): a lasting entry. -/
def putBRaw (s : RState) (eager : Bool) (k : Handle × Handle) (r : Bool) : RState :=
  s.putWay eager 0 k r

/-- **The phase write** (no guard): an entry of the current generation. -/
def putPRaw (s : RState) (eager : Bool) (k : Handle × Handle) (r : Bool) : RState :=
  s.putWay eager (s.lgen + 1) k r

def putLRaw (s : RState) (sid : Nat) (k v : Handle) : RState :=
  let i := locSet s.localLog k sid s.lgen
  let w₀ := match s.loc[i]? with | some (w, _) => w | none => none
  { s with loc := s.loc.insert i (some ⟨k, sid, v, s.lgen⟩, w₀) }

/-- **The memo set of a tower**: the views of the tables at flag `eager`. -/
def memos (s : RState) (eager : Bool) : MemoSet where
  whnfCore := ⟨s.getU eager .whnfCore⟩
  whnfCoreCheap := ⟨s.getU eager .whnfCoreCheap⟩
  whnf := ⟨s.getU eager .whnf⟩
  infer := ⟨s.getU eager .infer⟩
  inferIO := ⟨s.getU eager .inferIO⟩
  defeq := ⟨s.getB eager⟩

/-- The plain tower's memo set. -/
@[inline] def plain (s : RState) : MemoSet := s.memos false
/-- The eager tower's memo set. -/
@[inline] def eagerM (s : RState) : MemoSet := s.memos true

/-- T10's view: the cell of the key, if its key is the key. -/
def ruleBody (s : RState) : MemoV (Handle × Handle × Handle) Handle :=
  ⟨fun k => match s.ruleC[ruleSlot s.sideLog k]? with
    | some (k', b) => if k' == k then some b else none
    | none => none⟩

/-- T10's write: the key's cell overwritten. -/
def putRule (s : RState) (k : Handle × Handle × Handle) (v : Handle) : RState :=
  { s with ruleC := s.ruleC.insert (ruleSlot s.sideLog k) (k, v) }

/-- T12's view. -/
def eqv (s : RState) : MemoV (Handle × Handle) Bool :=
  ⟨fun k => match s.leqvC[leqvSlot s.sideLog k]? with
    | some (k', b) => if k' == k then some b else none
    | none => none⟩

/-- T12's write: the key's cell overwritten. -/
def putEqv (s : RState) (k : Handle × Handle) (b : Bool) : RState :=
  { s with leqvC := s.leqvC.insert (leqvSlot s.sideLog k) (k, b) }

@[inline] def putU (s : RState) (fe : EnvV) (eager : Bool) (sl : Slot) (k v : Handle) : RState :=
  if s.store.resBit k then s.putURaw eager sl k v
  else if !fe.ovl.isEmpty && sl.kept eager then s.putLRaw (sl.sid eager) k v
  else s

/-- **The defeq put with its policy** (both signs are kept, as `memoBI`): a lasting entry when both keys' R bits are
set; a put the bits refuse while an overlay is in use is a phase entry; outside a phase it writes nothing. -/
@[inline] def putB (s : RState) (fe : EnvV) (eager : Bool) (a b : Handle) (r : Bool) : RState :=
  if s.store.resBit a && s.store.resBit b then s.putBRaw eager (a, b) r
  else if !fe.ovl.isEmpty then s.putPRaw eager (a, b) r
  else s

/-- **The R-bit refresh at a key**: at a BOUNDARY view (`fe.ovl = []`) the constants walk that SETS the R bit of
every visited node that resolves (`resMarkH`, M4a), with the STORE's literal flags (`natRes`/`strRes`
= the machine's `S_LIT_RES`); with an overlay nothing (the R bit means the prefix environment).
`none`: a node on the walk does not decode (the machine's `cl_exhausted`). Only `store.res` changes. -/
def fresh (fe : EnvV) (s : RState) (k : Handle) : Option RState :=
  if fe.ovl.isEmpty then
    (resMarkH s.store fe s.store.natRes s.store.strRes k).map fun p => { s with store := p.2 }
  else some s

/-- The refresh as a put site runs it: only on a CLEAR bit (a set bit is not walked). -/
def freshFor (fe : EnvV) (s : RState) (k : Handle) : Option RState :=
  if s.store.resBit k then some s else s.fresh fe k

end RState

/-! ## The memo operations in the monad -/

/-- **`kr_fresh` at a put site**: the key's bit; on a clear bit the refresh (`RState.freshFor`); the
put that follows re-tests the bit (`RState.putU` / `putB` / `putConstTy` / `putConstVal`). -/
@[inline] def freshH (fe : EnvV) (k : Handle) : RM Unit := do
  match (← get).freshFor fe k with
  | some s' => set s'
  | none => throw .exhausted

@[inline] def probeU (fe : EnvV) (eager : Bool) (sl : Slot) (k : Handle) : RM (Option Handle) := do
  let s ← get
  match ((s.memos eager).get sl).get? k with
  | some r => pure (some r)
  | none => if !fe.ovl.isEmpty then pure (s.getL (sl.sid eager) k) else pure none

@[inline] def putUM (fe : EnvV) (eager : Bool) (sl : Slot) (k v : Handle) : RM Unit := do
  freshH fe k
  modify fun s => s.putU fe eager sl k v

/-- Probe the defeq memo of tower `eager` at the ordered pair: the lasting entries first; on a miss, while an
overlay is in use and unless both keys' R bits are set (then a put would have made a lasting entry), the phase
entries of the current generation. -/
@[inline] def probeB (fe : EnvV) (eager : Bool) (a b : Handle) : RM (Option Bool) := do
  let s ← get
  match (s.memos eager).defeq.get? (a, b) with
  | some r => pure (some r)
  | none =>
    if !fe.ovl.isEmpty && !(s.store.resBit a && s.store.resBit b) then pure (s.getP eager (a, b)) else pure none

/-- Put into the defeq memo: `kr_fresh` at `a`; only if `a`'s bit is then set, `kr_fresh` at `b` (a
clear `a` leaves `b` unwalked, the machine's `pm_put`); then the policy `RState.putB` (both bits re-tested). -/
@[inline] def putBM (fe : EnvV) (eager : Bool) (a b : Handle) (r : Bool) : RM Unit := do
  freshH fe a
  if (← get).store.resBit a then
    freshH fe b
    modify fun s => s.putB fe eager a b r
  else
    modify fun s => s.putB fe eager a b r

@[inline] def memoU (fe : EnvV) (eager : Bool) (sl : Slot) (body : Nat → Handle → RM Handle) (d : Nat) (i : Handle) :
    RM Handle := do
  if sl.kept eager then
    match ← probeU fe eager sl i with
    | some r => pure r
    | none =>
      let r ← body d i
      putUM fe eager sl i r
      pure r
  else body d i

/-- **The defeq memo wrapper**, at the ordered pair, with the
machine's handle-identity test FIRST: `a == b`
answers `true` with no probe and no put (no reflexive pair is stored). Value-neutral: con-leche's
`defeqBody` answers `true` at `A == B`, and equal handles of a well-formed
store decode equal. -/
@[inline] def memoB (fe : EnvV) (eager : Bool) (body : Nat → Handle → Handle → RM Bool) (d : Nat) (a b : Handle) :
    RM Bool := do
  if a == b then pure true else
  match ← probeB fe eager a b with
  | some r => pure r
  | none =>
    let r ← body d a b
    putBM fe eager a b r
    pure r

@[inline] def whnfCoreLookupH (fe : EnvV) (eager cheap : Bool) (e : Handle) : RM (Option Handle) :=
  if cheap then pure none else probeU fe eager .whnfCore e

def storeChainFH (fe : EnvV) (eager cheap : Bool) (pend _pendC : List Handle) (v : Handle) :
    RM Unit :=
  if cheap || pend.isEmpty then pure () else pend.forM fun k => putUM fe eager .whnfCore k v

/-- Probe/put of the constant-type cache (key: the const node; policy: only an R=1 key, i.e. a
constant of the prefix, never an overlay one). -/
@[inline] def probeConstTy (k : Handle) : RM (Option Handle) := do pure ((← get).constTy.get? k)
@[inline] def putConstTy (k v : Handle) : RM Unit :=
  modify fun s => if s.store.resBit k then { s with constTy := s.constTy.put k v } else s
@[inline] def probeConstVal (k : Handle) : RM (Option Handle) := do pure ((← get).constVal.get? k)
@[inline] def putConstVal (k v : Handle) : RM Unit :=
  modify fun s => if s.store.resBit k then { s with constVal := s.constVal.put k v } else s
@[inline] def probeRuleBody (k : Handle × Handle × Handle) : RM (Option Handle) := do pure ((← get).ruleBody.get? k)
/-- Policy: only for a recursor declared in the TABLE (the prefix), never an overlay one. -/
@[inline] def putRuleBody (fe : EnvV) (k : Handle × Handle × Handle) (v : Handle) : RM Unit :=
  modify fun s => if fe.base.declared s.store k.1 then s.putRule k v else s

/-- The constant-type put with the refresh (`kr_fresh`, then the bit re-tested by `putConstTy`). -/
@[inline] def putConstTyF (fe : EnvV) (k v : Handle) : RM Unit := do
  freshH fe k
  putConstTy k v
/-- The constant-value put with the refresh. -/
@[inline] def putConstValF (fe : EnvV) (k v : Handle) : RM Unit := do
  freshH fe k
  putConstVal k v

/-- The level-instantiated type of the constant of const node `k`, through its cache: on a miss
`compute` (lookup + instantiation walk, M3a/M1) and the put with the refresh (`putConstTyF`). -/
@[inline] def constTyAtFH (fe : EnvV) (compute : Handle → RM Handle) (k : Handle) : RM Handle := do
  match ← probeConstTy k with
  | some i => pure i
  | none =>
    let i ← compute k
    putConstTyF fe k i
    pure i

/-- The level-instantiated value of the definition of const node `k`, through its cache (the put with
the refresh, `putConstValF`). -/
@[inline] def constValAtFH (fe : EnvV) (compute : Handle → RM Handle) (k : Handle) : RM Handle := do
  match ← probeConstVal k with
  | some i => pure i
  | none =>
    let i ← compute k
    putConstValF fe k i
    pure i

/-- The rule body of recursor `c` for constructor `j` at levels `us`, through its cache. -/
@[inline] def ruleBodyAtH (fe : EnvV) (compute : Handle × Handle × Handle → RM Handle)
    (k : Handle × Handle × Handle) : RM Handle := do
  match ← probeRuleBody k with
  | some i => pure i
  | none =>
    let i ← compute k
    putRuleBody fe k i
    pure i

/-- Intern a level node (a full store stops: `exhausted`). -/
@[inline] def internLH (v : NodeL) : RM Handle := do
  match (← get).store.intern (.l v) with
  | some (h, st') =>
    modify fun s => { s with store := st' }
    pure h
  | none => throw .exhausted

/-- `Level.combining` on the handles `a`, `b` of two simplified levels (`la` is `a`'s decode, the
recursion's index): `zero` on either side gives the other, two `succ`s give the `succ` of the
combination of their children, else a `max` node. -/
def combiningLH : Level → Handle → Handle → RM Handle
  | la, a, b => do
    let st := (← get).store
    match st.viewL? a, st.viewL? b with
    | some .zero, some _ => pure b
    | some _, some .zero => pure a
    | some (.succ x), some (.succ y) =>
      match la with
      | .succ la' => do
        let c ← combiningLH la' x y
        internLH (.succ c)
      | _ => throw .exhausted
    | some _, some _ => internLH (.max a b)
    | _, _ => throw .exhausted

mutual

/-- **`Level.simplify` on a handle, one call** (the machine's `lvl_simplify`): the memo `lsimp` at the
call's key first; on a miss the walk and the row. `l` is `u`'s decode (the recursion's index). -/
def simpCallLH (l : Level) (u : Handle) : RM Handle := do
  match (← get).lsimp.get? u with
  | some r => pure r
  | none =>
    let r ← simpWalkLH l u
    modify fun s => { s with lsimp := s.lsimp.put u r }
    pure r
termination_by 2 * sizeOf l + 1

/-- The walk under one call: a `succ` chain is peeled with no row of its own; a `max`/`imax` node
CALLS `simpCallLH` on each child and combines as `Level.simplify` does. -/
def simpWalkLH (l : Level) (u : Handle) : RM Handle := do
  match l, (← get).store.viewL? u with
  | .zero, some .zero => pure u
  | .param _, some (.param _) => pure u
  | .succ l', some (.succ c) => do
    let r ← simpWalkLH l' c
    internLH (.succ r)
  | .max la lb, some (.max a b) => do
    let sa ← simpCallLH la a
    let sb ← simpCallLH lb b
    combiningLH (Level.simplify la) sa sb
  | .imax la lb, some (.imax a b) => do
    let sa ← simpCallLH la a
    let sb ← simpCallLH lb b
    let ls := Level.simplify la
    if ls = .zero || ls = .succ .zero then pure sb
    else
      match Level.simplify lb with
      | .zero => pure sb
      | .succ _ => combiningLH ls sa sb
      | _ => internLH (.imax sa sb)
  | _, _ => throw .exhausted
termination_by 2 * sizeOf l

end

/-- `Level.simplify` of the level `u` denotes, as a handle (memo `lsimp`). Undecodable: `exhausted`. -/
def simplifyLH (u : Handle) : RM Handle := do
  match (← get).store.decodeL u with
  | some l => simpCallLH l u
  | none => throw .exhausted

/-- `Level.isNonZero` of the level `u` denotes (no memo). Undecodable: `exhausted`. -/
def isNonZeroLH (u : Handle) : RM Bool := do
  match (← get).store.decodeL u with
  | some l => pure (Level.isNonZero l)
  | none => throw .exhausted

/-- `Level.subst [p] [z]` on the level handle `u` (M3a's `substLW`: the `hasLP` cutoff, the nodes made
with `internL`), then `simplifyLH` of the result (one `lsimp` call at its handle). -/
def substSimpLH (p z u : Handle) : RM Handle := do
  match substLW (← get).store [p] [z] u with
  | some (h, st') =>
    modify fun s => { s with store := st' }
    simplifyLH h
  | none => throw .exhausted

mutual

/-- **`Level.leqCore fuel l r diff`** on the handles `l`, `r`: fuel 0 gives `none`; the two `zero`
short cuts; else `restLH`. -/
def leqCoreLH : Nat → Handle → Handle → Int → RM (Option Bool)
  | 0, _, _, _ => pure none
  | fuel + 1, l, r, diff => do
    let st := (← get).store
    match st.viewL? l, st.viewL? r with
    | some vl, some vr =>
      if vl = .zero ∧ diff ≥ 0 then pure (some true)
      else if vr = .zero ∧ diff < 0 then pure (some false)
      else restLH fuel l r vl vr diff
    | _, _ => throw .exhausted
termination_by fuel _ _ _ => (fuel, 0)

/-- `Level.rest`: the arms after the `zero` short cuts, in con-leche's order (`vl`, `vr` are the views
of `l`, `r`; names compare by handle, names being interned). -/
def restLH (fuel : Nat) (l r : Handle) (vl vr : NodeL) (diff : Int) : RM (Option Bool) :=
  match vl, vr with
  | .param a, .param x => pure (some (a == x && decide (diff ≥ 0)))
  | .param _, .zero => pure (some false)
  | .zero, .param _ => pure (some (decide (diff ≥ 0)))
  | .succ s, _ => leqCoreLH fuel s r (diff - 1)
  | _, .succ s => leqCoreLH fuel l s (diff + 1)
  | .max a b, _ => do
    match ← leqCoreLH fuel a r diff with
    | some true => leqCoreLH fuel b r diff
    | o => pure o
  | .param _, .max x y => do
    match ← leqCoreLH fuel l x diff with
    | some false => leqCoreLH fuel l y diff
    | o => pure o
  | .zero, .max x y => do
    match ← leqCoreLH fuel l x diff with
    | some false => leqCoreLH fuel l y diff
    | o => pure o
  | .imax a b, .imax x y =>
    if a == x && b == y && decide (diff ≥ 0) then pure (some true)
    else imaxRulesLH fuel l r vl vr diff
  | _, _ => imaxRulesLH fuel l r vl vr diff
termination_by (fuel, 3)

/-- `Level.imaxRules`: a parameter right child of an `imax` (left side first) splits by cases; a nested
`imax` / `max` right child is distributed: the new nodes interned in con-leche's construction order (the
`max` case simplified through `simplifyLH`, one `lsimp` call at the new `max` node). -/
def imaxRulesLH (fuel : Nat) (l r : Handle) (vl vr : NodeL) (diff : Int) : RM (Option Bool) := do
  let st := (← get).store
  let cl : Option NodeL := match vl with | .imax _ b => st.viewL? b | _ => none
  let cr : Option NodeL := match vr with | .imax _ k => st.viewL? k | _ => none
  match vl, cl, vr, cr with
  | .imax _ q, some (.param p), _, _ => byCasesLH fuel q p l r diff
  | _, _, .imax _ q, some (.param p) => byCasesLH fuel q p l r diff
  | .imax a b, some (.imax _ y), _, _ => do
    let t ← internLH (.imax a y)
    let m ← internLH (.max t b)
    leqCoreLH fuel m r diff
  | .imax a _, some (.max x y), _, _ => do
    let t₁ ← internLH (.imax a x)
    let t₂ ← internLH (.imax a y)
    let m ← internLH (.max t₁ t₂)
    let ms ← simplifyLH m
    leqCoreLH fuel ms r diff
  | _, _, .imax x c, some (.imax _ k) => do
    let t ← internLH (.imax x k)
    let m ← internLH (.max t c)
    leqCoreLH fuel l m diff
  | _, _, .imax x _, some (.max j k) => do
    let t₁ ← internLH (.imax x j)
    let t₂ ← internLH (.imax x k)
    let m ← internLH (.max t₁ t₂)
    let ms ← simplifyLH m
    leqCoreLH fuel l ms diff
  | _, _, _, _ => pure none
termination_by (fuel, 2)

/-- `Level.byCases` at the parameter node `q` (an `imax`'s right child) of name `p`: both sides with
`p := zero` (the `zero` node interned first), simplified; only on `some true` both sides with
`p := succ q`, simplified (the `succ q` node interned first). -/
def byCasesLH (fuel : Nat) (q p l r : Handle) (diff : Int) : RM (Option Bool) := do
  let z ← internLH .zero
  let l₀ ← substSimpLH p z l
  let r₀ ← substSimpLH p z r
  match ← leqCoreLH fuel l₀ r₀ diff with
  | some true =>
    let sq ← internLH (.succ q)
    let ls ← substSimpLH p sq l
    let rs ← substSimpLH p sq r
    leqCoreLH fuel ls rs diff
  | o => pure o
termination_by (fuel, 1)

end

/-! #### The split on a guarding parameter (`Level.pivot`, `Level.leqSplit` on handles) -/

/-- `Level.pivot` on a handle: the `param` node of a parameter in guard position (`l` is `u`'s decode, the recursion's
index). -/
def pivotLH (st : Store) : Bool → Level → Handle → Option Handle
  | _, .zero, _ => none
  | m, .param _, u => if m then some u else none
  | _, .succ l, u =>
    match st.viewL? u with
    | some (.succ c) => pivotLH st false l c
    | _ => none
  | m, .max la lb, u =>
    match st.viewL? u with
    | some (.max a b) => (pivotLH st m la a).or (pivotLH st m lb b)
    | _ => none
  | m, .imax la lb, u =>
    match st.viewL? u with
    | some (.imax a b) => (pivotLH st true lb b).or (pivotLH st m la a)
    | _ => none

/-- `Level.pivot false` of the level `u` denotes, as a `param` node (undecodable: none). -/
def pivotAtLH (st : Store) (u : Handle) : Option Handle :=
  match st.decodeL u with
  | some l => pivotLH st false l u
  | none => none

/-- **`Level.leqSplit fuel l r`** on the handles of two simplified levels: `leqCoreLH` first; on `some false` a
`param` node in guard position of `l`, or else of `r`; none: `some false` stands; else both sides with that parameter
`zero`, simplified, and only on `some true` both sides with it a successor, simplified. A budget that ran out
declines, so every answer is `some _`. -/
def leqSplitLH : Nat → Handle → Handle → RM (Option Bool)
  | fuel, l, r => do
    match ← leqCoreLH Level.defaultFuel l r 0 with
    | none => throw .decline
    | some true => pure (some true)
    | some false =>
      let st := (← get).store
      match (pivotAtLH st l).or (pivotAtLH st r) with
      | none => pure (some false)
      | some q =>
        match fuel with
        | 0 => throw .decline
        | fuel + 1 =>
          match st.viewL? q with
          | some (.param p) => do
            let z ← internLH .zero
            let l₀ ← substSimpLH p z l
            let r₀ ← substSimpLH p z r
            match ← leqSplitLH fuel l₀ r₀ with
            | some true =>
              let sq ← internLH (.succ q)
              let ls ← substSimpLH p sq l
              let rs ← substSimpLH p sq r
              leqSplitLH fuel ls rs
            | o => pure o
          | _ => throw .exhausted

/-- Level equivalence (con-leche `Level.isEquiv`): one handle compare first (equal handles denote equal
levels, L-HC; con-leche's `l == r`), then the memo `eqv`; on a miss both sides simplified ON HANDLES
(`simplifyLH`, each side ONCE), a handle compare of the results (con-leche's `simplify l = simplify r`),
then `leqSplitLH` both ways on the simplified handles (`l ≤ r` and `r ≤ l`); a verdict is kept. Every answer is
`some _`: a comparison without a verdict declines. -/
def isEquivLH (u v : Handle) : RM (Option Bool) := do
  if u == v then pure (some true) else
  match (← get).eqv.get? (u, v) with
  | some b => pure (some b)
  | none =>
    let u' ← simplifyLH u
    let v' ← simplifyLH v
    let r ← if u' == v' then pure (some true) else do
      match ← leqSplitLH Level.splitFuel u' v' with
      | some true => leqSplitLH Level.splitFuel v' u'
      | o => pure o
    match r with
    | some b =>
      modify fun s => s.putEqv (u, v) b
      pure (some b)
    | none => pure none

/-- **`Level.leq` on handles**: both sides simplified on handles (`lsimp` rows), then `leqSplitLH`; no memo of its
own. The machine's `lvl_leq`. Every answer is `some _`. -/
def leqLH (u v : Handle) : RM (Option Bool) := do
  let u' ← simplifyLH u
  let v' ← simplifyLH v
  leqSplitLH Level.splitFuel u' v'

/-- Pointwise `isEquivLH` (con-leche `isEquivListLM`). -/
def isEquivListLH : List Handle → List Handle → RM (Option Bool)
  | [], [] => pure (some true)
  | u :: us, v :: vs => do
    match ← isEquivLH u v with
    | none => pure none
    | some false => pure (some false)
    | some true => isEquivListLH us vs
  | _, _ => pure (some false)

/-- Probe/put of the bulk-instantiation memo (con-leche `instListM` :344; env-free). -/
@[inline] def probeInst (k : Handle × List Handle × Nat) : RM (Option Handle) := do pure ((← get).inst.get? k)
@[inline] def putInst (k : Handle × List Handle × Nat) (v : Handle) : RM Unit :=
  modify fun s => { s with inst := s.inst.put k v }

/-! ## The knot -/

structure KnotH where
  whnfCore : Bool → Nat → Handle → RM Handle
  whnf : Nat → Handle → RM Handle
  infer : Nat → Handle → RM Handle
  inferIO : Nat → Handle → RM Handle
  defeq : Nat → Handle → Handle → RM Bool
  /-- the eager tower's comparison (con-leche `defeqE`) -/
  defeqE : Nat → Handle → Handle → RM Bool

/-- The io-grade view (con-leche `CoreFns.ioView`): the full-grade slot is the io slot. -/
@[inline] def KnotH.ioView (k : KnotH) : KnotH := { k with infer := k.inferIO }

/-- Every slot stops (fuel exhausted, con-leche's level `0`). -/
def KnotH.exhausted : KnotH where
  whnfCore := fun _ _ _ => throw .exhausted
  whnf := fun _ _ => throw .exhausted
  infer := fun _ _ => throw .exhausted
  inferIO := fun _ _ => throw .exhausted
  defeq := fun _ _ _ => throw .exhausted
  defeqE := fun _ _ _ => throw .exhausted

structure Bodies where
  whnfCore : Bool → KnotH → Bool → Nat → Handle → RM Handle
  whnf : Bool → KnotH → Nat → Handle → RM Handle
  infer : Bool → KnotH → Nat → Handle → RM Handle
  inferIO : Bool → KnotH → Nat → Handle → RM Handle
  defeq : Bool → KnotH → Nat → Handle → Handle → RM Bool
  /-- `infer` of a term (first handle) with a wanted type (second handle), a handle and a flag: `false`, the handle is the term's
  type; `true`, it is the wanted type and the term's type is definitionally equal to it. Outside the knot: no slot of `KnotH`,
  no memo. Default: `infer`, flag `false`. -/
  inferW : Bool → KnotH → Nat → Handle → Handle → RM (Handle × Bool) := fun eager k d h _ => do
    let r ← infer eager k d h
    pure (r, false)

def knotH (fe : EnvV) (B : Bodies) : Nat → Bool → KnotH
  | 0, _ => KnotH.exhausted
  | f + 1, eager =>
    { whnfCore := fun c d i => B.whnfCore eager (knotH fe B f eager) c d i
      whnf := fun d i => do
        if (← get).store.isWhnfEasy i then pure i
        else memoU fe eager .whnf (fun d i => B.whnf eager (knotH fe B f eager) d i) d i
      infer := fun d i => memoU fe eager .infer (fun d i => B.infer eager (knotH fe B f eager) d i) d i
      inferIO := fun d i =>
        memoU fe eager .inferIO (fun d i => B.inferIO eager (knotH fe B f eager) d i) d i
      defeq := fun d a b => memoB fe eager (fun d a b => B.defeq eager (knotH fe B f eager) d a b) d a b
      defeqE := fun d a b => memoB fe true (fun d a b => B.defeq true (knotH fe B f true) d a b) d a b }

/-- The knot's level at the checker's entry (con-leche `checkFuel`, 2^62). The machine code has no
fuel: its stack limit exits with `cl_exhausted`. -/
def knotFuel : Nat := 4611686018427387904

end ConLecheX86.Model
