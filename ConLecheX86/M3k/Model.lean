-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3k.Iface
public import ConLecheX86.M3k.Stop
public import ConLecheX86.M3k.RuleSpare
public import ConLecheX86.M3k.FormSets
public import ConLecheX86.M3a.LevelInst
public import ConLecheX86.M4a.ResWalk
public import ConLecheX86.Level.Core
public import ConLecheX86.Level.Form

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
  /-- the type a term was accepted at as an argument, by a comparison with its own type (the plain tower alone) -/
  want : MemoV Handle Handle := {}
  /-- the lasting answer of one way of the pairs' table: the set, whether it is the older way, the key -/
  ways : MemoV ((Nat × Bool) × (Handle × Handle)) Bool := {}
  /-- the lasting pairs that stand in the second home of the pairs' table, whatever its number -/
  defeq2 : MemoV (Handle × Handle) Bool := {}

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

/-- The multiplier that fits an instruction's immediate: the 32-bit constant `0x9E3779B1`, sign-extended to 64 bits. -/
def hcK32 : Nat := 0xFFFFFFFF9E3779B1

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

/-- T7's set of the ordered key `(a, b)`: bits 32 and up of its product with `hcK32`, as many as the sets need. -/
def pairSet (s : Nat) (k : Handle × Handle) : Nat := hcK32 * (k.1 + 2 ^ 32 * k.2) % 2 ^ 64 / 2 ^ 32 % 2 ^ s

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
  want : Option Handle := none
  seen : Nat := 0
deriving Inhabited, Repr

/-- One way of a PAIR set: the ordered key, the tower, the verdict, and the number of the table's present stretch at the put (`RState.pnum`):
`gen = 0` is a LASTING entry (both keys resolve in the installed environment), `gen = num + 1` a PHASE entry, valid
only while the number is `num`. The machine's value word: byte 0 is `r`, byte 1 the tower, plus 2
for a phase entry, bits 32 to 63 the number `num`. -/
structure Way where
  key : Handle × Handle
  eager : Bool
  r : Bool
  gen : Nat
  num : Nat
deriving DecidableEq, Repr

/-- **The mark's key**, all ones in the machine's word: no node starts there. A set whose older way is a mark has pairs in the second home. -/
def markKey : Handle × Handle := (4294967295, 4294967295)

/-- The mark that takes the place of a way put at the number `num`; with the number 0, which no stretch has, the next write shifts it out. -/
def Way.mark (num : Nat) : Way := ⟨markKey, false, false, 0, num⟩

/-- A key of the second home: the pair and the tag (the tower, plus 2 for a phase entry). -/
abbrev PairKey := (Handle × Handle) × Nat

/-- The tag of an entry. -/
def pairTag (eager phase : Bool) : Nat := eager.toNat + if phase then 2 else 0

def pairRoom : Nat := 0

/-- A way's answer at key `k` in tower `eager` for an entry of generation `gen` (0: the lasting entries; the machine
compares the key word, the tower byte and, for a phase entry, the generation). -/
@[inline] def Way.atG? (o : Option Way) (eager : Bool) (gen : Nat) (k : Handle × Handle) : Option Bool :=
  o.bind fun w => if w.key == k && w.eager == eager && w.gen == gen then some w.r else none

/-- A way's LASTING answer at key `k` in tower `eager`; the mark's key is no pair's. -/
@[inline] def Way.at? (o : Option Way) (eager : Bool) (k : Handle × Handle) : Option Bool :=
  if k = markKey then none else Way.atG? o eager 0 k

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

/-- **One state of a head reduction met before** (con-leche keeps none): the term whose head is the constant's node `c` over the arguments `args`, and the term `e`
that was reduced to it. The machine's record: the words of `c`, of `e` and of the arguments, 0 behind them. -/
structure AskSlot where
  c : Handle
  e : Handle
  args : List Handle
deriving DecidableEq, Repr

/-- **One kept answer about a recursor** (con-leche keeps none), by the recursor's node `r`, a constant at its levels. `rule r c b nf na`: a major whose head is the
constructor of the name `c` over `na` arguments fires the rule with the body `b` and `nf` fields. `short r`: the type of `r` has the binders that iota asks for, and the
major is made ready by its head normal form alone. -/
inductive RkSlot where
  | rule (r c b nf na : Nat)
  | short (r : Nat)
deriving DecidableEq, Repr

/-- **The single words of the state block that last from one call to the next** and stand in no table. No answer depends on them: they choose the way a body is
computed and which questions are asked first. -/
structure HmWords where
  /-- nests of binders begun deep, and lets, whose body is being inferred (`S_DEEP_OPEN`) -/
  deepOpen : BitVec 64 := 0
  deepSeen : BitVec 64 := 0
  mqPlace : BitVec 32 := 0
  mqGate : BitVec 64 := 0
  /-- how many nodes the next looks at a question may visit (`S_MQ_CRED`) -/
  mqCred : BitVec 64 := 0
  /-- 1 while a head form is being made: none other is made below it (`S_HEAD_ON`) -/
  headOn : BitVec 64 := 0
  /-- how many sums more are asked one by one (`S_SUM_OFF`) -/
  sumOff : BitVec 64 := 0
deriving Inhabited, DecidableEq, Repr

/-- **What the head machine and the comparison of two fields read of the state block besides the kept tables**: `counts`, the words of the table that
says how often a constant's value was entered as the file has it; `mask`, the kept field's masks (`MaskWordOK`); `ask`, the states met before by their places
(`AskSlotOK`), a place without an entry being empty; `rk`, the kept answers about recursors by their places (`RkSlotOK`); `room`, the free bytes of the explicit stack; and the
single words `w` and the table `hot` of the heads that come back. No answer depends on `counts`, `room` or `hot`: they choose the way a head is computed. -/
structure HmSt where
  counts : List (BitVec 64) := []
  mask : List (BitVec 64) := []
  ask : Std.HashMap Nat AskSlot := {}
  room : Nat := 0
  rk : Std.HashMap Nat RkSlot := {}
  /-- the single words -/
  w : HmWords := {}
  /-- the table of the heads that come back, a word of 64 bits at each place: 32 bits made of the question (low), how often it was met, or the application whose head
  form is kept (high) -/
  hot : List (BitVec 64) := []
deriving Inhabited

/-- The state's words of the head machine at the checker's entry: a table of 8,192 zero words, the masks' table of 32,768 zero words, no state met before,
no kept answer about a recursor, no head met, and `room` free bytes. -/
def HmSt.entry (room : Nat) : HmSt := { counts := List.replicate 8192 0#64, mask := List.replicate 32768 0#64, ask := {}, room := room, hot := List.replicate 4096 0#64 }

/-- The state's words behind a flush: the masks' table, the states met before, the kept answers about recursors and the heads that come back are empty,
for their words name nodes that the flush renames. -/
def HmSt.flush (h : HmSt) : HmSt := { h with mask := List.replicate 32768 0#64, ask := {}, rk := {}, hot := List.replicate 4096 0#64 }

/-- The type of the variable at a node; `none` at every other node, and at 0. -/
def Store.varTy (st : Store) (v : Handle) : Option Handle :=
  match st.viewE? v with
  | some (.fvar _ t) => some t
  | _ => none

/-- How many places of `l` below `d` hold a variable of the type `T`. -/
def nameCount (st : Store) (l : List Handle) (d : Nat) (T : Handle) : Nat := (l.take d).countP fun v => decide (st.varTy v = some T)

/-- The least number of a name. -/
def nameBase : Nat := 2 ^ 30

structure RState where
  store : Store
  /-- T1: plain infer (node word 2, low half) -/
  t1 : Memo Handle Handle := {}
  /-- T2: plain whnfCore, full mode (node word 2, high half) -/
  t2 : Memo Handle Handle := {}
  /-- T3-T5: the keys with an X-record and their four slots (XMAP + X-records) -/
  xrec : Std.HashMap Handle XRec := {}
  xrec2 : FormSets.Sets := {}
  x2Off : Bool := false
  /-- T7: the PAIR sets (set index ↦ way 0, way 1) -/
  pair : Std.HashMap Nat (Option Way × Option Way) := {}
  /-- T8: const node `const n us` ↦ the stored type of `n` at `us` (the const node's word 3, low) -/
  constTy : Memo Handle Handle := {}
  /-- T9: const node `const n us` ↦ the stored value of the definition `n` at `us` (word 3, high) -/
  constVal : Memo Handle Handle := {}
  /-- T10: the rule-body cells (cell ↦ key (recursor, constructor, level list), body) -/
  ruleC : Std.HashMap Nat ((Handle × Handle × Handle) × Handle) := {}
  spareC : RuleSpare.Places := {}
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
  /-- the rises of the pairs' number beside the generation's: one at every record, one where the second home is full (`S_PAIR_NUM` is `lgen + pup`) -/
  pup : Nat := 0
  /-- the second home of the pairs' table: the pairs of the present stretch that their sets have no way for -/
  pair2 : Std.HashMap PairKey Bool := {}
  pair2At : Nat := 0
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
  opened : List Handle := []
  /-- beside `opened`, place by place: the least node among the variables of the entry's nest from the nest's first to this one. No answer depends on it: the
  closing walk passes a part by that is older than all of them. -/
  lows : List Nat := []
  /-- whether an opening asks that no binder above its depth is open (`withOpen`). No run comes there with one, so no answer depends on it. -/
  strict : Bool := true

/-- The model's monad. -/
abbrev RM := StateT RState (Except Stop)

namespace RState

/-- The state at the checker's entry: the store, empty tables, the sizes from the input length, the head machine's words
(zero counts, an explicit stack of the full map's 2 GiB). -/
def init (st : Store) (inLen : Nat) : RState :=
  { store := st, sideLog := sideLogOf inLen, xLog := xLogOf inLen, pairLog := pairLogOf inLen,
    localLog := localLogOf inLen, hm := HmSt.entry 2147483648 }

def xGet (s : RState) (k : Handle) (p : XRec → Option Handle) : Option Handle := (s.xrec[k]?.bind p).or ((FormSets.look s.xrec2 k).bind fun v => p { whnfP := some v })

def getU (s : RState) : Bool → Slot → Handle → Option Handle
  | false, .whnfCore, k => s.t2.get? k
  | false, .infer, k => s.t1.get? k
  | false, .whnf, k => s.xGet k (·.whnfP)
  | false, .inferIO, k => s.xGet k (·.inferIOP)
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

def xRoom (s : RState) : Prop := s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim

instance (s : RState) : Decidable s.xRoom := inferInstanceAs (Decidable (_ ∧ _))

def xPut2 (s : RState) (k : Handle) (f : XRec → XRec) : RState :=
  match (f {}).whnfP with
  | some v => if s.x2Off = true then s else { s with xrec2 := FormSets.put s.xrec2 k v }
  | none => s

def xPutW (s : RState) (q : Bool) (k : Handle) (f : XRec → XRec) : RState :=
  match s.xrec[k]? with
  | some x => { s with xrec := s.xrec.insert k (f x) }
  | none => if s.xRoom then { s with xrec := s.xrec.insert k (f {}) } else if q then s.xPut2 k f else s

def asked (s : RState) : RState := { s with hm := { s.hm with w := { s.hm.w with deepSeen := s.hm.w.deepSeen + 1#64 } } }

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

/-- **The defeq probe** of tower `eager` at the ordered key in the key's set (way 0, then way 1): the lasting entries. -/
def getB (s : RState) (eager : Bool) (k : Handle × Handle) : Option Bool :=
  match s.pair[pairSet s.pairLog k]? with
  | some (w₀, w₁) => (Way.at? w₀ eager k).or (Way.at? w₁ eager k)
  | none => none

/-- The lasting answer of one way of the set `i`: the older one where `old`. -/
def wayAt (s : RState) (eager : Bool) (i : Nat) (old : Bool) (k : Handle × Handle) : Option Bool :=
  match s.pair[i]? with
  | some (w₀, w₁) => Way.at? (if old then w₁ else w₀) eager k
  | none => none

/-- **The number of the pairs' present stretch** (`S_PAIR_NUM`): every step of the generation raises it, and so does every record. -/
@[inline] def pnum (s : RState) : Nat := s.lgen + s.pup

def second (s : RState) : Std.HashMap PairKey Bool := if s.pair2At = s.pnum then s.pair2 else ∅

/-- The key's set has a mark: pairs of the set stand in the second home. -/
def marked (s : RState) (k : Handle × Handle) : Bool :=
  match s.pair[pairSet s.pairLog k]? with
  | some (_, some w) => w.key == markKey
  | _ => false

/-- **The look into the second home**, where the key's set has a mark. -/
def getF (s : RState) (eager phase : Bool) (k : Handle × Handle) : Option Bool :=
  if s.marked k then s.second[(k, pairTag eager phase)]? else none

/-- The phase entries of the present number in the key's set (way 0, then way 1). -/
def getPS (s : RState) (eager : Bool) (k : Handle × Handle) : Option Bool :=
  match s.pair[pairSet s.pairLog k]? with
  | some (w₀, w₁) => (Way.atG? w₀ eager (s.pnum + 1) k).or (Way.atG? w₁ eager (s.pnum + 1) k)
  | none => none

/-- **The phase probe** of the pair table: the entries put at the present number (the key's set, then the second home). It is not
part of `memos`, for the reason `getL` gives: such an entry's keys need not resolve in the installed environment. -/
def getP (s : RState) (eager : Bool) (k : Handle × Handle) : Option Bool := (s.getPS eager k).or (s.getF eager true k)

/-- **The put into the second home**, which has room: the present number stays. -/
def put2 (s : RState) (k : PairKey) (r : Bool) : RState :=
  { s with pair2 := s.second.insert k r, pair2At := s.pnum }

/-- **The older way is put aside**: its pair goes to the second home; a mark has none. -/
def aside (s : RState) (w : Way) : RState :=
  if w.key == markKey then s else s.put2 (w.key, pairTag w.eager (w.gen != 0)) w.r

/-- **The write into a set whose older way is of the present stretch** (`pm_over`), where the second home has room for two: that way's pair and the new one go to the second
home, and the set's older way is the mark. -/
def putOver (s : RState) (i : Nat) (w₀ : Option Way) (w : Way) (k : PairKey) (r : Bool) : RState :=
  let s' := (s.aside w).put2 k r
  { s' with pair := s'.pair.insert i (w₀, some (Way.mark s'.pnum)) }

/-- **The same write where the second home has no room for two** (`pm_over__tight`): nothing is thrown out of the second home. Where the older way is the mark, the new way
takes the place of way 0 and the mark stays, with the number 0: the set's newest pairs stand behind it in the second home, and the next write shifts it out. Else way 0 shifts to
way 1, the new way is way 0. -/
def putTight (s : RState) (i : Nat) (w₀ : Option Way) (w new : Way) : RState :=
  { s with pair := s.pair.insert i (some new, if w.key == markKey then some (Way.mark 0) else w₀) }

/-- The second home has no room for two more pairs. -/
def tight (s : RState) : Bool := decide (pairRoom < s.second.size + 2)

/-- **The pair table's write** (no guard). An older way of an earlier stretch is thrown out: way 0 shifts to way 1, the new way is
way 0. An older way of the present stretch goes to the second home, and so does the new pair, while there is room. -/
def putWay (s : RState) (eager phase : Bool) (k : Handle × Handle) (r : Bool) : RState :=
  let i := pairSet s.pairLog k
  let new : Way := ⟨k, eager, r, if phase then s.pnum + 1 else 0, s.pnum⟩
  match s.pair[i]? with
  | some (w₀, some w₁) =>
    if w₁.num = s.pnum then
      if s.tight then s.putTight i w₀ w₁ new else s.putOver i w₀ w₁ (k, pairTag eager phase) r
    else { s with pair := s.pair.insert i (some new, w₀) }
  | some (w₀, none) => { s with pair := s.pair.insert i (some new, w₀) }
  | none => { s with pair := s.pair.insert i (some new, none) }

/-- The pairs' table whole: the sets, the number's own count, the second home and its number. -/
def pairTab (s : RState) : Std.HashMap Nat (Option Way × Option Way) × Nat × Std.HashMap PairKey Bool × Nat := (s.pair, s.pup, s.pair2, s.pair2At)

/-- **The defeq write** (no guard): a lasting entry. -/
def putBRaw (s : RState) (eager : Bool) (k : Handle × Handle) (r : Bool) : RState :=
  s.putWay eager false k r

/-- **The phase write** (no guard): an entry of the present stretch. -/
def putPRaw (s : RState) (eager : Bool) (k : Handle × Handle) (r : Bool) : RState :=
  s.putWay eager true k r

/-- **A record is over**: the number goes up by one, the second home is empty. -/
def riseP (s : RState) : RState := { s with pup := s.pup + 1, pair2 := ∅ }

def putLRaw (s : RState) (sid : Nat) (k v : Handle) : RState :=
  let i := locSet s.localLog k sid s.lgen
  let w₀ := match s.loc[i]? with | some (w, _) => w | none => none
  { s with loc := s.loc.insert i (some ⟨k, sid, v, s.lgen⟩, w₀) }

/-- **The write of an accepted type**: record slot 6 of the key. -/
def putWRaw (s : RState) (k W : Handle) : RState := s.xPut k fun x => { x with want := some W }

/-- The type that the term `k` was accepted at as an argument, by a comparison with its own type (record slot 6). -/
def getW (s : RState) (k : Handle) : Option Handle := s.xGet k (·.want)

/-- **The memo set of a tower**: the views of the tables at flag `eager`. -/
def memos (s : RState) (eager : Bool) : MemoSet where
  whnfCore := ⟨s.getU eager .whnfCore⟩
  whnfCoreCheap := ⟨s.getU eager .whnfCoreCheap⟩
  whnf := ⟨s.getU eager .whnf⟩
  infer := ⟨s.getU eager .infer⟩
  inferIO := ⟨s.getU eager .inferIO⟩
  defeq := ⟨s.getB eager⟩
  want := ⟨fun k => if eager then none else s.getW k⟩
  ways := ⟨fun p => s.wayAt eager p.1.1 p.1.2 p.2⟩
  defeq2 := ⟨fun k => s.pair2[(k, pairTag eager false)]?⟩

/-- The plain tower's memo set. -/
@[inline] def plain (s : RState) : MemoSet := s.memos false
/-- The eager tower's memo set. -/
@[inline] def eagerM (s : RState) : MemoSet := s.memos true

def spareGet (s : RState) (k : Handle × Handle × Handle) : Option Handle := RuleSpare.find s.spareC k 16 (RuleSpare.start (ruleSlot s.sideLog k))

def ruleBody (s : RState) : MemoV (Handle × Handle × Handle) Handle :=
  ⟨fun k => match s.ruleC[ruleSlot s.sideLog k]? with
    | some (k', b) => if k' == k then some b else s.spareGet k
    | none => s.spareGet k⟩

def RuleHas (s : RState) (k : Handle × Handle × Handle) (v : Handle) : Prop := (∃ i : Nat, s.ruleC[i]? = some (k, v)) ∨ ∃ i : Nat, s.spareC[i]? = some (k, v)

theorem no_rule {s : RState} {k : Handle × Handle × Handle} {v : Handle} (h : s.ruleC = ∅) (h' : s.spareC = ∅) : ¬ s.RuleHas k v := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · rw [h, Std.HashMap.getElem?_empty] at hi; cases hi
  · rw [h', Std.HashMap.getElem?_empty] at hi; cases hi

def sleep (s : RState) : RState := { s with xrec2 := {}, x2Off := true }

def dropRule (s : RState) (i : Nat) (k : Handle × Handle × Handle) : RState :=
  match s.ruleC[i]? with
  | some (k₀, v₀) =>
    if k₀ = k then s else
    match RuleSpare.keep s.spareC k₀ v₀ 16 (RuleSpare.start i) with
    | some t => { s with spareC := t }
    | none => s.sleep
  | none => s

def putRule (s : RState) (k : Handle × Handle × Handle) (v : Handle) : RState :=
  { s.dropRule (ruleSlot s.sideLog k) k with ruleC := s.ruleC.insert (ruleSlot s.sideLog k) (k, v) }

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

/-- Probe the defeq memo of tower `eager` at the ordered pair: the lasting entries first, in the key's set and, where that has a mark, in the second home; on a miss, while an
overlay is in use and unless both keys' R bits are set (then a put would have made a lasting entry), the phase
entries of the present number. -/
@[inline] def probeB (fe : EnvV) (eager : Bool) (a b : Handle) : RM (Option Bool) := do
  let s ← get
  match ((s.memos eager).defeq.get? (a, b)).or (s.getF eager false (a, b)) with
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

def quietAt (fe : EnvV) (c : BitVec 64) (k : Handle) (s : RState) : Bool := c == s.hm.w.deepSeen && fe.ovl.isEmpty && s.store.lbr k == 0

@[inline] def putWM (fe : EnvV) (eager : Bool) (c : BitVec 64) (k v : Handle) : RM Unit := do
  let s ← get
  if eager || !s.store.resBit k then putUM fe eager .whnf k v
  else modify fun s => s.xPutW (quietAt fe c k s) k fun x => { x with whnfP := some v }

@[inline] def memoW (fe : EnvV) (eager : Bool) (body : Nat → Handle → RM Handle) (d : Nat) (i : Handle) : RM Handle := do
  match ← probeU fe eager .whnf i with
  | some r => pure r
  | none =>
    let s ← get
    let r ← body d i
    putWM fe eager s.hm.w.deepSeen i r
    pure r

@[inline] def memoB (fe : EnvV) (eager : Bool) (body : Nat → Handle → Handle → RM Bool) (d : Nat) (a b : Handle) :
    RM Bool := do
  if a == b then pure true else
  match ← probeB fe eager a b with
  | some r => pure r
  | none =>
    let s ← get
    let r ← body d a b
    if s.store.resBit a && s.store.resBit b && s.hm.w.mqPlace == -1 then modify fun s => s.putBRaw eager (a, b) r
    else putBM fe eager a b r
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

/-- A constant's type where one is kept: the value 1 is a mark, no node. -/
@[inline] def probeConstTyAt (k : Handle) : RM (Option Handle) := do pure (((← get).constTy.get? k).filter fun i => decide (1 < i))

/-- The first question about a constant's type: nothing is kept, no mark stands, the key's R bit is set, no overlay. -/
@[inline] def constTyFirst (fe : EnvV) (k : Handle) : RM Bool := do
  let s ← get
  pure (s.store.resBit k && fe.ovl.isEmpty && (s.constTy.get? k).isNone)

/-- The mark 'asked once'. -/
@[inline] def markConstTy (k : Handle) : RM Unit := modify fun s => { s with constTy := s.constTy.put k 1 }

/-- The level-instantiated type of the constant of const node `k`, through its cache: on a miss
`compute` (lookup + instantiation walk, M3a/M1) and the put with the refresh (`putConstTyF`). -/
@[inline] def constTyAtFH (fe : EnvV) (compute : Handle → RM Handle) (k : Handle) : RM Handle := do
  match ← probeConstTyAt k with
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

/-- `Level.form` of the levels two handles denote (`lvl_flat`, then `lvl_nf`): `0` for no form (an undecodable handle has none). -/
def formAtLH (st : Store) (u v : Handle) : Nat :=
  match st.decodeL u, st.decodeL v with
  | some l, some r => Level.form l r
  | _, _ => 0

def isEquivLH (u v : Handle) : RM (Option Bool) := do
  if u == v then pure (some true) else
  match (← get).eqv.get? (u, v) with
  | some b => pure (some b)
  | none =>
    let u' ← simplifyLH u
    let v' ← simplifyLH v
    let r ← if u' == v' then pure (some true) else do
      let c := formAtLH (← get).store u' v'
      if c ≠ 0 then pure (some (c == 7)) else
      match ← leqSplitLH Level.splitFuel u' v' with
      | some true => leqSplitLH Level.splitFuel v' u'
      | o => pure o
    match r with
    | some b =>
      modify fun s => s.putEqv (u, v) b
      pure (some b)
    | none => pure none

/-- **`Level.leq` on handles**: both sides simplified on handles (`lsimp` rows), then their normal form (its bit 0), and
where there is none `leqSplitLH`; no memo of its own. The machine's `lvl_leq`. Every answer is `some _`. -/
def leqLH (u v : Handle) : RM (Option Bool) := do
  let u' ← simplifyLH u
  let v' ← simplifyLH v
  let c := formAtLH (← get).store u' v'
  if c ≠ 0 then pure (some (c % 2 == 1)) else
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

/-- Probe/put of the bulk-instantiation memo. -/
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
        else memoW fe eager (fun d i => B.whnf eager (knotH fe B f eager) d i) d i
      infer := fun d i => memoU fe eager .infer (fun d i => B.infer eager (knotH fe B f eager) d i) d i
      inferIO := fun d i =>
        memoU fe eager .inferIO (fun d i => B.inferIO eager (knotH fe B f eager) d i) d i
      defeq := fun d a b => memoB fe eager (fun d a b => B.defeq eager (knotH fe B f eager) d a b) d a b
      defeqE := fun d a b => memoB fe true (fun d a b => B.defeq true (knotH fe B f true) d a b) d a b }

/-- The knot's level at the checker's entry (con-leche `checkFuel`, 2^62). The machine code has no
fuel: its stack limit exits with `cl_exhausted`. -/
def knotFuel : Nat := 4611686018427387904

end ConLecheX86.Model
