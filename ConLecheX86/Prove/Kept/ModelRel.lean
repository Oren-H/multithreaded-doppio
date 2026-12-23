import ConLecheX86.M3k.Model
import ConLecheX86.Prove.Kept.XView
import ConLecheX86.Prove.Kept.PairView
import ConLecheX86.Prove.Kept.T12View

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept

/-- An expression node of the store. -/
def IsE (st : Store) (h : Nat) : Prop := ∃ n, st.node? h = some (.e n)

/-! ## T1 / T2 -/

structure T12Rel (s : RState) (ws : List (BitVec 64)) : Prop where
  t1 : ∀ h, IsE s.store h → s.t1.get? h = dec32 (lo32 (ws.getD (h + 2) 0#64))
  t2 : ∀ h, IsE s.store h → s.t2.get? h = dec32 (hi32 (ws.getD (h + 2) 0#64))
  t1dom : ∀ h, (s.t1.get? h).isSome → IsE s.store h
  t2dom : ∀ h, (s.t2.get? h).isSome → IsE s.store h

/-! ## T3-T5: the X-map and its records -/

def slotOfF : Nat → Slot
  | 0 => .whnf
  | 1 => .inferIO
  | 2 => .whnfCore
  | 3 => .infer
  | _ => .whnfCoreCheap

namespace XImg

/-- Record `x` of the image as the model's X-record (slot 0 plain whnf, 1 plain inferIO, 2 eager whnfCore,
3 eager whnf, 4 eager infer, 5 eager inferIO; `0` = none; slot 7,
XR_SLOT_SEEN, the mark as its raw word). -/
def recOf (t : XImg) (x : Nat) : XRec where
  whnfP := dec32 (t.recAt x 0)
  inferIOP := dec32 (t.recAt x 1)
  whnfCoreE := dec32 (t.recAt x 2)
  whnfE := dec32 (t.recAt x 3)
  inferE := dec32 (t.recAt x 4)
  inferIOE := dec32 (t.recAt x 5)
  seen := t.recAt x 7

end XImg

/-- **The X-records of the model are the records the machine's probe finds.** -/
structure XRel (s : RState) (t : XImg) : Prop where
  ok : XOK t
  inv : XInv t
  lg : t.lg = s.xLog
  limit : t.limit = 2 ^ s.xLog / 2
  top : t.top = t.count + 1
  rlim : t.rlim = s.xRecLim
  size : s.xrec.size = t.count
  map : ∀ h, h < 2 ^ 32 → s.xrec[h]? = (t.find h).map fun i => t.recOf (hi32 (t.slot i))
  big : ∀ h, 2 ^ 32 ≤ h → s.xrec[h]? = none

/-! ## T7: the PAIR -/

namespace PairImg

/-- A way of the machine (key qword, value qword) as the model's way: `none` for key `0`. -/
def wayOf (kw vw : BitVec 64) : Option Way :=
  if kw = 0#64 then none
  else some ⟨(lo32 kw, hi32 kw), decide (X86WP.Heap.fld vw.toNat 8 1 = 1), decide (X86WP.Heap.fld vw.toNat 0 8 = 1),
    if X86WP.Heap.fld vw.toNat 9 1 = 0 then 0 else hi32 vw + 1⟩

/-- Set `j` of the machine as the model's set: `none` when both ways are empty. -/
def decSet (p : PairImg) (j : Nat) : Option (Option Way × Option Way) :=
  if p.word (4 * j) = 0#64 ∧ p.word (4 * j + 2) = 0#64 then none
  else some (wayOf (p.word (4 * j)) (p.word (4 * j + 1)), wayOf (p.word (4 * j + 2)) (p.word (4 * j + 3)))

end PairImg

/-- **The PAIR of the model is the decoded PAIR of the machine.** `vals`: a way with a key holds a value byte
`0` or `1`, a tower byte below 4 (`0` or `1` for a lasting entry, `2` or `3` for a phase entry, whose upper half is
its generation) and zero in bytes 2 and 3. -/
structure PairRel (s : RState) (p : PairImg) : Prop where
  ok : PairOK p
  lg : p.lg = s.pairLog
  sets : ∀ j, j < p.n → s.pair[j]? = p.decSet j
  big : ∀ j, p.n ≤ j → s.pair[j]? = none
  vals : ∀ o, o < 2 * p.n → p.word (2 * o) ≠ 0#64 →
    (X86WP.Heap.fld (p.word (2 * o + 1)).toNat 0 8 = 0 ∨ X86WP.Heap.fld (p.word (2 * o + 1)).toNat 0 8 = 1) ∧
      X86WP.Heap.fld (p.word (2 * o + 1)).toNat 8 8 ≤ 3 ∧ X86WP.Heap.fld (p.word (2 * o + 1)).toNat 16 16 = 0

/-- `pm_get`'s answer as the model's: `0` none, `1` false, `2` true. -/
def bdec (v : Nat) : Option Bool := if v = 0 then none else some (decide (v = 2))

/-! ## All of them -/

structure KRel (s : RState) (ws : List (BitVec 64)) (t : XImg) (p : PairImg) : Prop where
  t12 : T12Rel s ws
  x : XRel s t
  pair : PairRel s p

theorem dec32_def (v : Nat) : dec32 v = if v = 0 then none else some v := rfl
theorem bdec_def (v : Nat) : bdec v = if v = 0 then none else some (decide (v = 2)) := rfl
theorem IsE_def (st : Store) (h : Nat) : IsE st h ↔ ∃ n, st.node? h = some (.e n) := Iff.rfl

theorem slotOfF_0 : slotOfF 0 = .whnf := rfl
theorem slotOfF_1 : slotOfF 1 = .inferIO := rfl
theorem slotOfF_2 : slotOfF 2 = .whnfCore := rfl
theorem slotOfF_3 : slotOfF 3 = .infer := rfl

theorem XImg.recOf_whnfP (t : XImg) (x : Nat) : (t.recOf x).whnfP = dec32 (t.recAt x 0) := rfl
theorem XImg.recOf_inferIOP (t : XImg) (x : Nat) : (t.recOf x).inferIOP = dec32 (t.recAt x 1) := rfl
theorem XImg.recOf_whnfCoreE (t : XImg) (x : Nat) : (t.recOf x).whnfCoreE = dec32 (t.recAt x 2) := rfl
theorem XImg.recOf_whnfE (t : XImg) (x : Nat) : (t.recOf x).whnfE = dec32 (t.recAt x 3) := rfl

theorem PairImg.wayOf_def (kw vw : BitVec 64) : PairImg.wayOf kw vw =
    if kw = 0#64 then none
    else some ⟨(lo32 kw, hi32 kw), decide (X86WP.Heap.fld vw.toNat 8 1 = 1), decide (X86WP.Heap.fld vw.toNat 0 8 = 1),
      if X86WP.Heap.fld vw.toNat 9 1 = 0 then 0 else hi32 vw + 1⟩ :=
  rfl
theorem PairImg.decSet_def (p : PairImg) (j : Nat) : p.decSet j =
    if p.word (4 * j) = 0#64 ∧ p.word (4 * j + 2) = 0#64 then none
    else some (PairImg.wayOf (p.word (4 * j)) (p.word (4 * j + 1)),
      PairImg.wayOf (p.word (4 * j + 2)) (p.word (4 * j + 3))) := rfl

/-! ### The model's tables, by `rfl` -/

theorem M.get?_def {K V : Type} [BEq K] [Hashable K] (t : Memo K V) (k : K) : t.get? k = t.map[k]? := rfl
theorem M.put_map {K V : Type} [BEq K] [Hashable K] (t : Memo K V) (k : K) (v : V) :
    (t.put k v).map = t.map.insert k v := rfl

theorem M.getU_ff_whnfCore (s : RState) (k : Handle) : s.getU false .whnfCore k = s.t2.get? k := rfl
theorem M.getU_ff_infer (s : RState) (k : Handle) : s.getU false .infer k = s.t1.get? k := rfl
theorem M.getU_ff_whnf (s : RState) (k : Handle) : s.getU false .whnf k = s.xrec[k]?.bind (·.whnfP) := rfl
theorem M.getU_ff_inferIO (s : RState) (k : Handle) : s.getU false .inferIO k = s.xrec[k]?.bind (·.inferIOP) := rfl
theorem M.getU_tt_whnfCore (s : RState) (k : Handle) : s.getU true .whnfCore k = s.xrec[k]?.bind (·.whnfCoreE) := rfl
theorem M.getU_tt_whnf (s : RState) (k : Handle) : s.getU true .whnf k = s.xrec[k]?.bind (·.whnfE) := rfl
theorem M.getU_tt_infer (s : RState) (k : Handle) : s.getU true .infer k = s.xrec[k]?.bind (·.inferE) := rfl
theorem M.getU_tt_inferIO (s : RState) (k : Handle) : s.getU true .inferIO k = s.xrec[k]?.bind (·.inferIOE) :=
  rfl

theorem M.putURaw_ff_whnfCore (s : RState) (k v : Handle) :
    s.putURaw false .whnfCore k v = { s with t2 := s.t2.put k v } := rfl
theorem M.putURaw_ff_infer (s : RState) (k v : Handle) :
    s.putURaw false .infer k v = { s with t1 := s.t1.put k v } := rfl
theorem M.putURaw_ff_whnf (s : RState) (k v : Handle) :
    s.putURaw false .whnf k v = s.xPut k fun x => { x with whnfP := some v } := rfl
theorem M.putURaw_ff_inferIO (s : RState) (k v : Handle) :
    s.putURaw false .inferIO k v = s.xPut k fun x => { x with inferIOP := some v } := rfl
theorem M.putURaw_tt_whnfCore (s : RState) (k v : Handle) :
    s.putURaw true .whnfCore k v = s.xPut k fun x => { x with whnfCoreE := some v } := rfl
theorem M.putURaw_tt_whnf (s : RState) (k v : Handle) :
    s.putURaw true .whnf k v = s.xPut k fun x => { x with whnfE := some v } := rfl
theorem M.putURaw_tt_infer (s : RState) (k v : Handle) :
    s.putURaw true .infer k v = s.xPut k fun x => { x with inferE := some v } := rfl
theorem M.putURaw_tt_inferIO (s : RState) (k v : Handle) :
    s.putURaw true .inferIO k v = s.xPut k fun x => { x with inferIOE := some v } := rfl

theorem M.xPut_some {s : RState} {k : Handle} {f : XRec → XRec} {x : XRec} (h : s.xrec[k]? = some x) :
    s.xPut k f = { s with xrec := s.xrec.insert k (f x) } := by
  delta RState.xPut; rw [h]
theorem M.xPut_none {s : RState} {k : Handle} {f : XRec → XRec} (h : s.xrec[k]? = none) :
    s.xPut k f = if s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim then
      { s with xrec := s.xrec.insert k (f {}) } else s := by
  delta RState.xPut; rw [h]

theorem M.getB_def (s : RState) (e : Bool) (k : Handle × Handle) : s.getB e k =
    match s.pair[pairSet s.pairLog k]? with
    | some (w₀, w₁) => (Way.at? w₀ e k).or (Way.at? w₁ e k)
    | none => none := rfl
theorem M.putBRaw_def (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) : s.putBRaw e k r =
    { s with pair := s.pair.insert (pairSet s.pairLog k) (some ⟨k, e, r, 0⟩,
      match s.pair[pairSet s.pairLog k]? with | some (w, _) => w | none => none) } := rfl
theorem M.getP_def (s : RState) (e : Bool) (k : Handle × Handle) : s.getP e k =
    match s.pair[pairSet s.pairLog k]? with
    | some (w₀, w₁) => (Way.atG? w₀ e (s.lgen + 1) k).or (Way.atG? w₁ e (s.lgen + 1) k)
    | none => none := rfl
theorem M.putPRaw_def (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) : s.putPRaw e k r =
    { s with pair := s.pair.insert (pairSet s.pairLog k) (some ⟨k, e, r, s.lgen + 1⟩,
      match s.pair[pairSet s.pairLog k]? with | some (w, _) => w | none => none) } := rfl
theorem M.wayAtG_def (o : Option Way) (e : Bool) (g : Nat) (k : Handle × Handle) :
    Way.atG? o e g k = o.bind fun w => if w.key == k && w.eager == e && w.gen == g then some w.r else none := rfl
theorem M.pairSet_def (m : Nat) (k : Handle × Handle) :
    pairSet m k = ((k.1 + 2 ^ 32 * k.2) * hcBin % 2 ^ 64) >>> (64 - m) := rfl
theorem M.wayAt_def (o : Option Way) (e : Bool) (k : Handle × Handle) :
    Way.at? o e k = o.bind fun w => if w.key == k && w.eager == e && w.gen == 0 then some w.r else none := rfl
theorem M.fresh_def (fe : EnvV) (s : RState) (k : Handle) : s.fresh fe k =
    if fe.ovl.isEmpty then
      (resMarkH s.store fe s.store.natRes s.store.strRes k).map fun p => { s with store := p.2 }
    else some s := rfl
theorem M.freshFor_def (fe : EnvV) (s : RState) (k : Handle) :
    s.freshFor fe k = if s.store.resBit k then some s else s.fresh fe k := rfl
theorem M.putU_def (s : RState) (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) :
    s.putU fe e sl k v = if s.store.resBit k then s.putURaw e sl k v
      else if !fe.ovl.isEmpty && sl.kept e then s.putLRaw (sl.sid e) k v else s := rfl
theorem M.putB_def (s : RState) (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) :
    s.putB fe e a b r = if s.store.resBit a && s.store.resBit b then s.putBRaw e (a, b) r
      else if !fe.ovl.isEmpty then s.putPRaw e (a, b) r else s := rfl

end ConLecheX86.Prove.Kept
