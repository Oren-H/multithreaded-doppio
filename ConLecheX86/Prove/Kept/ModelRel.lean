import ConLecheX86.M3k.Memo
import ConLecheX86.Prove.Kept.XView
import ConLecheX86.Prove.Kept.PairView
import ConLecheX86.Prove.Kept.T12View
import ConLecheX86.F2.Prove.Kept.PairTwoC

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store

open ConLecheX86.F2.Prove.Kept.PairTwo (Two)
open ConLecheX86.F2.Prove.Kept.PairHome (HImg)
open ConLecheX86.Model.FormSets (look)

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
3 eager whnf, 4 eager infer, 5 eager inferIO, 6 the accepted type (XR_SLOT_WANT); `0` = none; slot 7,
XR_SLOT_SEEN, the mark as its raw word). -/
def recOf (t : XImg) (x : Nat) : XRec where
  whnfP := dec32 (t.recAt x 0)
  inferIOP := dec32 (t.recAt x 1)
  whnfCoreE := dec32 (t.recAt x 2)
  whnfE := dec32 (t.recAt x 3)
  inferE := dec32 (t.recAt x 4)
  inferIOE := dec32 (t.recAt x 5)
  want := dec32 (t.recAt x 6)
  seen := t.recAt x 7

end XImg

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
  two : t.m2 = s.xrec2
  twoNe : ∀ h v, look t.m2 h = some v → v ≠ 0
  off : t.off2 = s.x2Off

/-! ## T7: the PAIR -/

namespace PairImg

/-- A way of the machine (key qword, value qword) as the model's way: `none` for key `0`, the mark for the key of all ones. -/
def wayOf (kw vw : BitVec 64) : Option Way :=
  if kw = 0#64 then none
  else if kw = ConLecheX86.F2.Prove.Kept.PairFar.markW then some (Way.mark (hi32 vw))
  else some ⟨(lo32 kw, hi32 kw), decide (X86WP.Heap.fld vw.toNat 8 1 = 1), decide (X86WP.Heap.fld vw.toNat 0 8 = 1),
    if X86WP.Heap.fld vw.toNat 9 1 = 0 then 0 else hi32 vw + 1, hi32 vw⟩

/-- Set `j` of the machine as the model's set: `none` when both ways are empty. -/
def decSet (p : PairImg) (j : Nat) : Option (Option Way × Option Way) :=
  if p.word (4 * j) = 0#64 ∧ p.word (4 * j + 2) = 0#64 then none
  else some (wayOf (p.word (4 * j)) (p.word (4 * j + 1)), wayOf (p.word (4 * j + 2)) (p.word (4 * j + 3)))

end PairImg

/-- **The pairs' table of the model is the decoded table of the machine**: the sets `p`; the second home `h` at the model's number, which holds the model's map. `zero`: the value word of an empty
way is 0; `at2`: the second home was not written at a number still to come. -/
structure PairRel (s : RState) (p : PairImg) (h : HImg) : Prop where
  ok : (⟨p, h, s.second⟩ : Two).OK
  lg : p.lg = s.pairLog
  sets : ∀ j, j < p.n → s.pair[j]? = p.decSet j
  big : ∀ j, p.n ≤ j → s.pair[j]? = none
  zero : ∀ o, o < 2 * p.n → p.word (2 * o) = 0#64 → p.word (2 * o + 1) = 0#64
  num : h.num = s.pnum
  at2 : s.pair2At ≤ s.pnum

/-- `pm_get`'s answer as the model's: `0` none, `1` false, `2` true. -/
def bdec (v : Nat) : Option Bool := if v = 0 then none else some (decide (v = 2))

/-! ## All of them -/

structure KRel (s : RState) (ws : List (BitVec 64)) (t : XImg) (p : PairImg) (h : HImg) : Prop where
  t12 : T12Rel s ws
  x : XRel s t
  pair : PairRel s p h

theorem dec32_def (v : Nat) : dec32 v = if v = 0 then none else some v := rfl
theorem bdec_def (v : Nat) : bdec v = if v = 0 then none else some (decide (v = 2)) := rfl
theorem IsE_def (st : Store) (h : Nat) : IsE st h ↔ ∃ n, st.node? h = some (.e n) := Iff.rfl

theorem slotOfF_0 : slotOfF 0 = .whnf := rfl
theorem slotOfF_1 : slotOfF 1 = .inferIO := rfl
theorem slotOfF_2 : slotOfF 2 = .whnfCore := rfl
theorem slotOfF_3 : slotOfF 3 = .infer := rfl

theorem PairImg.wayOf_def (kw vw : BitVec 64) : PairImg.wayOf kw vw =
    if kw = 0#64 then none
    else if kw = ConLecheX86.F2.Prove.Kept.PairFar.markW then some (Way.mark (hi32 vw))
    else some ⟨(lo32 kw, hi32 kw), decide (X86WP.Heap.fld vw.toNat 8 1 = 1), decide (X86WP.Heap.fld vw.toNat 0 8 = 1),
      if X86WP.Heap.fld vw.toNat 9 1 = 0 then 0 else hi32 vw + 1, hi32 vw⟩ :=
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
theorem M.getU_ff_whnf (s : RState) (k : Handle) : s.getU false .whnf k = s.xGet k (·.whnfP) := rfl
theorem M.getU_ff_inferIO (s : RState) (k : Handle) : s.getU false .inferIO k = s.xGet k (·.inferIOP) := rfl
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
/-- A put of a pair changes the pairs' table alone. -/
theorem M.putBRaw_eq (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) : s.putBRaw e k r =
    { s with pair := (s.putBRaw e k r).pair, pup := (s.putBRaw e k r).pup, pair2 := (s.putBRaw e k r).pair2, pair2At := (s.putBRaw e k r).pair2At } :=
  ConLecheX86.Link.RState.putWay_only s e false k r
theorem M.putPRaw_eq (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) : s.putPRaw e k r =
    { s with pair := (s.putPRaw e k r).pair, pup := (s.putPRaw e k r).pup, pair2 := (s.putPRaw e k r).pair2, pair2At := (s.putPRaw e k r).pair2At } :=
  ConLecheX86.Link.RState.putWay_only s e true k r
theorem M.getPS_def (s : RState) (e : Bool) (k : Handle × Handle) : s.getPS e k =
    match s.pair[pairSet s.pairLog k]? with
    | some (w₀, w₁) => (Way.atG? w₀ e (s.pnum + 1) k).or (Way.atG? w₁ e (s.pnum + 1) k)
    | none => none := rfl
theorem M.getP_def (s : RState) (e : Bool) (k : Handle × Handle) : s.getP e k = (s.getPS e k).or (s.getF e true k) := rfl
theorem M.wayAtG_def (o : Option Way) (e : Bool) (g : Nat) (k : Handle × Handle) :
    Way.atG? o e g k = o.bind fun w => if w.key == k && w.eager == e && w.gen == g then some w.r else none := rfl
theorem M.pairSet_def (m : Nat) (k : Handle × Handle) :
    pairSet m k = hcK32 * (k.1 + 2 ^ 32 * k.2) % 2 ^ 64 / 2 ^ 32 % 2 ^ m := rfl
theorem M.wayAt_def (o : Option Way) (e : Bool) (k : Handle × Handle) :
    Way.at? o e k = if k = markKey then none else o.bind fun w => if w.key == k && w.eager == e && w.gen == 0 then some w.r else none := rfl
theorem M.fresh_def (fe : EnvV) (s : RState) (k : Handle) : s.fresh fe k =
    if fe.ovl.isEmpty then
      (resMarkH s.store fe s.store.natRes s.store.strRes k).map fun p => { s with store := p.2 }
    else some s := rfl
theorem M.freshFor_def (fe : EnvV) (s : RState) (k : Handle) :
    s.freshFor fe k = if s.store.resBit k then some s else s.fresh fe k := rfl
theorem M.putB_def (s : RState) (fe : EnvV) (e : Bool) (a b : Handle) (r : Bool) :
    s.putB fe e a b r = if s.store.resBit a && s.store.resBit b then s.putBRaw e (a, b) r
      else if !fe.ovl.isEmpty then s.putPRaw e (a, b) r else s := rfl

end ConLecheX86.Prove.Kept
