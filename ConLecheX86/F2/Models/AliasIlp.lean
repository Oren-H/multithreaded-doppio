module

public import ConLecheX86.F2.Models.AliasSites

@[expose] public section

open ConLeche ConLecheX86.Model

namespace ConLecheX86.Model

/-- T14's slot of a key (`inst_lparams.s`:155-161): bits 48..63 of `h * HC_BIN mod 2^64`; the text's byte offset
`((h * HC_BIN) >> 44) & -16` is `16 * ilpSlot h`. Equal to `Prove.Walk.slotOf (BitVec.ofNat 64 h)` by `rfl`. -/
def ilpSlot (h : Handle) : Nat := (BitVec.ofNat 64 h * 11400714819323198485#64).toNat / 2 ^ 48

/-- The state of one walk of `inst_lparams`: the store and the table T14 (slot -> `(key, result)`; `none` = a stale
slot). -/
structure ILPS where
  st : Store
  tab : Nat → Option (Handle × Handle) := fun _ => none

namespace ILPS

/-- The probe (`inst_lparams.s`:162-167): the slot's result if its key is `h`. -/
@[inline] def hit (s : ILPS) (h : Handle) : Option Handle :=
  match s.tab (ilpSlot h) with
  | some (k, r) => if k = h then some r else none
  | none => none

/-- The write at the arm's end (`inst_lparams_go__out`, :196-205): the slot of `h` := `(h, r)`, whatever it held. -/
@[inline] def put (s : ILPS) (h r : Handle) : ILPS :=
  { s with tab := fun i => if i = ilpSlot h then some (h, r) else s.tab i }

/-- Intern an expression node inside the walk (gives up when the store is full). -/
@[inline] def intern (s : ILPS) (v : NodeE) : Option (Handle × ILPS) :=
  match s.st.internE v with
  | some (h, st') => some (h, { s with st := st' })
  | none => none

end ILPS

/-- The arm's end: on an answer, the slot of `h` records it. -/
@[inline] def ilpOut (h : Handle) : Option (Handle × ILPS) → Option (Handle × ILPS)
  | some (r, s) => some (r, s.put h r)
  | none => none

/-- The text's identity test (`inst_lparams.s`:117-128): every pair `(k, u)` of the two lists (up to the shorter
one; the caller's `n` is the number of pairs) has `u` a level node `param k` (tag L_PARAM, name word `k`). Reads the
store only. -/
def lpIdPairs (st : Store) : List Handle → List Handle → Bool
  | k :: ks, u :: us =>
    match st.viewL? u with
    | some (.param n) => n == k && lpIdPairs st ks us
    | _ => false
  | _, _ => true

mutual

/-- The cutoff on a child (before the call: `testl $512` on the child's header), else the walk. -/
def instLPEnterT (ks us : List Handle) (c : Handle) (s : ILPS) : Option (Handle × ILPS) :=
  if !s.st.hasLP c then some (c, s) else instLPGoT ks us c s
termination_by (c, 1)

/-- `inst_lparams_go` (:152-350): the probe first, then the arm of the node's kind, then the slot write. -/
def instLPGoT (ks us : List Handle) (h : Handle) (s : ILPS) : Option (Handle × ILPS) :=
  match s.hit h with
  | some r => some (r, s)
  | none =>
  match s.st.viewE? h with
  | none => none
  | some (.bvar _) | some (.natLit _) | some (.strLit _) => some (h, s)
  | some (.sort u) =>
    ilpOut h <|
      match substLW s.st ks us u with
      | none => none
      | some (u', st) => ({ s with st := st } : ILPS).intern (.sort u')
  | some (.const n vs) =>
    ilpOut h <|
      match substLsNodeWMk s.st ks us vs with
      | none => none
      | some (vs', st) => ({ s with st := st } : ILPS).intern (.const n vs')
  | some (.fvar idx ty) =>
    if ht : ty < h then
      ilpOut h <|
        match instLPEnterT ks us ty s with
        | none => none
        | some (ty', s) => s.intern (.fvar idx ty')
    else none
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      ilpOut h <|
        match instLPEnterT ks us f s with
        | none => none
        | some (f', s) =>
        match instLPEnterT ks us a s with
        | none => none
        | some (a', s) => s.intern (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then
      ilpOut h <|
        match instLPEnterT ks us ty s with
        | none => none
        | some (ty', s) =>
        match instLPEnterT ks us b s with
        | none => none
        | some (b', s) => s.intern (.lam ty' b')
    else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
      ilpOut h <|
        match instLPEnterT ks us ty s with
        | none => none
        | some (ty', s) =>
        match instLPEnterT ks us b s with
        | none => none
        | some (b', s) => s.intern (.forallE ty' b')
    else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then
      ilpOut h <|
        match instLPEnterT ks us ty s with
        | none => none
        | some (ty', s) =>
        match instLPEnterT ks us x s with
        | none => none
        | some (x', s) =>
        match instLPEnterT ks us b s with
        | none => none
        | some (b', s) => s.intern (.letE ty' x' b')
    else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
      ilpOut h <|
        match instLPEnterT ks us e s with
        | none => none
        | some (e', s) => s.intern (.proj sn i e')
    else none
termination_by (h, 0)

end

def instLPWT (_useMemo : MemoPolicy) (st : Store) (ks us : List Handle) (e : Handle) :
    Option (Handle × Store) :=
  if !st.hasLP e then some (e, st) else
  if lpIdPairs st ks us then some (e, st) else
  match instLPGoT ks us e { st := st } with
  | some (r, w) => some (r, w.st)
  | none => none

end ConLecheX86.Model
