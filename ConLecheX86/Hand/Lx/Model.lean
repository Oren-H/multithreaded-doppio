import ConLecheX86.F2.Prove.F5c.LPModelG

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.Hand.Lx

noncomputable section

/-- An entry of LX as the walk reads it: the key handle `h` (an expression node, or a level-list node), the levels'
level-list node `us`, the count `n`, the `n` names at the entry's names address, the answer `r`, the u32 cell `pa`
of the names in LX's pool. -/
structure LxE where
  h : Handle
  us : Handle
  n : Nat
  ks : List Handle
  r : Handle
  pa : Nat
  deriving DecidableEq

/-- The key of one walk: the levels' level-list node, the count, the names, the names' u32 cell in LX's pool. -/
structure LxKey where
  us : Handle
  n : Nat
  ks : List Handle
  pa : Nat
  deriving DecidableEq

/-- The state of one walk: the store and LX's image (slot to entry; `none`: no live entry). -/
structure ILPX where
  st : Store
  lx : Nat → Option LxE

/-- The probe: the slot's answer when its entry has the walk's key and the handle `h`. -/
def lxHit (sl : Handle → Nat) (k : LxKey) (lx : Nat → Option LxE) (h : Handle) : Option Handle :=
  match lx (sl h) with
  | some e => if e.h = h ∧ e.us = k.us ∧ e.n = k.n ∧ e.ks = k.ks ∧ e.pa = k.pa then some e.r else none
  | none => none

/-- The write: the slot of `h` holds the entry `(h, k, r)`, whatever it held. -/
def lxPut (sl : Handle → Nat) (k : LxKey) (lx : Nat → Option LxE) (h r : Handle) : Nat → Option LxE :=
  fun i => if i = sl h then some ⟨h, k.us, k.n, k.ks, r, k.pa⟩ else lx i

/-- The arm's end: on an answer, the slot of `h` records it. -/
def gxOut (sl : Handle → Nat) (k : LxKey) (h : Handle) : Option (Handle × ILPX) → Option (Handle × ILPX)
  | some (r, s) => some (r, { s with lx := lxPut sl k s.lx h r })
  | none => none

/-- Intern an expression node inside the walk. -/
def internX (s : ILPX) (v : NodeE) : Option (Handle × ILPX) :=
  match s.st.internE2 v with
  | some (h, st') => some (h, { s with st := st' })
  | none => none

/-- A level that is a name alone, or has none. -/
def plainB (st : Store) (u : Handle) : Bool := !st.hasLP u || (match st.viewL? u with | some (.param _) => true | _ => false)

/-- One level of the list: a level without a name, and a name alone, as `lvl_subst`'s model has them, nothing asked; else the probe; on a miss `lvl_subst`, the entry written. -/
def lvX (sl : Handle → Nat) (k : LxKey) (ks us : List Handle) (u : Handle) (s : ILPX) : Option (Handle × ILPX) :=
  if plainB s.st u then
    match substLWF2 s.st ks us u with
    | none => none
    | some (r, st1) => some (r, { s with st := st1 })
  else
    match lxHit sl k s.lx u with
    | some r => some (r, s)
    | none =>
      match substLWF2 s.st ks us u with
      | none => none
      | some (r, st1) => some (r, { st := st1, lx := lxPut sl k s.lx u r })

/-- The list's levels in order. -/
def lvsX (sl : Handle → Nat) (k : LxKey) (ks us : List Handle) : List Handle → ILPX → Option (List Handle × ILPX)
  | [], s => some ([], s)
  | u :: hs, s =>
    match lvX sl k ks us u s with
    | none => none
    | some (r, s1) =>
      match lvsX sl k ks us hs s1 with
      | none => none
      | some (rs, s2) => some (r :: rs, s2)

/-- The `const` arm's level list: past the list's cutoff, the probe; on a miss the remap (`lvsX`), the list made, the
entry written. -/
def lsNodeX (sl : Handle → Nat) (k : LxKey) (ks us : List Handle) (vs : Handle) (s : ILPX) :
    Option (Handle × ILPX) :=
  if !s.st.hasLP vs then some (vs, s) else
  match lxHit sl k s.lx vs with
  | some r => some (r, s)
  | none =>
    match s.st.viewLs? vs with
    | none => none
    | some hs =>
      match lvsX sl k ks us hs s with
      | none => none
      | some (hs', s1) =>
        match s1.st.internLsC2 hs' with
        | none => none
        | some (g, st2) => some (g, { st := st2, lx := lxPut sl k s1.lx vs g })

mutual

/-- The cutoff on a child, else the walk. -/
def gxEnter (sl : Handle → Nat) (k : LxKey) (ks us : List Handle) (c : Handle) (s : ILPX) :
    Option (Handle × ILPX) :=
  if !s.st.hasLP c then some (c, s) else gxGo sl k ks us c s
termination_by (c, 1)

/-- The walk: the probe, the arm of the node's kind, the write. -/
def gxGo (sl : Handle → Nat) (k : LxKey) (ks us : List Handle) (h : Handle) (s : ILPX) :
    Option (Handle × ILPX) :=
  match lxHit sl k s.lx h with
  | some r => some (r, s)
  | none =>
  match s.st.viewE? h with
  | none => none
  | some (.bvar _) | some (.natLit _) | some (.strLit _) => some (h, s)
  | some (.sort u) =>
    gxOut sl k h <|
      match substLWF2 s.st ks us u with
      | none => none
      | some (u', st1) => internX { s with st := st1 } (.sort u')
  | some (.const n vs) =>
    gxOut sl k h <|
      match lsNodeX sl k ks us vs s with
      | none => none
      | some (vs', s1) => internX s1 (.const n vs')
  | some (.fvar idx ty) =>
    if ht : ty < h then
      gxOut sl k h <|
        match gxEnter sl k ks us ty s with
        | none => none
        | some (ty', s1) => if idx < 2 ^ 29 then internX s1 (.fvar idx ty') else none
    else none
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then
      gxOut sl k h <|
        match gxEnter sl k ks us f s with
        | none => none
        | some (f', s1) =>
        match gxEnter sl k ks us a s1 with
        | none => none
        | some (a', s2) => internX s2 (.app f' a')
    else none else none
  | some (.lam ty b) =>
    if ht : ty < h then if hb : b < h then
      gxOut sl k h <|
        match gxEnter sl k ks us ty s with
        | none => none
        | some (ty', s1) =>
        match gxEnter sl k ks us b s1 with
        | none => none
        | some (b', s2) => internX s2 (.lam ty' b')
    else none else none
  | some (.forallE ty b) =>
    if ht : ty < h then if hb : b < h then
      gxOut sl k h <|
        match gxEnter sl k ks us ty s with
        | none => none
        | some (ty', s1) =>
        match gxEnter sl k ks us b s1 with
        | none => none
        | some (b', s2) => internX s2 (.forallE ty' b')
    else none else none
  | some (.letE ty x b) =>
    if ht : ty < h then if hx : x < h then if hb : b < h then
      gxOut sl k h <|
        match gxEnter sl k ks us ty s with
        | none => none
        | some (ty', s1) =>
        match gxEnter sl k ks us x s1 with
        | none => none
        | some (x', s2) =>
        match gxEnter sl k ks us b s2 with
        | none => none
        | some (b', s3) => internX s3 (.letE ty' x' b')
    else none else none else none
  | some (.proj sn i e) =>
    if he : e < h then
      gxOut sl k h <|
        match gxEnter sl k ks us e s with
        | none => none
        | some (e', s1) => internX s1 (.proj sn i e')
    else none
termination_by (h, 0)

end

end

end ConLecheX86.Hand.Lx
