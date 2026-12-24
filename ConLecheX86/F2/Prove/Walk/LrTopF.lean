import ConLecheX86.F2.Prove.Walk.LrModel
import ConLecheX86.Hand.Kept.ExtN
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept (ExtN)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-- Every name stands for itself: its level is the name as a level. -/
def idle (ks us : List Handle) (st : Store) : Bool := (ks.zip us).all fun p => decide (st.viewL? p.2 = some (.param p.1))

/-- The values put into a term, all of them at depth 0. -/
noncomputable def revTop (args : Array Handle) (h : Handle) (st : Store) : Option (Handle × Store) :=
  instRevRangeWF2 memoNever st h args 0 args.size 0

/-- The levels, then the values. -/
noncomputable def twoTop (ks us : List Handle) (args : Array Handle) (h : Handle) (st : Store) : Option (Handle × Store) :=
  match instLPWTF2 memoAlways st ks us h with
  | some (r, st') => revTop args r st'
  | none => none

/-- **What `inst_lr` gives.** -/
noncomputable def topF (ph : Bool) (ks us : List Handle) (args : Array Handle) (h : Handle) (st : Store) : Option (Handle × Store) :=
  if st.hasLP h = false then revTop args h st
  else if lbrCut st h 0 = true then instLPWTF2 memoAlways st ks us h
  else if ph = true ∨ 65534 < args.size ∨ lbrCut st h args.size = false ∨ ks = [] then twoTop ks us args h st
  else if idle ks us st = true then revTop args h st
  else go ks us args args.size args.size h 0 st

/-- **An answer that stays** at `st`: in every well-formed store that keeps the entries of `st`. -/
def Stays (f : Store → Option (Handle × Store)) (st : Store) (r : Handle) : Prop :=
  ∀ t : Store, t.WF2 → ExtN st t → f t = some (r, t) ∧ (t.decodeE r).isSome

theorem Stays.mono {f : Store → Option (Handle × Store)} {st st' : Store} {r : Handle} (h : Stays f st r) (hx : ExtN st st') :
    Stays f st' r := fun t hw ht => h t hw (hx.trans ht)

theorem Stays.here {f : Store → Option (Handle × Store)} {st : Store} {r : Handle} (h : Stays f st r) (hw : st.WF2) :
    f st = some (r, st) ∧ (st.decodeE r).isSome := h st hw (ExtN.refl _)

end ConLecheX86.F2.Prove.Walk.Lr
