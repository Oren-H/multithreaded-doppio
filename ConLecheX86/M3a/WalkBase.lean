-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module

public import ConLecheX86.M1.Store

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- The state of one top-level walk: the store and the per-call memo, keyed by (handle, cursor). -/
structure WS where
  st : Store
  memo : Std.HashMap (Handle × Nat) Handle := {}

namespace WS

/-- Intern an expression node inside a walk (gives up when the store is full). -/
@[inline] def intern (s : WS) (v : NodeE) : Option (Handle × WS) :=
  match s.st.internE v with
  | some (h, st') => some (h, { s with st := st' })
  | none => none

/-- The rebuild of a compound node `h` (whose node is `orig`) from its walked children (`new`): the
input handle itself when no child changed (no intern probe), else the interned new node. -/
@[inline] def rebuild (s : WS) (h : Handle) (orig new : NodeE) : Option (Handle × WS) :=
  if new = orig then some (h, s) else s.intern new

/-- Record a walk answer at (handle, cursor). -/
@[inline] def record (s : WS) (h : Handle) (c : Nat) (r : Handle) : WS :=
  { s with memo := s.memo.insert (h, c) r }

end WS

/-- The loose-bvar cutoff on the header: the range is exact (not saturated) and at most the cursor.
A saturated range takes the general path. -/
@[inline] def lbrCut (st : Store) (h : Handle) (c : Nat) : Bool :=
  decide (st.lbr h < satLbr) && decide (st.lbr h ≤ c)

end ConLecheX86.Model
