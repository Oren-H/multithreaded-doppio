import ConLecheX86.Prove.F1.Blocks

namespace ConLecheX86.Prove.F1

/-- `j` lies in the window of `n` words from `a`. -/
def IndWin (a n j : Nat) : Prop := a ≤ j ∧ j < a + n

/-- The NAT-list fields of an inductive line's blocks: type `i`'s `all`, `ctors`, `levelParams`; constructor `c`'s
`levelParams`; recursor `r`'s `all`, `levelParams`. -/
inductive IndField where
  | tA (i : Nat)
  | tC (i : Nat)
  | tL (i : Nat)
  | cL (c : Nat)
  | rA (r : Nat)
  | rL (r : Nat)
  deriving DecidableEq

namespace IndField

/-- The INDBUF word of the field's pointer (its count is the next word). -/
def q (o oc or : Nat) : IndField → Nat
  | .tA i => o + 20 * i + 1
  | .tC i => o + 20 * i + 3
  | .tL i => o + 20 * i + 8
  | .cL c => oc + 10 * c + 4
  | .rA r => or + 15 * r + 1
  | .rL r => or + 15 * r + 5

/-- The field belongs to a block of the line (`nt` types, `nc` constructors, `nr` recursors). -/
def ok (nt nc nr : Nat) : IndField → Prop
  | .tA i | .tC i | .tL i => i < nt
  | .cL c => c < nc
  | .rA r | .rL r => r < nr

/-- The field's list as its words give it: the LISTBUF word offset and the count. -/
def off (IW : List (BitVec 64)) (lb : BitVec 64) (o oc or : Nat) (s : IndField) : Nat :=
  (IW.getD (s.q o oc or) 0#64 - lb).toNat / 8

def len (IW : List (BitVec 64)) (o oc or : Nat) (s : IndField) : Nat :=
  (IW.getD (s.q o oc or + 1) 0#64).toNat

end IndField

/-- The RULEBUF word offset and the count of recursor `r`'s rules (REC block words 12, 13). -/
def indRulesOff (IW : List (BitVec 64)) (rb : BitVec 64) (or r : Nat) : Nat :=
  (IW.getD (or + 15 * r + 12) 0#64 - rb).toNat / 8

def indRulesCnt (IW : List (BitVec 64)) (or r : Nat) : Nat := (IW.getD (or + 15 * r + 13) 0#64).toNat

/-- **The line's blocks and lists lie pairwise apart**: INDBUF words `IW` with `nt` TYPE blocks at `o`, `nc` CTOR
blocks at `oc`, `nr` REC blocks at `or`; LISTBUF at `lb`, RULEBUF at `rb`. -/
structure IndApart (IW : List (BitVec 64)) (lb rb : BitVec 64) (o oc or nt nc nr : Nat) : Prop where
  tc : ∀ j, IndWin o (20 * nt) j → IndWin oc (10 * nc) j → False
  tr : ∀ j, IndWin o (20 * nt) j → IndWin or (15 * nr) j → False
  cr : ∀ j, IndWin oc (10 * nc) j → IndWin or (15 * nr) j → False
  lists : ∀ s s' : IndField, s.ok nt nc nr → s'.ok nt nc nr → s ≠ s' → ∀ j,
    IndWin (s.off IW lb o oc or) (s.len IW o oc or) j → IndWin (s'.off IW lb o oc or) (s'.len IW o oc or) j → False
  rules : ∀ r r', r < nr → r' < nr → r ≠ r' → ∀ j,
    IndWin (indRulesOff IW rb or r) (4 * indRulesCnt IW or r) j →
    IndWin (indRulesOff IW rb or r') (4 * indRulesCnt IW or r') j → False

end ConLecheX86.Prove.F1
