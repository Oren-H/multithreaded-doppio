import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Prove.F9.FrPreLCells
import ConLecheX86.Compose.Bridge.FrPreHcells
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86.Compose.Values.FrPreDecl
import ConLecheX86.Prove.F9.FrPreWords
import ConLecheX86.Prove.F9.ClFixed

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt zeroAreas cellsAt_append cellsAt_perm zeroAreas_append carve Fits any_any lgApp lgLam lgPi lgGen)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.Prove.F9.FrPreLCells (lrecWords)
open ConLecheX86.Prove.F10.Hoist (hoistV depsA depsBytes)
open ConLecheX86.Compose.Bridge.FrPreHcells (hiOf)
open ConLecheX86.Prove.F9.FrPreWords (Words)

namespace ConLecheX86.Compose.Bridge.FrPreSplit

/-! ## The offsets of a taker -/

/-- Membership of an offset in a taker's list, as a `Bool` (the filters' predicate). -/
def inT (T : List Nat) (o : Nat) : Bool := decide (o ∈ T)

def fOffs : List Nat :=
  [S_STACK_LIMIT, S_FUEL, S_XSTK_TOP, S_XSTK_LIMIT, S_LIT_RES, S_LIST_BASE, S_LIST_TOP, S_LIST_LIMIT,
   S_IND_BASE, S_IND_TOP, S_IND_LIMIT, S_RULE_BASE, S_RULE_TOP, S_RULE_LIMIT, S_ORD_BASE, S_ORD_LIMIT,
   S_STRBUF_BASE, 1280, 1288, 1296, 1304, 1312, 1320, 1328, 1336, 1344, 1352, 1360, 1368,
   W_XSTK, W_INDBUF, W_RULEBUF, W_LISTBUF, W_STRBUF, W_ORD]

def hOffs : List Nat := [S_HOISTIX_BASE, W_HOISTIX]

def iOffs : List Nat :=
  [S_NMAP_BASE, S_LMAP_BASE, S_EMAP_BASE, S_IDMAP_CAP, S_NNAMES, S_NLVLS, S_NEXPRS, W_NMAP, W_LMAP, W_EMAP]

def T3 : List Nat := fOffs ++ hOffs ++ iOffs

/-! ## The areas -/

/-- The 2 MiB region's one area. -/
def bootA : List (Nat × Nat) := [(S_BIH, 4 * C_BIH)]

theorem fitB : Fits 4096 bootA 2097144 := by
  simp only [Fits, bootA, S_BIH, C_BIH]; omega

/-! ## The one shape, and the one step of a taker -/

variable [XHost]

omit [XHost] in
theorem cellsAt_take' (S : BitVec 64) (l : List (Nat × BitVec 64)) (p : Nat × BitVec 64 → Bool) :
    cellsAt S l = cellsAt S (l.filter p) ∗ cellsAt S (l.filter (fun x => !p x)) := by
  rw [← cellsAt_append]
  exact cellsAt_perm S (List.filter_append_perm p l).symm

omit [XHost] in
theorem cellsAt_map_take (S : BitVec 64) (l : List Nat) (p : Nat → Bool) :
    cellsAt S (l.map (·, 0#64)) =
      cellsAt S ((l.filter p).map (·, 0#64)) ∗ cellsAt S ((l.filter (fun x => !p x)).map (·, 0#64)) := by
  rw [← cellsAt_append, ← List.map_append]
  exact cellsAt_perm S ((List.filter_append_perm p l).symm.map _)

theorem zeroAreas_perm' (W : BitVec 64) {l₁ l₂ : List (Nat × Nat)} (h : l₁.Perm l₂) :
    zeroAreas W l₁ = zeroAreas W l₂ := by
  induction h with
  | nil => rfl
  | cons p _ ih => obtain ⟨o, n⟩ := p; simp only [zeroAreas, ih]
  | swap p q l => obtain ⟨o, n⟩ := p; obtain ⟨o', n'⟩ := q; simp only [zeroAreas]; exact sepConj_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## The whole left side in the one shape -/

omit [XHost] in
theorem cellsAt_cons' (S : BitVec 64) (o : Nat) (v : BitVec 64) (r : List (Nat × BitVec 64)) :
    cellsAt S ((o, v) :: r) = ((S + BitVec.ofNat 64 o) ↦₆₄ v) ∗ cellsAt S r := rfl

omit [XHost] in
theorem cellsAt_nil' (S : BitVec 64) : cellsAt S [] = emp := rfl

def takenZ : List Nat :=
  [S_LIT_RES, S_NNAMES, S_NLVLS, S_NEXPRS, 1280, 1288, 1296, 1304, 1312, 1320, 1328, 1336, 1344, 1352, 1360, 1368]

/-! ## The split -/

def dOffs : List Nat := [S_DECL_BASE, S_DECL_N, S_DECL_CAP, S_BLOCK_BASE, S_BLOCK_TOP, S_BLOCK_CAP, W_DECL, W_BLOCK]

def wOffs : List Nat := [S_DECL_IN0, S_PINS, S_PINS_LEN, S_PN_N, S_PN_NEXT]

def xOffs : List Nat := [W_TAIL, S_TAIL_BASE, S_IN, S_IN_LEN]

/-- The three together. -/
def T6 : List Nat := dOffs ++ wOffs ++ xOffs

def taken2Z : List Nat := [S_PN_N, S_PN_NEXT, S_DECL_N, S_DECL_IN0, S_BLOCK_TOP]

end ConLecheX86.Compose.Bridge.FrPreSplit
