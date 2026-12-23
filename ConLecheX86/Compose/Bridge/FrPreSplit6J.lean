import ConLecheX86.Compose.Bridge.FrPreSplitJ

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK Hole top B mapOf)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT T3 T6 takenZ taken2Z)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3 take takenW takenA taken_eq hPre declPre FixOwn taken2W
  taken2A taken2_eq)
open ConLecheX86.Compose.Bridge.FrPreSplitJ (allWJ allAreasJ frOffsJ RestJ frame_splitJ)
open ConLecheX86.Compose.FrPost.FrameJ (FrLayoutJ)

namespace ConLecheX86.Compose.Bridge.FrPreSplit6J

/-! ## The first three takers (`T3`) -/

/-- `RestJ`'s words. -/
def restWJ (a : CallArgs) : List (Nat × BitVec 64) := (allWJ a).filter (fun p => !inT frOffsJ p.1)

/-- `RestJ`'s zero words. -/
def restZJ : List Nat := ConLecheX86.Prove.F9.ClCheck.ELJ.zeroOffsJ.filter (fun o => !inT frOffsJ o)

/-- `RestJ`'s areas. -/
def restAJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (allAreasJ M inl).filter (fun p => !inT frOffsJ p.1)

theorem restJ_eq (a : CallArgs) : RestJ a = Cells3 (Wof a) (restWJ a) restZJ (restAJ (mapOf a) a.b.size) := rfl

theorem restWJ_T3 (a : CallArgs) : (restWJ a).filter (fun p => inT T3 p.1) = takenW (mapOf a) (Wof a) := by
  rfl

set_option maxRecDepth 100000 in
theorem restZJ_T3 : restZJ.filter (inT T3) = takenZ := by
  decide

theorem restAJ_T3 (M : LMap) (inl : Nat) :
    (restAJ M inl).filter (fun p => inT T3 p.1) = takenA M := by
  rfl

/-- The words left after the frame and `T3`. -/
def rest1WJ (a : CallArgs) : List (Nat × BitVec 64) := (restWJ a).filter (fun p => !inT T3 p.1)

/-- The zero words left after the frame and `T3`. -/
def rest1ZJ : List Nat := restZJ.filter (fun o => !inT T3 o)

/-- The areas left after the frame and `T3`. -/
def rest1AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (restAJ M inl).filter (fun p => !inT T3 p.1)

/-! ## The next three takers (`T6`) -/

theorem rest1WJ_T6 (a : CallArgs) : (rest1WJ a).filter (fun p => inT T6 p.1) = taken2W a := by
  rfl

set_option maxRecDepth 100000 in
theorem rest1ZJ_T6 : rest1ZJ.filter (inT T6) = taken2Z := by
  decide

theorem rest1AJ_T6 (M : LMap) (inl : Nat) :
    (rest1AJ M inl).filter (fun p => inT T6 p.1) = taken2A M := by
  rfl

/-- The words left after the frame and the six takers. -/
def rest2WJ (a : CallArgs) : List (Nat × BitVec 64) := (rest1WJ a).filter (fun p => !inT T6 p.1)

/-- The zero words left after the frame and the six takers. -/
def rest2ZJ : List Nat := rest1ZJ.filter (fun o => !inT T6 o)

/-- The areas left after the frame and the six takers. -/
def rest2AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest1AJ M inl).filter (fun p => !inT T6 p.1)

variable [XHost]

/-- **`RestJ` is the six takers' premises and what is left** (equality: no cell is dropped). -/
theorem restJ_split6 (a : CallArgs) :
    RestJ a =
      ownCells (mapOf a) (Wof a) ∗ hPre (mapOf a) (Wof a) ∗ (idWords (mapOf a) (Wof a) ∗ idBytes (mapOf a) (Wof a)) ∗
        declPre (mapOf a) (Wof a) ∗ Words (Wof a) 0#64 a.pins (BitVec.ofNat 64 a.pb.size) 0#64 0#64 ∗ FixOwn a ∗
        Cells3 (Wof a) (rest2WJ a) rest2ZJ (rest2AJ (mapOf a) a.b.size) := by
  rw [restJ_eq, take (Wof a) (restWJ a) restZJ (restAJ (mapOf a) a.b.size) T3, restWJ_T3, restZJ_T3, restAJ_T3,
    taken_eq]
  have e1 : Cells3 (Wof a) ((restWJ a).filter (fun p => !inT T3 p.1)) (restZJ.filter (fun o => !inT T3 o))
      ((restAJ (mapOf a) a.b.size).filter (fun p => !inT T3 p.1)) =
      Cells3 (Wof a) (rest1WJ a) rest1ZJ (rest1AJ (mapOf a) a.b.size) := rfl
  rw [e1, take (Wof a) (rest1WJ a) rest1ZJ (rest1AJ (mapOf a) a.b.size) T6, rest1WJ_T6, rest1ZJ_T6, rest1AJ_T6,
    taken2_eq]
  have e2 : Cells3 (Wof a) ((rest1WJ a).filter (fun p => !inT T6 p.1)) (rest1ZJ.filter (fun o => !inT T6 o))
      ((rest1AJ (mapOf a) a.b.size).filter (fun p => !inT T6 p.1)) =
      Cells3 (Wof a) (rest2WJ a) rest2ZJ (rest2AJ (mapOf a) a.b.size) := rfl
  rw [e2]
  simp only [sepConj_assoc]

theorem fr_pre_split6J (a : CallArgs) (hok : ElOK a) (R : SepProp) :
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ConLecheX86.Prove.F9.ClCheck.ELJ.ElOut a ∗
        zbytes (Wof a + 4096#64) 2093048 ∗ Hole a ∗ R ⊢
      FrLayoutJ (mapOf a) (Wof a) a.b.size (Lof a) ∗
        (ownCells (mapOf a) (Wof a) ∗ hPre (mapOf a) (Wof a) ∗ (idWords (mapOf a) (Wof a) ∗ idBytes (mapOf a) (Wof a)) ∗
          declPre (mapOf a) (Wof a) ∗ Words (Wof a) 0#64 a.pins (BitVec.ofNat 64 a.pb.size) 0#64 0#64 ∗ FixOwn a ∗
          Cells3 (Wof a) (rest2WJ a) rest2ZJ (rest2AJ (mapOf a) a.b.size)) ∗ anyHeap ∗ R := by
  have h := frame_splitJ a hok R
  rw [restJ_split6 a] at h
  exact h

end ConLecheX86.Compose.Bridge.FrPreSplit6J

/-! ## The axioms of what this file adds -/
