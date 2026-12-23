import ConLecheX86.Compose.Bridge.FrPreSplit6J
import ConLecheX86.Compose.Bridge.FrPreSplit3M

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt zeroAreas)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK Hole top B mapOf)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplit3H (T9 taken3Z)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3 take hPre declPre FixOwn)
open ConLecheX86.Compose.Bridge.FrPreSplit3M (taken3W taken3A taken3_eq biPre orderPre)
open ConLecheX86.Compose.Bridge.FrPreSplit6J (rest2WJ rest2ZJ rest2AJ fr_pre_split6J)
open ConLecheX86.Compose.FrPost.FrameJ (FrLayoutJ)

namespace ConLecheX86.Compose.Bridge.FrPreSplit8J

/-! ## The two T9 takers -/

theorem rest2WJ_T9 (a : CallArgs) : (rest2WJ a).filter (fun p => inT T9 p.1) = taken3W a := by
  rfl

set_option maxRecDepth 100000 in
theorem rest2ZJ_T9 : rest2ZJ.filter (inT T9) = taken3Z := by
  decide

theorem rest2AJ_T9 (M : LMap) (inl : Nat) :
    (rest2AJ M inl).filter (fun p => inT T9 p.1) = taken3A M inl := by
  rfl

/-- The words left after the frame and the eight takers. -/
def rest3WJ (a : CallArgs) : List (Nat × BitVec 64) := (rest2WJ a).filter (fun p => !inT T9 p.1)

/-- The zero words left after the frame and the eight takers. -/
def rest3ZJ : List Nat := rest2ZJ.filter (fun o => !inT T9 o)

/-- The areas left after the frame and the eight takers. -/
def rest3AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest2AJ M inl).filter (fun p => !inT T9 p.1)

/-! ## The three size words and the stack area -/

/-- The offsets (and the tag) of the last pick: TAIL's size word, STRBUF's size word, the stack area. -/
def capOffsJ : List Nat := [S_HOISTIX_BYTES, S_PBUF_BYTES, S_STRBUF_BYTES, W_STACK_LO]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem rest3WJ_cap (a : CallArgs) :
    (rest3WJ a).filter (fun p => inT capOffsJ p.1) =
      [(S_HOISTIX_BYTES, nb (mapOf a).cHoistix), (S_PBUF_BYTES, nb (mapOf a).cPbuf),
        (S_STRBUF_BYTES, nb (mapOf a).cStrbuf)] := by
  rfl

set_option maxRecDepth 100000 in
theorem rest3ZJ_cap : rest3ZJ.filter (inT capOffsJ) = [] := by
  decide

set_option maxRecDepth 100000 in
theorem rest3AJ_cap (M : LMap) (inl : Nat) :
    (rest3AJ M inl).filter (fun p => inT capOffsJ p.1) = [(W_STACK_LO, W_STACK_LO, M.stackHi - 8 - W_STACK_LO)] := by
  rfl

/-- The words left after the last pick. -/
def rest4WJ (a : CallArgs) : List (Nat × BitVec 64) := (rest3WJ a).filter (fun p => !inT capOffsJ p.1)

/-- The zero words left after the last pick. -/
def rest4ZJ : List Nat := rest3ZJ.filter (fun o => !inT capOffsJ o)

/-- The areas left after the last pick. -/
def rest4AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest3AJ M inl).filter (fun p => !inT capOffsJ p.1)

variable [XHost]

omit [XHost] in
/-- **The last pick as cells**: TAIL's size word, STRBUF's size word and the stack's zero bytes at `ELM.lo a`. -/
theorem capJ_eq (a : CallArgs) :
    Cells3 (Wof a) [(S_HOISTIX_BYTES, nb (mapOf a).cHoistix), (S_PBUF_BYTES, nb (mapOf a).cPbuf),
        (S_STRBUF_BYTES, nb (mapOf a).cStrbuf)] []
        [(W_STACK_LO, W_STACK_LO, (mapOf a).stackHi - 8 - W_STACK_LO)] =
      ((Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cHoistix) ∗
        ((Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cPbuf) ∗
        ((Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cStrbuf) ∗
        zbytes (ConLecheX86.Prove.F9.ClCheck.ELM.lo a) ((mapOf a).stackHi - 8 - W_STACK_LO) := by
  simp only [Cells3, cellsAt, zeroAreas, List.map_nil, List.map_cons, zbytes, emp_sepConj, sepConj_emp,
    sepConj_assoc, S_HOISTIX_BYTES, S_PBUF_BYTES, S_STRBUF_BYTES, nb, BitVec.ofNat_eq_ofNat]
  all_goals rfl

/-- **`FrPreSplit3M.fr_pre_split8` at `ELJ.ElOut`, with the capped contract's three size words and the stack**:
the left side of `FrSideJ.fr_pre` gives the frame `FrLayoutJ`, the eight takers' premises over the map (the same
as at `ELM`), the hoist area's, TAIL's and STRBUF's size words, the stack's zero bytes at `ELM.lo a`, and the rest. -/
theorem fr_pre_split9J (a : CallArgs) (hok : ElOK a) (R : SepProp) :
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ConLecheX86.Prove.F9.ClCheck.ELJ.ElOut a ∗
        zbytes (Wof a + 4096#64) 2093048 ∗ Hole a ∗ R ⊢
      FrLayoutJ (mapOf a) (Wof a) a.b.size (Lof a) ∗
        (ownCells (mapOf a) (Wof a) ∗ hPre (mapOf a) (Wof a) ∗ (idWords (mapOf a) (Wof a) ∗ idBytes (mapOf a) (Wof a)) ∗
          declPre (mapOf a) (Wof a) ∗ Words (Wof a) 0#64 a.pins (BitVec.ofNat 64 a.pb.size) 0#64 0#64 ∗ FixOwn a ∗
          biPre (mapOf a) (Wof a) a.b.size ∗ orderPre (mapOf a) (Wof a) ∗
          (((Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cHoistix) ∗
            ((Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cPbuf) ∗
            ((Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cStrbuf) ∗
            zbytes (ConLecheX86.Prove.F9.ClCheck.ELM.lo a) ((mapOf a).stackHi - 8 - W_STACK_LO)) ∗
          Cells3 (Wof a) (rest4WJ a) rest4ZJ (rest4AJ (mapOf a) a.b.size)) ∗ anyHeap ∗ R := by
  have h := fr_pre_split6J a hok R
  have e1 : Cells3 (Wof a) (rest2WJ a) rest2ZJ (rest2AJ (mapOf a) a.b.size) =
      biPre (mapOf a) (Wof a) a.b.size ∗ orderPre (mapOf a) (Wof a) ∗
        Cells3 (Wof a) (rest3WJ a) rest3ZJ (rest3AJ (mapOf a) a.b.size) := by
    rw [take (Wof a) (rest2WJ a) rest2ZJ (rest2AJ (mapOf a) a.b.size) T9, rest2WJ_T9, rest2ZJ_T9, rest2AJ_T9,
      taken3_eq, sepConj_assoc]
    all_goals rfl
  have e2 : Cells3 (Wof a) (rest3WJ a) rest3ZJ (rest3AJ (mapOf a) a.b.size) =
      (((Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cHoistix) ∗
        ((Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cPbuf) ∗
        ((Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cStrbuf) ∗
        zbytes (ConLecheX86.Prove.F9.ClCheck.ELM.lo a) ((mapOf a).stackHi - 8 - W_STACK_LO)) ∗
        Cells3 (Wof a) (rest4WJ a) rest4ZJ (rest4AJ (mapOf a) a.b.size) := by
    rw [take (Wof a) (rest3WJ a) rest3ZJ (rest3AJ (mapOf a) a.b.size) capOffsJ, rest3WJ_cap, rest3ZJ_cap,
      rest3AJ_cap, capJ_eq]
    all_goals rfl
  rw [e1, e2] at h
  exact h

end ConLecheX86.Compose.Bridge.FrPreSplit8J

/-! ## The axioms of what this file adds -/
