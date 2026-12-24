import ConLecheX86.Compose.Bridge.FrPreSplit8J
import ConLecheX86.Hand.PinTie.KRfl
import ConLecheX86.F2.Compose.Bridge.FrPreSplit6J
import ConLecheX86.F2.Compose.Bridge.FrPreSplit3M
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt zeroAreas)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit3H (T9)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit3M (taken3A)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit6J (rest2AJ)
open ConLecheX86.Compose.Bridge.FrPreSplit8J (capOffsJ)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Compose.Bridge.FrPreSplitM (take hPre declPre)

namespace ConLecheX86.F2.Compose.Bridge.FrPreSplit8J
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The two T9 takers -/

#kernel_rfl rest2WJ_T9_fn (fun (a : CallArgs) => (ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest2WJ a).filter (fun p => inT T9 p.1))
  (fun (a : CallArgs) => ConLecheX86.F2.Compose.Bridge.FrPreSplit3M.taken3W a)

theorem rest2WJ_T9 (a : CallArgs) :
    (ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest2WJ a).filter (fun p => inT T9 p.1) =
      ConLecheX86.F2.Compose.Bridge.FrPreSplit3M.taken3W a := congrFun rest2WJ_T9_fn a

#kernel_rfl rest2ZJ_T9_fn (ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest2ZJ.filter (inT T9))
  (ConLecheX86.F2.Compose.Bridge.FrPreSplit3M.taken3ZR)

theorem rest2ZJ_T9 :
    ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest2ZJ.filter (inT T9) = ConLecheX86.F2.Compose.Bridge.FrPreSplit3M.taken3ZR := rest2ZJ_T9_fn

#kernel_rfl rest2AJ_T9_fn (fun (M : LMap) (inl : Nat) => (rest2AJ M inl).filter (fun p => inT T9 p.1))
  (fun (M : LMap) (inl : Nat) => taken3A M inl)

theorem rest2AJ_T9 (M : LMap) (inl : Nat) :
    (rest2AJ M inl).filter (fun p => inT T9 p.1) = taken3A M inl := congrFun (congrFun rest2AJ_T9_fn M) inl

/-- The words left after the frame and the eight takers. -/
def rest3WJ (a : CallArgs) : List (Nat × BitVec 64) :=
  (ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest2WJ a).filter (fun p => !inT T9 p.1)

/-- The zero words left after the frame and the eight takers. -/
def rest3ZJ : List Nat := ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest2ZJ.filter (fun o => !inT T9 o)

def rest3AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest2AJ M inl).filter (fun p => !inT T9 p.1)

/-! ## The three size words and the stack area -/

#kernel_rfl rest3WJ_cap_fn (fun (a : CallArgs) => (rest3WJ a).filter (fun p => inT capOffsJ p.1))
  (fun (a : CallArgs) => [(S_HOISTIX_BYTES, nb (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).hoistBytes), (S_PBUF_BYTES, nb (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cPbuf),
        (S_STRBUF_BYTES, nb (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf)])

theorem rest3WJ_cap (a : CallArgs) :
    (rest3WJ a).filter (fun p => inT capOffsJ p.1) =
      [(S_HOISTIX_BYTES, nb (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).hoistBytes), (S_PBUF_BYTES, nb (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cPbuf),
        (S_STRBUF_BYTES, nb (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf)] := congrFun rest3WJ_cap_fn a

#kernel_rfl rest3ZJ_cap_fn (rest3ZJ.filter (inT capOffsJ))
  (([] : List Nat))

theorem rest3ZJ_cap : rest3ZJ.filter (inT capOffsJ) = [] := rest3ZJ_cap_fn

#kernel_rfl rest3AJ_cap_fn (fun (M : LMap) (inl : Nat) => (rest3AJ M inl).filter (fun p => inT capOffsJ p.1))
  (fun (M : LMap) (inl : Nat) => [(W_STACK_LO, W_STACK_LO, M.stackHi - 8 - W_STACK_LO)])

/-- The stack area is the last pick's one area. -/
theorem rest3AJ_cap (M : LMap) (inl : Nat) :
    (rest3AJ M inl).filter (fun p => inT capOffsJ p.1) = [(W_STACK_LO, W_STACK_LO, M.stackHi - 8 - W_STACK_LO)] := congrFun (congrFun rest3AJ_cap_fn M) inl

/-- The words left after the last pick. -/
def rest4WJ (a : CallArgs) : List (Nat × BitVec 64) := (rest3WJ a).filter (fun p => !inT capOffsJ p.1)

/-- The zero words left after the last pick. -/
def rest4ZJ : List Nat := rest3ZJ.filter (fun o => !inT capOffsJ o)

def rest4AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest3AJ M inl).filter (fun p => !inT capOffsJ p.1)

variable [XHost]

omit [XHost] in
theorem capJ_eq (a : CallArgs) :
    Cells3 (Wof a) [(S_HOISTIX_BYTES, nb (mapOf a).hoistBytes), (S_PBUF_BYTES, nb (mapOf a).cPbuf),
        (S_STRBUF_BYTES, nb (mapOf a).cStrbuf)] []
        [(W_STACK_LO, W_STACK_LO, (mapOf a).stackHi - 8 - W_STACK_LO)] =
      ((Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).hoistBytes) ∗
        ((Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cPbuf) ∗
        ((Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cStrbuf) ∗
        zbytes (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) ((mapOf a).stackHi - 8 - W_STACK_LO) := by
  simp only [Cells3, cellsAt, zeroAreas, List.map_nil, List.map_cons, zbytes, emp_sepConj, sepConj_emp,
    sepConj_assoc, S_HOISTIX_BYTES, S_PBUF_BYTES, S_STRBUF_BYTES, nb, BitVec.ofNat_eq_ofNat]
  all_goals rfl

theorem fr_pre_split9J (a : CallArgs) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (R : SepProp) :
    ((ConLecheX86.Prove.F9.ClCheck.Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
        ((ConLecheX86.Prove.F9.ClCheck.Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
        ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElOut a ∗
        zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 4096#64) 2093032 ∗ ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.HoleR a ∗ R ⊢
      ConLecheX86.F2.Compose.FrPost.FrameJ.FrLayoutJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size (ConLecheX86.Prove.F9.ClCheck.Lof a) ∗
        ConLecheX86.F2.Compose.FrPost.SideLay (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size ∗
        (ownCells (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗ hPre (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗
          (idWords (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.capM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) ∗ idBytes (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a)) ∗
          declPre (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗ Words (ConLecheX86.Prove.F9.ClCheck.Wof a) 0#64 0#64 0#64 0#64 0#64 ∗
          ConLecheX86.F2.Compose.Bridge.FrPreSplitM.FixOwn a ∗
          ConLecheX86.F2.Compose.Bridge.FrPreSplit3M.biPre (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size ∗
          ConLecheX86.Compose.Bridge.FrPreSplit3M.orderPre (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗
          (((ConLecheX86.Prove.F9.ClCheck.Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).hoistBytes) ∗
            ((ConLecheX86.Prove.F9.ClCheck.Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cPbuf) ∗
            ((ConLecheX86.Prove.F9.ClCheck.Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf) ∗
            zbytes (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi - 8 - W_STACK_LO)) ∗
          Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest4WJ a) rest4ZJ (rest4AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size)) ∗ anyHeap ∗ R := by
  have h := ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.fr_pre_split6J a hok R
  have e1 : Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest2WJ a)
        ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest2ZJ (rest2AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) ∗
        ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.HsatLo (ConLecheX86.Prove.F9.ClCheck.Wof a) =
      ConLecheX86.F2.Compose.Bridge.FrPreSplit3M.biPre (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size ∗
        ConLecheX86.Compose.Bridge.FrPreSplit3M.orderPre (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗
        Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest3WJ a) rest3ZJ (rest3AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) := by
    rw [take (ConLecheX86.Prove.F9.ClCheck.Wof a) (ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest2WJ a)
      ConLecheX86.F2.Compose.Bridge.FrPreSplit6J.rest2ZJ (rest2AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) T9, rest2WJ_T9, rest2ZJ_T9,
      rest2AJ_T9, ConLecheX86.Compose.Bridge.FrPreSplitJ.swap3, ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.HsatLo,
      ConLecheX86.F2.Compose.Bridge.FrPreSplit3M.taken3_eq, sepConj_assoc]
    all_goals rfl
  have e2 : Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest3WJ a) rest3ZJ (rest3AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) =
      (((ConLecheX86.Prove.F9.ClCheck.Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).hoistBytes) ∗
            ((ConLecheX86.Prove.F9.ClCheck.Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cPbuf) ∗
            ((ConLecheX86.Prove.F9.ClCheck.Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).cStrbuf) ∗
            zbytes (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi - 8 - W_STACK_LO)) ∗
        Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest4WJ a) rest4ZJ (rest4AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) := by
    rw [take (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest3WJ a) rest3ZJ (rest3AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) capOffsJ, rest3WJ_cap, rest3ZJ_cap,
      rest3AJ_cap, capJ_eq]
    all_goals rfl
  rw [e1, e2] at h
  exact h

end ConLecheX86.F2.Compose.Bridge.FrPreSplit8J
