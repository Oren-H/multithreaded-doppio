import ConLecheX86.Hand.PinTie.KRfl
import ConLecheX86.F2.Compose.Bridge.FrPreSplitJ
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.FrPost.SideShare
import ConLecheX86.F2.Prove.F9.FrPreLCellsM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT T3 T6)
open ConLecheX86.Compose.Bridge.FrPreSplitM (takenA taken2A)
open ConLecheX86.Compose.Bridge.FrPreSplitJ (frOffsJ)
open ConLecheX86.F2.Compose.Bridge.FrPreSplitJ (allAreasJ)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Compose.Bridge.FrPreSplit (takenZ taken2Z)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3 take takenW taken_eq hPre declPre)

namespace ConLecheX86.F2.Compose.Bridge.FrPreSplit6J
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The first three takers (`T3`) -/

def restWJ (a : CallArgs) : List (Nat × BitVec 64) :=
  (ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.allWJ a).filter (fun p => !inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ p.1)

def restZJ : List Nat := ConLecheX86.F2.Prove.F9.ClCheck.ELJ.zeroOffsJ.filter (fun o => !inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ o)

def restAJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (allAreasJ M inl).filter (fun p => !inT frOffsJ p.1)

theorem restJ_eq (a : CallArgs) :
    ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.RestJ a = Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (restWJ a) restZJ (restAJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) :=
  rfl

#kernel_rfl restWJ_T3_fn (fun (a : CallArgs) => (restWJ a).filter (fun p => inT T3 p.1))
  (fun (a : CallArgs) => takenW (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.capM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size))

theorem restWJ_T3 (a : CallArgs) :
    (restWJ a).filter (fun p => inT T3 p.1) = takenW (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.capM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) := congrFun restWJ_T3_fn a

#kernel_rfl restZJ_T3_fn (restZJ.filter (inT T3))
  (takenZ)

theorem restZJ_T3 : restZJ.filter (inT T3) = takenZ := restZJ_T3_fn

#kernel_rfl restAJ_T3_fn (fun (M : LMap) (inl : Nat) => (restAJ M inl).filter (fun p => inT T3 p.1))
  (fun (M : LMap) (inl : Nat) => takenA M.toLMap)

theorem restAJ_T3 (M : LMap) (inl : Nat) :
    (restAJ M inl).filter (fun p => inT T3 p.1) = takenA M.toLMap := congrFun (congrFun restAJ_T3_fn M) inl

/-- The words left after the frame and `T3`. -/
def rest1WJ (a : CallArgs) : List (Nat × BitVec 64) := (restWJ a).filter (fun p => !inT T3 p.1)

/-- The zero words left after the frame and `T3`. -/
def rest1ZJ : List Nat := restZJ.filter (fun o => !inT T3 o)

def rest1AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (restAJ M inl).filter (fun p => !inT T3 p.1)

/-! ## The next three takers (`T6`) -/

#kernel_rfl rest1WJ_T6_fn (fun (a : CallArgs) => (rest1WJ a).filter (fun p => inT T6 p.1))
  (fun (a : CallArgs) => ConLecheX86.F2.Compose.Bridge.FrPreSplitM.taken2W a)

theorem rest1WJ_T6 (a : CallArgs) :
    (rest1WJ a).filter (fun p => inT T6 p.1) = ConLecheX86.F2.Compose.Bridge.FrPreSplitM.taken2W a := congrFun rest1WJ_T6_fn a

#kernel_rfl rest1ZJ_T6_fn (rest1ZJ.filter (inT T6))
  (taken2Z)

theorem rest1ZJ_T6 : rest1ZJ.filter (inT T6) = taken2Z := rest1ZJ_T6_fn

#kernel_rfl rest1AJ_T6_fn (fun (M : LMap) (inl : Nat) => (rest1AJ M inl).filter (fun p => inT T6 p.1))
  (fun (M : LMap) (inl : Nat) => taken2A M.toLMap)

theorem rest1AJ_T6 (M : LMap) (inl : Nat) :
    (rest1AJ M inl).filter (fun p => inT T6 p.1) = taken2A M.toLMap := congrFun (congrFun rest1AJ_T6_fn M) inl

def rest15WJ (a : CallArgs) : List (Nat × BitVec 64) := (rest1WJ a).filter (fun p => !inT T6 p.1)

def rest15ZJ : List Nat := rest1ZJ.filter (fun o => !inT T6 o)

def rest15AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest1AJ M inl).filter (fun p => !inT T6 p.1)

/-- The share's offsets and tags. -/
def T21 : List Nat :=
  [ConLecheX86.F2.Model.Layout.S_T2M_BASE,
   ConLecheX86.F2.Model.Layout.S_T2M_MASK,
   ConLecheX86.F2.Model.Layout.S_T2M_SHIFT,
   ConLecheX86.F2.Model.Layout.S_T2M_LIMIT,
   ConLecheX86.F2.Model.Layout.S_T1M_BASE,
   ConLecheX86.F2.Model.Layout.S_T1M_MASK,
   ConLecheX86.F2.Model.Layout.S_T1M_SHIFT,
   ConLecheX86.F2.Model.Layout.S_T1M_LIMIT,
   ConLecheX86.F2.Model.Layout.S_T2M_COUNT,
   ConLecheX86.F2.Model.Layout.S_T1M_COUNT,
   ConLecheX86.F2.Model.Layout.W_T2M,
   ConLecheX86.F2.Model.Layout.W_T1M, ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.T1B_TAG,
   ConLecheX86.F2.Model.Layout.S_IR_K48]

#kernel_rfl rest15WJ_T21_fn (fun (a : CallArgs) => (rest15WJ a).filter (fun p => inT T21 p.1))
  (fun (a : CallArgs) => ConLecheX86.F2.Compose.FrPost.sideWordsT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size)

theorem rest15WJ_T21 (a : CallArgs) :
    (rest15WJ a).filter (fun p => inT T21 p.1) = ConLecheX86.F2.Compose.FrPost.sideWordsT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size := congrFun rest15WJ_T21_fn a

#kernel_rfl rest15ZJ_T21_fn (rest15ZJ.filter (inT T21))
  (ConLecheX86.F2.Compose.FrPost.sideZerosT)

theorem rest15ZJ_T21 : rest15ZJ.filter (inT T21) = ConLecheX86.F2.Compose.FrPost.sideZerosT := rest15ZJ_T21_fn

#kernel_rfl rest15AJ_T21_fn (fun (M : LMap) (inl : Nat) => ((rest15AJ M inl).filter (fun p => inT T21 p.1)).map Prod.snd)
  (fun (M : LMap) (inl : Nat) => ConLecheX86.F2.Compose.FrPost.sideAreasT M inl)

theorem rest15AJ_T21 (M : LMap) (inl : Nat) :
    ((rest15AJ M inl).filter (fun p => inT T21 p.1)).map Prod.snd = ConLecheX86.F2.Compose.FrPost.sideAreasT M inl := congrFun (congrFun rest15AJ_T21_fn M) inl

/-- The words left after the frame, the six takers and the side tables' share. -/
def rest2WJ (a : CallArgs) : List (Nat × BitVec 64) := (rest15WJ a).filter (fun p => !inT T21 p.1)

/-- The zero words left after the frame, the six takers and the side tables' share. -/
def rest2ZJ : List Nat := rest15ZJ.filter (fun o => !inT T21 o)

def rest2AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest15AJ M inl).filter (fun p => !inT T21 p.1)

variable [XHost]

theorem restJ_split6 (a : CallArgs) :
    ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.RestJ a =
      ownCells (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗ hPre (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗
        (idWords (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.capM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) ∗ idBytes (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a)) ∗
        declPre (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗ Words (ConLecheX86.Prove.F9.ClCheck.Wof a) 0#64 0#64 0#64 0#64 0#64 ∗
        ConLecheX86.F2.Compose.Bridge.FrPreSplitM.FixOwn a ∗
        ConLecheX86.F2.Compose.FrPost.SideLay (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size ∗
        Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest2WJ a) rest2ZJ (rest2AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) := by
  rw [restJ_eq, take (ConLecheX86.Prove.F9.ClCheck.Wof a) (restWJ a) restZJ (restAJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) T3, restWJ_T3, restZJ_T3, restAJ_T3,
    taken_eq]
  have e1 : Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) ((restWJ a).filter (fun p => !inT T3 p.1)) (restZJ.filter (fun o => !inT T3 o))
      ((restAJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size).filter (fun p => !inT T3 p.1)) =
      Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest1WJ a) rest1ZJ (rest1AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) := rfl
  rw [e1, take (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest1WJ a) rest1ZJ (rest1AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) T6, rest1WJ_T6, rest1ZJ_T6, rest1AJ_T6,
    ConLecheX86.F2.Compose.Bridge.FrPreSplitM.taken2_eq]
  have e2 : Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) ((rest1WJ a).filter (fun p => !inT T6 p.1)) (rest1ZJ.filter (fun o => !inT T6 o))
      ((rest1AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size).filter (fun p => !inT T6 p.1)) =
      Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest15WJ a) rest15ZJ (rest15AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) := rfl
  have e3 : Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest15WJ a) rest15ZJ (rest15AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) =
      ConLecheX86.F2.Compose.FrPost.SideLay (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size ∗
        Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest2WJ a) rest2ZJ (rest2AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) := by
    rw [take (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest15WJ a) rest15ZJ (rest15AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) T21]
    unfold Cells3
    rw [rest15WJ_T21, rest15ZJ_T21, rest15AJ_T21]
    rfl
  rw [e2, e3]
  simp only [sepConj_assoc]

omit [XHost] in
/-- The factors of `fr_pre_split6J`, reassociated (variables only): the side tables' share beside the frame. -/
theorem ac6 (F o h i d w x S C H A R : SepProp) :
    F ∗ ((o ∗ h ∗ i ∗ d ∗ w ∗ x ∗ S ∗ C) ∗ H) ∗ A ∗ R = F ∗ S ∗ (o ∗ h ∗ i ∗ d ∗ w ∗ x ∗ (C ∗ H)) ∗ A ∗ R := by
  ac_rfl

theorem fr_pre_split6J (a : CallArgs) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (R : SepProp) :
    ((ConLecheX86.Prove.F9.ClCheck.Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
        ((ConLecheX86.Prove.F9.ClCheck.Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
        ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElOut a ∗
        zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 4096#64) 2093016 ∗ ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.HoleR a ∗ R ⊢
      ConLecheX86.F2.Compose.FrPost.FrameJ.FrLayoutJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size (ConLecheX86.Prove.F9.ClCheck.Lof a) ∗
        ConLecheX86.F2.Compose.FrPost.SideLay (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size ∗
        (ownCells (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗ hPre (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗
          (idWords (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.capM (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) ∗ idBytes (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a)) ∗
          declPre (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗ Words (ConLecheX86.Prove.F9.ClCheck.Wof a) 0#64 0#64 0#64 0#64 0#64 ∗
          ConLecheX86.F2.Compose.Bridge.FrPreSplitM.FixOwn a ∗
          (Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (rest2WJ a) rest2ZJ (rest2AJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) ∗
            ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.HsatLo (ConLecheX86.Prove.F9.ClCheck.Wof a))) ∗ anyHeap ∗ R := by
  have h := ConLecheX86.F2.Compose.Bridge.FrPreSplitJ.frame_splitJ a hok R
  rw [restJ_split6 a, ac6] at h
  exact h

end ConLecheX86.F2.Compose.Bridge.FrPreSplit6J
