import ConLecheX86.Compose.Bridge.FrPreSplit
import ConLecheX86.Compose.Bridge.FrPreSplit3H
import ConLecheX86.Compose.Bridge.FrPreSplitM
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86.M1.Layout
import ConLecheX86.Prove.F10.BiInit.Defs
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F9.FrPreLCellsM
import ConLecheX86.Compose.Bridge.FrPreIdsM
import ConLecheX86.Prove.F9.FrPreWords

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store
open ConLecheX86.Prove.F0.Layout (at' nb hotLimit)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (mapOf mapOf_full)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplit3H (T9 taken3Z pw32_eq sw32_zero pow_hot w64z)
open ConLecheX86.Compose.Bridge.FrPreSplitM (rest2W rest2Z rest2A tag filter_tag rest2A_full' Cells3 take
  fr_pre_split6 hPre declPre FixOwn)
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas words64_zero hot0)
open ConLecheX86.Prove.F0.LayoutM (img0M)
open ConLecheX86.Prove.F9.ClCheck (zbytes)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK ElOut Hole top B)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Prove.F10.BiInit (BiTabs BiCells HCells RoCells)

namespace ConLecheX86.Compose.Bridge.FrPreSplit3M

/-- The words the two take, in the order of `allW`, over the map. -/
def taken3W (a : CallArgs) : List (Nat × BitVec 64) :=
  [(S_ARENA_TOP, nb ARENA_TOP_INIT), (S_ARENA_LIMIT, nb (mapOf a).arenaLimit),
   (S_TAPP_BASE, at' (Wof a) (mapOf a).tapp),
   (S_TAPP_MASK, nb ((2 ^ lgAppM (mapOf a) a.b.size - 1) * 2 ^ EL_LG_HOT)),
   (S_TAPP_SHIFT, nb (EL_SH_HOT - lgAppM (mapOf a) a.b.size)),
   (S_TAPP_LIMIT, nb (hotLimit (lgAppM (mapOf a) a.b.size))),
   (S_TLAM_BASE, at' (Wof a) (mapOf a).tlam),
   (S_TLAM_MASK, nb ((2 ^ lgLamM (mapOf a) a.b.size - 1) * 2 ^ EL_LG_HOT)),
   (S_TLAM_SHIFT, nb (EL_SH_HOT - lgLamM (mapOf a) a.b.size)),
   (S_TLAM_LIMIT, nb (hotLimit (lgLamM (mapOf a) a.b.size))),
   (S_TPI_BASE, at' (Wof a) (mapOf a).tpi),
   (S_TPI_MASK, nb ((2 ^ lgPiM (mapOf a) a.b.size - 1) * 2 ^ EL_LG_HOT)),
   (S_TPI_SHIFT, nb (EL_SH_HOT - lgPiM (mapOf a) a.b.size)),
   (S_TPI_LIMIT, nb (hotLimit (lgPiM (mapOf a) a.b.size))),
   (S_ORDER_BASE, at' (Wof a) (mapOf a).order)]

/-- The areas they take, in the order of `allAreas`, over the map. -/
def taken3A (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) :=
  [(S_BIH, S_BIH, 4 * C_BIH), (W_ORDER, M.order, 4 * M.cDecl), (W_ARENA, M.arena, 8 * M.arenaLimit),
   (W_TAPP, M.tapp, 4 * 2 ^ lgAppM M inl), (W_TLAM, M.tlam, 4 * 2 ^ lgLamM M inl),
   (W_TPI, M.tpi, 4 * 2 ^ lgPiM M inl)]

theorem rest2W_T9 (a : CallArgs) : (rest2W a).filter (fun p => inT T9 p.1) = taken3W a := by
  rfl

set_option maxRecDepth 100000 in
theorem rest2Z_T9 : rest2Z.filter (inT T9) = taken3Z := by
  decide

theorem rest2A_T9 (M : LMap) (inl : Nat) : (rest2A M inl).filter (fun p => inT T9 p.1) = taken3A M inl := by
  rfl

/-- The words left after the eight takers. -/
def rest3W (a : CallArgs) : List (Nat × BitVec 64) := (rest2W a).filter (fun p => !inT T9 p.1)

/-- The zero words left after the eight takers. -/
def rest3Z : List Nat := rest2Z.filter (fun o => !inT T9 o)

/-- The areas left after the eight takers, over the map. -/
def rest3A (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest2A M inl).filter (fun p => !inT T9 p.1)

/-! ## The two takers' premises over the map -/

variable [XHost]

def biPre (M : LMap) (W : BitVec 64) (inl : Nat) : SepProp :=
  StoreCells (at' W M.arena) W (img0M M W inl) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (W + 8192#64) (List.replicate C_BIH (0 : BitVec 32)) ∗
    ((W + 728#64) ↦₆₄ 0#64) ∗ ((W + 736#64) ↦₆₄ 0#64)

def orderPre (M : LMap) (W : BitVec 64) : SepProp :=
  ((W + BitVec.ofNat 64 S_ORDER_BASE) ↦₆₄ (W + BitVec.ofNat 64 M.order)) ∗
    ((W + BitVec.ofNat 64 S_ORDER_N) ↦ₛ List.replicate 8 (0 : BitVec 8)) ∗
    ((W + BitVec.ofNat 64 M.order) ↦ₛ List.replicate (4 * M.cDecl) (0 : BitVec 8))

/-- **`BiCells` from `biPre`, the tables' view and `RoCells`**, over the map. -/
theorem biCells_of_split (T : BiTabs) (M : LMap) (W : BitVec 64) (inl : Nat) (vi : T.V.Img)
    (ws : List (BitVec 64)) (bs : List UInt8) :
    biPre M W inl ∗ T.V.cells W vi ∗ RoCells ws bs ⊢
      BiCells T (at' W M.arena) W (img0M M W inl) vi (List.replicate C_BIH (0 : BitVec 32)) 0#64 0#64 ws bs := by
  simp only [biPre, BiCells, HCells]
  try simp only [pw32_eq]
  exact Entails.of_eq (by ac_rfl)

set_option maxRecDepth 100000 in
omit [XHost] in
theorem taken3_eq (a : CallArgs) :
    Cells3 (Wof a) (taken3W a) taken3Z (taken3A (mapOf a) a.b.size) =
      biPre (mapOf a) (Wof a) a.b.size ∗ orderPre (mapOf a) (Wof a) := by
  simp only [Cells3, taken3W, taken3Z, taken3A, cellsAt, zeroAreas, List.map_cons, List.map_nil, sepConj_emp,
    biPre, orderPre, StoreCells, HotCells, img0M, hot0, HotImg.n, sw32_zero, words64_zero, w64z, pow_hot]
  simp only [at', nb,
    S_ARENA_TOP, S_ARENA_LIMIT, S_TAPP_BASE, S_TAPP_MASK, S_TAPP_SHIFT, S_TAPP_COUNT, S_TAPP_LIMIT,
    S_TLAM_BASE, S_TLAM_MASK, S_TLAM_SHIFT, S_TLAM_COUNT, S_TLAM_LIMIT,
    S_TPI_BASE, S_TPI_MASK, S_TPI_SHIFT, S_TPI_COUNT, S_TPI_LIMIT, S_ORDER_BASE, S_ORDER_N, S_BIH,
    EL_SH_HOT, BitVec.ofNat_eq_ofNat]
  ac_rfl

theorem fr_pre_split8 (a : CallArgs) (hok : ElOK a) (R : SepProp) :
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ElOut a ∗ zbytes (Wof a + 4096#64) 2093048 ∗
        Hole a ∗ R ⊢
      ownCells (mapOf a) (Wof a) ∗ hPre (mapOf a) (Wof a) ∗ (idWords (mapOf a) (Wof a) ∗ idBytes (mapOf a) (Wof a)) ∗
        declPre (mapOf a) (Wof a) ∗ Words (Wof a) 0#64 a.pins (BitVec.ofNat 64 a.pb.size) 0#64 0#64 ∗ FixOwn a ∗
        biPre (mapOf a) (Wof a) a.b.size ∗ orderPre (mapOf a) (Wof a) ∗
        (Cells3 (Wof a) (rest3W a) rest3Z (rest3A (mapOf a) a.b.size) ∗ anyHeap) ∗ R := by
  refine entails_trans (fr_pre_split6 a hok R) (Entails.of_eq ?_)
  rw [take (Wof a) (rest2W a) rest2Z (rest2A (mapOf a) a.b.size) T9, rest2W_T9, rest2Z_T9, rest2A_T9, taken3_eq]
  simp only [rest3W, rest3Z, rest3A, sepConj_assoc]

end ConLecheX86.Compose.Bridge.FrPreSplit3M

/-! ## The axioms of what this file adds -/


/-! Axiom prints: bare in this commit; guarded from its build. -/
