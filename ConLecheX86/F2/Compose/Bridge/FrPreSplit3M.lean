import ConLecheX86.Compose.Bridge.FrPreSplit3M
import ConLecheX86.F2.Compose.Bridge.FrPreSplitM
import ConLecheX86.F2.Compose.Bridge.FrPreSplit3H
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F0.BindIdx

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb hotLimit cellsAt zeroAreas hot0)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM)
open ConLecheX86.F2.Prove.F0.LayoutM (img0M)
open ConLecheX86.F2.Prove.F0.TappLimit (tappLimit tapp0)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf)
open ConLecheX86.Compose.Bridge.FrPreSplit3H (pw32_eq sw32_zero w64z)
open ConLecheX86.F2.Compose.Bridge.FrPreSplit3H (T9)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3)
open ConLecheX86.Compose.Bridge.FrPreSplit3M (orderPre)
open ConLecheX86.Prove.Store (StoreCells2 HotCellsApp2 HotCells HotImg.n HotCellsLam2 HotCellsPi2)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs BiCells)
open ConLecheX86.Prove.F10.BiInit (HCells RoCells)

namespace ConLecheX86.F2.Compose.Bridge.FrPreSplit3M
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

def taken3W (a : CallArgs) : List (Nat × BitVec 64) :=
  [(S_ARENA_TOP, nb ARENA_TOP_INIT), (S_ARENA_LIMIT, nb (mapOf a).arenaLimit),
   (S_TAPP_BASE, at' (Wof a) (mapOf a).tapp),
   (S_TAPP_MASK, nb ((2 ^ lgAppM (mapOf a).toLMap a.b.size - 1) * 2 ^ EL_LG_HOT)),
   (S_TAPP_SHIFT, nb (ConLecheX86.Hand.Prove.F0.FirstHomes.nearApp (mapOf a) a.b.size)),
   (S_TAPP_LIMIT, nb (tappLimit (lgAppM (mapOf a).toLMap a.b.size))),
   (S_TAPP_ROOM, nb (tappLimit (lgAppM (mapOf a).toLMap a.b.size))),
   (S_TLAM_BASE, at' (Wof a) (mapOf a).tlam),
   (S_TLAM_MASK, nb ((2 ^ lgLamM (mapOf a).toLMap a.b.size - 1) * 2 ^ EL_LG_HOT)),
   (S_TLAM_SHIFT, nb (ConLecheX86.Hand.Prove.F0.FirstHomes.fstLam (mapOf a) a.b.size)),
   (S_TLAM_LIMIT, nb (hotLimit (lgLamM (mapOf a).toLMap a.b.size))),
   (S_TLAM_ROOM, nb (hotLimit (lgLamM (mapOf a).toLMap a.b.size))),
   (S_TPI_BASE, at' (Wof a) (mapOf a).tpi),
   (S_TPI_MASK, nb ((2 ^ lgPiM (mapOf a).toLMap a.b.size - 1) * 2 ^ EL_LG_HOT)),
   (S_TPI_SHIFT, nb (ConLecheX86.Hand.Prove.F0.FirstHomes.fstPi (mapOf a) a.b.size)),
   (S_TPI_LIMIT, nb (hotLimit (lgPiM (mapOf a).toLMap a.b.size))),
   (S_TPI_ROOM, nb (hotLimit (lgPiM (mapOf a).toLMap a.b.size))),
   (S_ORDER_BASE, at' (Wof a) (mapOf a).order),
   (S_TAPP_MASKI, nb (2 ^ lgAppM (mapOf a).toLMap a.b.size - 1)),
   (S_TAPP_CAP, nb (tappLimit (lgAppM (mapOf a).toLMap a.b.size))),
   (S_TLAM_MASKI, nb (2 ^ lgLamM (mapOf a).toLMap a.b.size - 1)), (S_TLAM_CAP, nb (2 ^ lgLamM (mapOf a).toLMap a.b.size)),
   (S_TPI_MASKI, nb (2 ^ lgPiM (mapOf a).toLMap a.b.size - 1)), (S_TPI_CAP, nb (2 ^ lgPiM (mapOf a).toLMap a.b.size)),
   (ConLecheX86.F2.Prove.F0.LayoutJoinM.S_ARENA_LIMIT_APP, nb ((mapOf a).arenaLimit - 3))]

def taken3ZR : List Nat :=
  [728, 736, ConLecheX86.Model.Layout.S_ORDER_N]

def taken3A (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) :=
  [(S_BIH, S_BIH, 4 * C_BIH), (W_ORDER, M.order, 4 * M.cDecl), (W_ARENA, M.arena, 2 ^ EL_UNIT_SHIFT * M.arenaLimit),
   (W_TAPP, M.tapp, 4 * 2 ^ lgAppM M.toLMap inl), (W_TLAM, M.tlam, 4 * 2 ^ lgLamM M.toLMap inl),
   (W_TPI, M.tpi, 4 * 2 ^ lgPiM M.toLMap inl)]

variable [XHost]

def biPre (M : LMap) (W : BitVec 64) (inl : Nat) : SepProp :=
  StoreCells2 (at' W M.arena) W (img0M M W inl) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (W + 8192#64) (List.replicate C_BIH (0 : BitVec 32)) ∗
    ((W + 728#64) ↦₆₄ 0#64) ∗ ((W + 736#64) ↦₆₄ 0#64)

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
    Cells3 (Wof a) (taken3W a) taken3ZR (taken3A (mapOf a) a.b.size) ∗ ((Wof a + 2360#64) ↦₃₂ 0xF000#32) =
      biPre (mapOf a) (Wof a) a.b.size ∗ orderPre (mapOf a).toLMap (Wof a) := by
  have u4 : (2 : Nat) ^ EL_UNIT_SHIFT = 4 := by decide
  have h4 : (2 : Nat) ^ EL_LG_HOT = 4 := by decide
  simp only [Cells3, taken3W, taken3ZR, taken3A, cellsAt, zeroAreas, List.map_cons, List.map_nil, sepConj_emp,
    biPre, orderPre, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells, img0M, hot0, tapp0, HotImg.n, pw32_eq, sw32_zero, w64z, u4, h4]
  simp only [at', nb,
    S_ARENA_TOP, S_ARENA_LIMIT, S_TAPP_BASE, S_TAPP_MASK, S_TAPP_SHIFT, S_TAPP_LIMIT,
    S_TLAM_BASE, S_TLAM_MASK, S_TLAM_SHIFT, S_TLAM_LIMIT,
    S_TPI_BASE, S_TPI_MASK, S_TPI_SHIFT, S_TPI_LIMIT, S_ORDER_BASE, S_TAPP_MASKI, S_TAPP_CAP, S_BIH, S_TAPP_ROOM,
    S_TLAM_MASKI, S_TLAM_CAP, S_TPI_MASKI, S_TPI_CAP,
    ConLecheX86.F2.Prove.F0.LayoutJoinM.S_ARENA_LIMIT_APP,
    Nat.sub_zero,
    S_TLAM_ROOM, S_TPI_ROOM, ConLecheX86.Model.Layout.S_ORDER_N, ConLecheX86.Model.Layout.S_ORDER_BASE,
    BitVec.ofNat_eq_ofNat]
  ac_rfl

end ConLecheX86.F2.Compose.Bridge.FrPreSplit3M
