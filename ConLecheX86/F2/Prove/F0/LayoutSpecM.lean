import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutFacts
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.Hand.Prove.F0.LogOf
import ConLecheX86.F2.Prove.F0.TappLimit
import ConLecheX86.Hand.Prove.F0.FirstHomes

open Kraken.X64

open ConLecheX86.Prove.Store
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (xOf logOf hotLimit hot0 at')
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Prove.F0.LayoutM

def lgXM (M : LMap) (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_XMAP_DIVLOG) C_XMAP_MINLOG M.xmapMaxLog

def lgPairM (M : LMap) (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_PAIR_DIVLOG) C_PAIR_MINLOG M.pairMaxLog

/-- The empty store's image over the map (second form): `M.arenaLimit` zero units at `W' + M.arena`, top
`ARENA_TOP_INIT`, the three hot tables empty at the map's places with the map's logs (T_APP's limit `tappLimit`) and the ranges of their first homes. -/
def img0M (M : LMap) (W : BitVec 64) (inl : Nat) : StoreImg2 where
  us := List.replicate M.arenaLimit 0
  top := ARENA_TOP_INIT
  limit := M.arenaLimit
  tapp := ConLecheX86.F2.Prove.F0.TappLimit.tapp0 (at' W M.tapp) (lgAppM M.toLMap inl) (ConLecheX86.Hand.Prove.F0.FirstHomes.nearApp M inl)
  tlam := hot0 (at' W M.tlam) (lgLamM M.toLMap inl) (ConLecheX86.Hand.Prove.F0.FirstHomes.fstLam M inl)
  tpi := hot0 (at' W M.tpi) (lgPiM M.toLMap inl) (ConLecheX86.Hand.Prove.F0.FirstHomes.fstPi M inl)
  fl := 0
  old := ConLecheX86.Model.Store.empty2 M.arenaLimit

/-- The empty T_GEN over the map. -/
def gen0M (M : LMap) (W : BitVec 64) (inl : Nat) : GenImg :=
  ⟨at' W M.tgen, lgGenM M.toLMap inl, 0, hotLimit (lgGenM M.toLMap inl),
    List.replicate (2 ^ lgGenM M.toLMap inl) 0, ConLecheX86.Hand.Prove.F0.FirstHomes.flgGen M inl⟩

/-! ## The side tables T2M and T1M: logs and limits (`S_T2M_LIMIT`, `S_T1M_LIMIT`) -/

def lgT2M (M : LMap) (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_T2M_DIVLOG) C_T2M_MINLOG M.t2mMaxLog

/-- T1M's log over the map: sized as T2M with T2M's rows (full path 377-388) and the map's T1M largest log; at the
small map the text's fixed `2^C_T1M_SM_LOG` (886-887); `lgT1M_small`. -/
def lgT1M (M : LMap) (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_T2M_DIVLOG) C_T2M_MINLOG M.t1mMaxLog

/-- A side table's limit at log `lg`: `cap - (cap >> EL_LOAD_SHIFT)` with `cap = 2^lg` (full 367-369, 396-398;
small 876-878, 892-894). -/
def limOf (lg : Nat) : Nat := 2 ^ lg - 2 ^ lg / 2 ^ EL_LOAD_SHIFT

theorem limOf_eq_hotLimit : limOf = hotLimit := rfl

def _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.lim2 (M : LMap) (inLen : Nat) : Lim2 :=
  ⟨limOf (lgT1M M inLen), limOf (lgT2M M inLen)⟩

/-- The small map's T2M log is the text's fixed `C_T2M_SM_SZLOG`, for every input length. -/
theorem lgT2M_small (L inl : Nat) : lgT2M (small L) inl = C_T2M_SM_SZLOG := by
  show logOf (xOf inl / 2 ^ C_T2M_DIVLOG) C_T2M_MINLOG C_T2M_SM_SZLOG = C_T2M_SM_SZLOG
  exact ConLecheX86.Hand.Prove.F0.LogOf.logOf_of_le _ _ _ (by decide) (by decide)

/-- The small map's T1M log is the text's fixed `C_T1M_SM_LOG`, for every input length. -/
theorem lgT1M_small (L inl : Nat) : lgT1M (small L) inl = C_T1M_SM_LOG := by
  have e : C_T2M_MINLOG = C_T1M_SM_LOG := by decide
  have h := ConLecheX86.Prove.F0.Layout.logOf_range (xOf inl / 2 ^ C_T2M_DIVLOG) C_T2M_MINLOG C_T1M_SM_LOG
    (by decide) (by decide)
  show logOf (xOf inl / 2 ^ C_T2M_DIVLOG) C_T2M_MINLOG C_T1M_SM_LOG = C_T1M_SM_LOG
  omega

end ConLecheX86.F2.Prove.F0.LayoutM
