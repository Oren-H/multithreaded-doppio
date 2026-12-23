import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.M1.Layout
import ConLecheX86.M1.LinkIntern
import X86WP.Mech.Contract
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutMap

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout
open ConLecheX86.Prove.F0.LayoutMap

namespace ConLecheX86.Prove.F0.LayoutM

/-- T_APP, T_LAM, T_PI, T_GEN at the map's largest logs. -/
def lgAppM (M : LMap) (inl : Nat) : Nat := logOf (C_TAPP_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TAPP_MINLOG M.tappMaxLog
def lgLamM (M : LMap) (inl : Nat) : Nat := logOf (C_TLAM_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TLAM_MINLOG M.tlamMaxLog
def lgPiM (M : LMap) (inl : Nat) : Nat := logOf (C_TPI_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TPI_MINLOG M.tpiMaxLog
def lgGenM (M : LMap) (inl : Nat) : Nat := logOf (C_TGEN_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TGEN_MINLOG M.tgenMaxLog
/-- XMAP, PAIR and the three side tables at the map's largest logs. -/
def lgXM (M : LMap) (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_XMAP_DIVLOG) C_XMAP_MINLOG M.xmapMaxLog
def lgPairM (M : LMap) (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_PAIR_DIVLOG) C_PAIR_MINLOG M.pairMaxLog
def lgSideM (M : LMap) (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_SIDE_DIVLOG) C_SIDE_MINLOG M.sideMaxLog

/-- The empty store's image over the map: the arena (`M.arenaLimit` zero words) at `W' + M.arena`, top 1, the
three hot tables empty at the map's places with the map's logs. -/
def img0M (M : LMap) (W : BitVec 64) (inl : Nat) : StoreImg where
  ws := List.replicate M.arenaLimit 0
  top := ARENA_TOP_INIT
  limit := M.arenaLimit
  tapp := hot0 (at' W M.tapp) (lgAppM M inl)
  tlam := hot0 (at' W M.tlam) (lgLamM M inl)
  tpi := hot0 (at' W M.tpi) (lgPiM M inl)

/-- The empty T_GEN over the map. -/
def gen0M (M : LMap) (W : BitVec 64) (inl : Nat) : GenImg :=
  ⟨at' W M.tgen, lgGenM M inl, 0, hotLimit (lgGenM M inl), List.replicate (2 ^ lgGenM M inl) 0⟩

end ConLecheX86.Prove.F0.LayoutM

/-! Axiom prints: bare in this commit; guarded from its build. -/
