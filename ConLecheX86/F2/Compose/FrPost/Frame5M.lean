import ConLecheX86.Compose.FrPost.Frame
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.Hand.Prove.F0.X2Words

open Kraken.X64

open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Prove.F0.LayoutM (lgSideM)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F0.LayoutM (lgPairM)

namespace ConLecheX86.F2.Compose.FrPostM

def frWords5 (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_XMAP_BASE, at' W M.xmap),
   (S_XMAP_MASK, BitVec.ofNat 64 ((2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgXM M inl - 1) * 2 ^ EL_LG_GEN)),
   (S_XMAP_SHIFT, ConLecheX86.Hand.Prove.F0.X2Words.xmapWordM M inl),
   (S_XMAP_LIMIT, BitVec.ofNat 64 (2 ^ ConLecheX86.F2.Prove.F0.LayoutM.lgXM M inl / 2)),
   (S_PAIR_BASE, at' W M.pair),
   (S_PAIR_MASK, BitVec.ofNat 64 ((2 ^ lgPairM M inl - 1) * 2 ^ EL_LG_PAIR)),
   (S_PAIR_SHIFT, BitVec.ofNat 64 (EL_SH_PAIR - lgPairM M inl)),
   (S_RULET_MASK, BitVec.ofNat 64 ((2 ^ lgSideM M.toLMap inl - 1) * 2 ^ EL_LG_SIDE)),
   (S_RULET_SHIFT, BitVec.ofNat 64 (EL_SH_SIDE - lgSideM M.toLMap inl)),
   (S_LEQV_MASK, BitVec.ofNat 64 ((2 ^ lgSideM M.toLMap inl - 1) * 2 ^ EL_LG_SIDE)),
   (S_LEQV_SHIFT, BitVec.ofNat 64 (EL_SH_SIDE - lgSideM M.toLMap inl)),
   (S_RULET_BASE, at' W M.rulet), (S_LEQV_BASE, at' W M.leqv),
   (S_XREC_BASE, at' W M.xrec), (S_XREC_TOP, BitVec.ofNat 64 1), (S_WALK_BASE, at' W M.walk),
   (S_OVLREC_TOP, at' W W_OVLREC), (S_OVLREC_BASE, at' W W_OVLREC), (S_OVL_BASE, at' W W_OVL),
   (S_OVLMAP_BASE, at' W W_OVLMAP),
   (S_IB_BASE, at' W M.ib), (S_IB_TOP, at' W M.ib), (S_IB_LIMIT, at' W (M.ib + M.cIb)),
   (S_PN_BASE, at' W W_PN),
   (S_ENV_BASE, at' W M.env), (S_ENV_LIMIT, at' W (M.env + M.cEnv)),
   (S_ENV_TOP, at' W (M.env + EL_ENV_FIRST))]

def frZeroWords : List Nat :=
  [S_IR_TOP, S_IR_K, S_IR_ONE, S_ILIFT_TOP, S_ILIFT_K, S_OVL_N, S_XMAP_COUNT, S_PN_SLOT, S_PN_SLOT + 8, S_EAGER]

set_option maxRecDepth 100000 in
theorem frZeroWords_eq :
    frZeroWords = [S_IR_TOP, S_IR_K, S_IR_ONE, S_ILIFT_TOP, S_ILIFT_K, S_OVL_N, S_XMAP_COUNT,
      S_PN_SLOT, S_PN_SLOT + 8, S_EAGER] := by
  decide

end ConLecheX86.F2.Compose.FrPostM
