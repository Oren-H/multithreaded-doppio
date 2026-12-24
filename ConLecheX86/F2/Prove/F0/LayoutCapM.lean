import ConLecheX86.Hand.Prove.F0.XlimWord
import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.Hand.Prove.F0.MemoLayout
import ConLecheX86.Hand.Prove.F0.FirstHomes

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb hotLimit)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM lgSideM)
open ConLecheX86.Prove.F0.LayoutCapM (hotWordsQ)
open ConLecheX86.F2.Prove.F0.TappLimit (tappLimit tappMark)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM lgPairM)
open ConLecheX86.Hand.Prove.F0.MemoLayout (lgInstM)

namespace ConLecheX86.F2.Prove.F0.LayoutCapM

def appWordsR (q : Bool) (base : BitVec 64) (lg near : Nat) : List (Nat × BitVec 64) :=
  [(S_TAPP_BASE, base), (S_TAPP_MASK, nb ((2 ^ lg - 1) * 2 ^ EL_LG_HOT)), (S_TAPP_SHIFT, nb near),
   (S_TAPP_LIMIT, nb (tappLimit lg)), (S_TAPP_ROOM, nb (tappLimit lg)),
   (S_TAPP_MARKR, nb (if q then tappLimit lg - tappMark true lg else 0))]

def hotWordsR (q : Bool) (oB oM oS oL oR oK : Nat) (base : BitVec 64) (lg lgs fst : Nat) :
    List (Nat × BitVec 64) :=
  [(oB, base), (oM, nb ((2 ^ lg - 1) * 2 ^ lgs)), (oS, nb fst), (oL, nb (hotLimit lg)), (oR, nb (hotLimit lg)),
   (oK, nb (if q then hotLimit lg / 4 else 0))]

def writesM (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_ARENA_TOP, nb ARENA_TOP_INIT), (S_ARENA_LIMIT, nb M.arenaLimit),
   (S_SCR_BASE, nb C_ARENA_WORDS), (S_SCR_MARK, nb C_ARENA_WORDS),
   (S_PROMO_TOP, nb C_ARENA_WORDS), (S_PROMO_LIMIT, nb C_ARENA_WORDS)] ++
  appWordsR M.quarterMark (at' W M.tapp) (lgAppM M.toLMap inl) (ConLecheX86.Hand.Prove.F0.FirstHomes.nearApp M inl) ++
  hotWordsR M.quarterMark S_TLAM_BASE S_TLAM_MASK S_TLAM_SHIFT S_TLAM_LIMIT S_TLAM_ROOM S_TLAM_MARKR
    (at' W M.tlam) (lgLamM M.toLMap inl) EL_LG_HOT (ConLecheX86.Hand.Prove.F0.FirstHomes.fstLam M inl) ++
  hotWordsR M.quarterMark S_TPI_BASE S_TPI_MASK S_TPI_SHIFT S_TPI_LIMIT S_TPI_ROOM S_TPI_MARKR
    (at' W M.tpi) (lgPiM M.toLMap inl) EL_LG_HOT (ConLecheX86.Hand.Prove.F0.FirstHomes.fstPi M inl) ++
  hotWordsQ M.quarterMark S_TGEN_BASE S_TGEN_MASK S_TGEN_SHIFT S_TGEN_LIMIT S_TGEN_MARK
    (at' W M.tgen) (lgGenM M.toLMap inl) EL_LG_GEN EL_SH_GEN ++
  [(S_XMAP_BASE, at' W M.xmap), (S_XMAP_MASK, nb ((2 ^ lgXM M inl - 1) * 2 ^ EL_LG_GEN)),
   (S_XMAP_SHIFT, nb (EL_SH_GEN - lgXM M inl)), (S_XMAP_LIMIT, nb (2 ^ lgXM M inl / 2)),
   (S_PAIR_BASE, at' W M.pair), (S_PAIR_MASK, nb ((2 ^ lgPairM M inl - 1) * 2 ^ EL_LG_PAIR)),
   (S_PAIR_SHIFT, nb (EL_SH_PAIR - lgPairM M inl)),
   (S_RULET_MASK, nb ((2 ^ lgSideM M.toLMap inl - 1) * 2 ^ EL_LG_SIDE)),
   (S_RULET_SHIFT, nb (EL_SH_SIDE - lgSideM M.toLMap inl)),
   (S_LEQV_MASK, nb ((2 ^ lgSideM M.toLMap inl - 1) * 2 ^ EL_LG_SIDE)),
   (S_LEQV_SHIFT, nb (EL_SH_SIDE - lgSideM M.toLMap inl)),
   (S_INST_MASK, nb ((2 ^ lgInstM M inl - 1) * 2 ^ EL_LG_SIDE)),
   (S_INST_SHIFT, nb (EL_SH_SIDE - lgInstM M inl)),
   (S_RULET_BASE, at' W M.rulet), (S_LEQV_BASE, at' W M.leqv), (S_INST_BASE, at' W M.inst),
   (S_XREC_BASE, at' W M.xrec), (S_XREC_TOP, nb 1), (S_WALK_BASE, at' W M.walk),
   (S_BVAR_BASE, at' W W_BVAR),
   (S_OVLREC_TOP, at' W W_OVLREC), (S_OVLREC_BASE, at' W W_OVLREC), (S_OVL_BASE, at' W W_OVL),
   (S_OVLMAP_BASE, at' W W_OVLMAP),
   (S_LIMB_BASE, at' W M.limb), (S_LIMB_TOP, at' W M.limb),
   (S_LIMB_CAP, nb (M.cLimb / 2 ^ EL_WORD_SHIFT)),
   (S_XSTK_TOP, at' W M.xstk), (S_XSTK_LIMIT, at' W (M.xstk + M.cXstk)),
   (S_TAIL_BASE, at' W M.tail), (S_TAIL_LIMIT, at' W (M.tail + M.cPbuf)),
   (S_LIST_BASE, at' W M.listbuf), (S_LIST_TOP, at' W M.listbuf),
   (S_LIST_LIMIT, at' W (M.listbuf + M.cPbuf)),
   (S_IND_BASE, at' W M.indbuf), (S_IND_TOP, at' W M.indbuf),
   (S_IND_LIMIT, at' W (M.indbuf + M.cPbuf)),
   (S_RULE_BASE, at' W M.rulebuf), (S_RULE_TOP, at' W M.rulebuf),
   (S_RULE_LIMIT, at' W (M.rulebuf + M.cPbuf)),
   (S_ORD_BASE, at' W M.ord), (S_ORD_LIMIT, at' W (M.ord + M.cOrd)),
   (S_STRBUF_BASE, at' W M.strbuf), (S_STRBUF_LIMIT, at' W (M.strbuf + M.cStrbuf)),
   (S_IB_BASE, at' W M.ib), (S_IB_TOP, at' W M.ib), (S_IB_LIMIT, at' W (M.ib + M.cIb)),
   (S_NMAP_BASE, at' W M.nmap), (S_LMAP_BASE, at' W M.lmap), (S_EMAP_BASE, at' W M.emap),
   (S_IDMAP_CAP, nb (ConLecheX86.Hand.Prove.F0.XlimWord.capM M inl)),
   (S_DECL_BASE, at' W M.decl), (S_DECL_CAP, nb M.cDecl),
   (S_BLOCK_BASE, at' W M.block), (S_BLOCK_CAP, nb M.cBlock),
   (S_ORDER_BASE, at' W M.order), (S_HOISTIX_BASE, at' W M.hoistix), (S_PN_BASE, at' W W_PN),
   (S_ENV_BASE, at' W M.env), (S_ENV_LIMIT, at' W (M.env + M.cEnv)),
   (S_ENV_TOP, at' W (M.env + EL_ENV_FIRST)), (S_ENV_SCAN, at' W (M.env + EL_ENV_FIRST)),
   (S_STACK_TOP, at' W M.stackHi), (S_STACK_LIMIT, at' W (W_STACK_LO + C_STACK_SLACK))]

/-- The seven words of the 16 GB plan, in the text's store order. `S_ARENA_B`
is `W' + M.arena` (full 626-628, small 664); `S_ARENA_END` is the arena's units (full 630-631, small 663). -/
def newWordsM (M : LMap) (W : BitVec 64) (small : BitVec 64) : List (Nat × BitVec 64) :=
  [(S_ARENA_B, at' W M.arena), (S_XREC_LIMIT, nb M.cXrec), (S_HOISTIX_BYTES, nb M.hoistBytes),
   (S_PBUF_BYTES, nb M.cPbuf), (S_STRBUF_BYTES, nb M.cStrbuf), (S_SMALL, small),
   (S_ARENA_END, nb M.arenaWords)]

def writesCapM (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  writesM M W inl ++ newWordsM M W (nb (if W_END ≤ L then 0 else 1))

end ConLecheX86.F2.Prove.F0.LayoutCapM
