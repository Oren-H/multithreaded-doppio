import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M1.Layout
import ConLecheX86Text.Checker3C16
import X86WP.Mech.Contract

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F0.LayoutM

namespace ConLecheX86.Prove.F0.LayoutCapM

def hotWordsQ (q : Bool) (oB oM oS oL oK : Nat) (base : BitVec 64) (lg lgs sh : Nat) :
    List (Nat × BitVec 64) :=
  [(oB, base), (oM, nb ((2 ^ lg - 1) * 2 ^ lgs)), (oS, nb (sh - lg)), (oL, nb (hotLimit lg)),
   (oK, nb (if q then hotLimit lg - hotLimit lg / 4 else hotLimit lg))]

def writesM (M : LMap) (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_ARENA_TOP, nb ARENA_TOP_INIT), (S_ARENA_LIMIT, nb M.arenaLimit),
   (S_SCR_BASE, nb C_ARENA_WORDS), (S_SCR_MARK, nb C_ARENA_WORDS),
   (S_PROMO_TOP, nb C_ARENA_WORDS), (S_PROMO_LIMIT, nb C_ARENA_WORDS)] ++
  hotWordsQ M.quarterMark S_TAPP_BASE S_TAPP_MASK S_TAPP_SHIFT S_TAPP_LIMIT S_TAPP_MARK
    (at' W M.tapp) (lgAppM M inl) EL_LG_HOT EL_SH_HOT ++
  hotWordsQ M.quarterMark S_TLAM_BASE S_TLAM_MASK S_TLAM_SHIFT S_TLAM_LIMIT S_TLAM_MARK
    (at' W M.tlam) (lgLamM M inl) EL_LG_HOT EL_SH_HOT ++
  hotWordsQ M.quarterMark S_TPI_BASE S_TPI_MASK S_TPI_SHIFT S_TPI_LIMIT S_TPI_MARK
    (at' W M.tpi) (lgPiM M inl) EL_LG_HOT EL_SH_HOT ++
  hotWordsQ M.quarterMark S_TGEN_BASE S_TGEN_MASK S_TGEN_SHIFT S_TGEN_LIMIT S_TGEN_MARK
    (at' W M.tgen) (lgGenM M inl) EL_LG_GEN EL_SH_GEN ++
  [(S_XMAP_BASE, at' W M.xmap), (S_XMAP_MASK, nb ((2 ^ lgXM M inl - 1) * 2 ^ EL_LG_GEN)),
   (S_XMAP_SHIFT, nb (EL_SH_GEN - lgXM M inl)), (S_XMAP_LIMIT, nb (2 ^ lgXM M inl / 2)),
   (S_PAIR_BASE, at' W M.pair), (S_PAIR_MASK, nb ((2 ^ lgPairM M inl - 1) * 2 ^ EL_LG_PAIR)),
   (S_PAIR_SHIFT, nb (EL_SH_PAIR - lgPairM M inl)),
   (S_RULET_MASK, nb ((2 ^ lgSideM M inl - 1) * 2 ^ EL_LG_SIDE)),
   (S_RULET_SHIFT, nb (EL_SH_SIDE - lgSideM M inl)),
   (S_LEQV_MASK, nb ((2 ^ lgSideM M inl - 1) * 2 ^ EL_LG_SIDE)),
   (S_LEQV_SHIFT, nb (EL_SH_SIDE - lgSideM M inl)),
   (S_INST_MASK, nb ((2 ^ lgSideM M inl - 1) * 2 ^ EL_LG_SIDE)),
   (S_INST_SHIFT, nb (EL_SH_SIDE - lgSideM M inl)),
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
   (S_IDMAP_CAP, nb M.cIdmap),
   (S_DECL_BASE, at' W M.decl), (S_DECL_CAP, nb M.cDecl),
   (S_BLOCK_BASE, at' W M.block), (S_BLOCK_CAP, nb M.cBlock),
   (S_ORDER_BASE, at' W M.order), (S_HOISTIX_BASE, at' W M.hoistix), (S_PN_BASE, at' W W_PN),
   (S_ENV_BASE, at' W M.env), (S_ENV_LIMIT, at' W (M.env + M.cEnv)),
   (S_ENV_TOP, at' W (M.env + EL_ENV_FIRST)), (S_ENV_SCAN, at' W (M.env + EL_ENV_FIRST)),
   (S_STACK_TOP, at' W M.stackHi), (S_STACK_LIMIT, at' W (W_STACK_LO + C_STACK_SLACK))]

/-- The seven, in the text's store order. `small` is 1 on the small map and 0 on the full one. -/
def newWordsM (M : LMap) (W : BitVec 64) (small : BitVec 64) : List (Nat × BitVec 64) :=
  [(S_ARENA_B, at' W M.arena), (S_XREC_LIMIT, nb M.cXrec), (S_HOISTIX_BYTES, nb M.cHoistix),
   (S_PBUF_BYTES, nb M.cPbuf), (S_STRBUF_BYTES, nb M.cStrbuf), (S_SMALL, small),
   (S_ARENA_END, nb M.arenaWords)]

def writesCapM (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  writesM M W inl ++ newWordsM M W (nb (if W_END ≤ L then 0 else 1))

/-- The offsets written. The SAME list in both answers -- a reader of `pre` must not have to know which map
ran -- and that is what `writesCapM_offs` below states. -/
def offsCapM : List Nat := (writesCapM full 0 0 W_END).map Prod.fst

/-! ## 4. The contract -/

def entryLayoutCapC [XHost] : Contract Args where
  pre x t := readCells t.regs.r14.toBitVec x ∗
    cellsAt t.regs.r14.toBitVec (offsCapM.map fun o => (o, x.old o))
  args x _ := x.inl < 2 ^ 64 ∧ x.L < 2 ^ 64
  post x t _ := readCells t.regs.r14.toBitVec x ∗
    cellsAt t.regs.r14.toBitVec (writesCapM (ofL x.L) x.W x.inl x.L)
  res x _ _ := W_SMALL_MIN ≤ x.L
  ends x t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" ∧
    x.L < W_SMALL_MIN ∧ s.regs.rsp = t.regs.rsp
  acc _ t := WrOK t.regs.r14.toBitVec 4096

def EntryLayoutCapMeets [XHost] : Prop :=
  ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Checker3C16.fn.entry_layout k →
    entryLayoutCapC.Meets 0 (Kraken.Labels.label! "entry_layout")

theorem ends_of_capped_imp_ends_today {L : Nat} (h : L < W_SMALL_MIN) : L < W_END := by
  have : W_SMALL_MIN < W_END := by decide
  omega

end ConLecheX86.Prove.F0.LayoutCapM
