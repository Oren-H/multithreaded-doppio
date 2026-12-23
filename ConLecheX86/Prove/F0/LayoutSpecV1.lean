import ConLecheX86.Prove.F0.LayoutFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout

namespace ConLecheX86.Prove.F0.Layout

def C_TLAM_MINLOG_V1 : Nat := 25
def C_TPI_MINLOG_V1 : Nat := 23

/-- `lgLam` at the first version's floor. -/
def lgLamV1 (inl : Nat) : Nat := logOf (C_TLAM_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TLAM_MINLOG_V1 C_TINT_MAXLOG
/-- `lgPi` at the first version's floor. -/
def lgPiV1 (inl : Nat) : Nat := logOf (C_TPI_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TPI_MINLOG_V1 C_TINT_MAXLOG

/-- `writes` with the first version's T_LAM and T_PI logs. -/
def writesV1 (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_ARENA_TOP, nb ARENA_TOP_INIT), (S_ARENA_LIMIT, nb C_ARENA_WORDS),
   (S_SCR_BASE, nb C_ARENA_WORDS), (S_SCR_MARK, nb C_ARENA_WORDS),
   (S_PROMO_TOP, nb C_ARENA_WORDS), (S_PROMO_LIMIT, nb C_ARENA_WORDS)] ++
  hotWords S_TAPP_BASE S_TAPP_MASK S_TAPP_SHIFT S_TAPP_LIMIT S_TAPP_MARK (at' W W_TAPP) (lgApp inl)
    EL_LG_HOT EL_SH_HOT ++
  hotWords S_TLAM_BASE S_TLAM_MASK S_TLAM_SHIFT S_TLAM_LIMIT S_TLAM_MARK (at' W W_TLAM) (lgLamV1 inl)
    EL_LG_HOT EL_SH_HOT ++
  hotWords S_TPI_BASE S_TPI_MASK S_TPI_SHIFT S_TPI_LIMIT S_TPI_MARK (at' W W_TPI) (lgPiV1 inl)
    EL_LG_HOT EL_SH_HOT ++
  hotWords S_TGEN_BASE S_TGEN_MASK S_TGEN_SHIFT S_TGEN_LIMIT S_TGEN_MARK (at' W W_TGEN) (lgGen inl)
    EL_LG_GEN EL_SH_GEN ++
  [(S_XMAP_BASE, at' W W_XMAP), (S_XMAP_MASK, nb ((2 ^ lgX inl - 1) * 2 ^ EL_LG_GEN)),
   (S_XMAP_SHIFT, nb (EL_SH_GEN - lgX inl)), (S_XMAP_LIMIT, nb (2 ^ lgX inl / 2)),
   (S_PAIR_BASE, at' W W_PAIR), (S_PAIR_MASK, nb ((2 ^ lgPair inl - 1) * 2 ^ EL_LG_PAIR)),
   (S_PAIR_SHIFT, nb (EL_SH_PAIR - lgPair inl)),
   (S_RULET_MASK, nb ((2 ^ lgSide inl - 1) * 2 ^ EL_LG_SIDE)), (S_RULET_SHIFT, nb (EL_SH_SIDE - lgSide inl)),
   (S_LEQV_MASK, nb ((2 ^ lgSide inl - 1) * 2 ^ EL_LG_SIDE)), (S_LEQV_SHIFT, nb (EL_SH_SIDE - lgSide inl)),
   (S_INST_MASK, nb ((2 ^ lgSide inl - 1) * 2 ^ EL_LG_SIDE)), (S_INST_SHIFT, nb (EL_SH_SIDE - lgSide inl)),
   (S_RULET_BASE, at' W W_RULET), (S_LEQV_BASE, at' W W_LEQV), (S_INST_BASE, at' W W_INST),
   (S_XREC_BASE, at' W W_XREC), (S_XREC_TOP, nb 1), (S_WALK_BASE, at' W W_WALK), (S_BVAR_BASE, at' W W_BVAR),
   (S_OVLREC_TOP, at' W W_OVLREC), (S_OVLREC_BASE, at' W W_OVLREC), (S_OVL_BASE, at' W W_OVL),
   (S_OVLMAP_BASE, at' W W_OVLMAP),
   (S_LIMB_BASE, at' W W_LIMB), (S_LIMB_TOP, at' W W_LIMB), (S_LIMB_CAP, nb (C_LIMB / 2 ^ EL_WORD_SHIFT)),
   (S_XSTK_TOP, at' W W_XSTK), (S_XSTK_LIMIT, at' W (W_XSTK + C_XSTK)),
   (S_TAIL_BASE, at' W W_TAIL), (S_TAIL_LIMIT, at' W (W_TAIL + C_PBUF)),
   (S_LIST_BASE, at' W W_LISTBUF), (S_LIST_TOP, at' W W_LISTBUF), (S_LIST_LIMIT, at' W (W_LISTBUF + C_PBUF)),
   (S_IND_BASE, at' W W_INDBUF), (S_IND_TOP, at' W W_INDBUF), (S_IND_LIMIT, at' W (W_INDBUF + C_PBUF)),
   (S_RULE_BASE, at' W W_RULEBUF), (S_RULE_TOP, at' W W_RULEBUF), (S_RULE_LIMIT, at' W (W_RULEBUF + C_PBUF)),
   (S_ORD_BASE, at' W W_ORD), (S_ORD_LIMIT, at' W (W_ORD + C_ORD)),
   (S_STRBUF_BASE, at' W W_STRBUF), (S_STRBUF_LIMIT, at' W (W_STRBUF + C_STRBUF)),
   (S_IB_BASE, at' W W_IB), (S_IB_TOP, at' W W_IB), (S_IB_LIMIT, at' W (W_IB + C_IB)),
   (S_NMAP_BASE, at' W W_NMAP), (S_LMAP_BASE, at' W W_LMAP), (S_EMAP_BASE, at' W W_EMAP),
   (S_IDMAP_CAP, nb C_IDMAP),
   (S_DECL_BASE, at' W W_DECL), (S_DECL_CAP, nb C_DECL), (S_BLOCK_BASE, at' W W_BLOCK), (S_BLOCK_CAP, nb C_BLOCK),
   (S_ORDER_BASE, at' W W_ORDER), (S_HOISTIX_BASE, at' W W_HOISTIX), (S_PN_BASE, at' W W_PN),
   (S_ENV_BASE, at' W W_ENV), (S_ENV_LIMIT, at' W (W_ENV + C_ENV)), (S_ENV_TOP, at' W (W_ENV + EL_ENV_FIRST)),
   (S_ENV_SCAN, at' W (W_ENV + EL_ENV_FIRST)),
   (S_STACK_TOP, at' W W_STACK_HI), (S_STACK_LIMIT, at' W (W_STACK_LO + C_STACK_SLACK))]

variable [XHost]

def entryLayoutCV1 [XHost] : Contract Args where
  pre x t := readCells t.regs.r14.toBitVec x ∗ cellsAt t.regs.r14.toBitVec (offs.map fun o => (o, x.old o))
  args x _ := x.inl < 2 ^ 64 ∧ x.L < 2 ^ 64
  post x t _ := readCells t.regs.r14.toBitVec x ∗ cellsAt t.regs.r14.toBitVec (writesV1 x.W x.inl)
  res x _ _ := W_END ≤ x.L
  ends x t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" ∧
    x.L < W_END ∧ s.regs.rsp = t.regs.rsp
  acc _ t := WrOK t.regs.r14.toBitVec 4096

end ConLecheX86.Prove.F0.Layout
