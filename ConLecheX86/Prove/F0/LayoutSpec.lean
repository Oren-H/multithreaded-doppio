import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.M1.Layout
import ConLecheX86.M1.LinkIntern
import X86WP.Mech.Contract
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout

namespace ConLecheX86.Prove.F0.Layout

/-- `x = min(in_len, C_INLEN_CLAMP)` (unsigned; `cmovaq`). -/
def xOf (inl : Nat) : Nat := min inl C_INLEN_CLAMP

/-- The text's log of a capacity: `min(1 + bsr(max(y, 2^mn) - 1), mx)`, i.e. `clamp(clog2 y, mn, mx)`. -/
def logOf (y mn mx : Nat) : Nat := min (Nat.log2 (max y (2 ^ mn) - 1) + 1) mx

/-- T_APP, T_LAM, T_PI, T_GEN: `y = (KFP * x) >> C_KFP_SHIFT`. -/
def lgApp (inl : Nat) : Nat := logOf (C_TAPP_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TAPP_MINLOG C_TINT_MAXLOG
def lgLam (inl : Nat) : Nat := logOf (C_TLAM_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TLAM_MINLOG C_TINT_MAXLOG
def lgPi (inl : Nat) : Nat := logOf (C_TPI_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TPI_MINLOG C_TINT_MAXLOG
def lgGen (inl : Nat) : Nat := logOf (C_TGEN_KFP * xOf inl / 2 ^ C_KFP_SHIFT) C_TGEN_MINLOG C_TINT_MAXLOG
/-- XMAP (8-byte slots), PAIR (32-byte sets), and the three 16-byte side tables RULET, LEQV, INST (one `m`). -/
def lgX (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_XMAP_DIVLOG) C_XMAP_MINLOG C_XMAP_MAXLOG
def lgPair (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_PAIR_DIVLOG) C_PAIR_MINLOG C_PAIR_MAXLOG
def lgSide (inl : Nat) : Nat := logOf (xOf inl / 2 ^ C_SIDE_DIVLOG) C_SIDE_MINLOG C_SIDE_MAXLOG

/-- The load bound of a hot table: `cap - (cap >> EL_LOAD_SHIFT)`. -/
def hotLimit (lg : Nat) : Nat := 2 ^ lg - 2 ^ lg / 2 ^ EL_LOAD_SHIFT

/-! ## 2. The 90 words the text writes (offset in S, value), in the text's order -/

abbrev at' (W : BitVec 64) (c : Nat) : BitVec 64 := W + BitVec.ofNat 64 c
/-- A number. -/
abbrev nb (v : Nat) : BitVec 64 := BitVec.ofNat 64 v

/-- The five words of a hot table with `lgs`-byte slots (`1 << lgs` bytes) and shift base `sh`. -/
def hotWords (oB oM oS oL oK : Nat) (base : BitVec 64) (lg lgs sh : Nat) : List (Nat × BitVec 64) :=
  [(oB, base), (oM, nb ((2 ^ lg - 1) * 2 ^ lgs)), (oS, nb (sh - lg)), (oL, nb (hotLimit lg)), (oK, nb (hotLimit lg))]

/-- What `entry_layout` writes, word by word, in the order of its stores (`entry_layout.s`). -/
def writes (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  [(S_ARENA_TOP, nb ARENA_TOP_INIT), (S_ARENA_LIMIT, nb C_ARENA_WORDS),
   (S_SCR_BASE, nb C_ARENA_WORDS), (S_SCR_MARK, nb C_ARENA_WORDS),
   (S_PROMO_TOP, nb C_ARENA_WORDS), (S_PROMO_LIMIT, nb C_ARENA_WORDS)] ++
  hotWords S_TAPP_BASE S_TAPP_MASK S_TAPP_SHIFT S_TAPP_LIMIT S_TAPP_MARK (at' W W_TAPP) (lgApp inl)
    EL_LG_HOT EL_SH_HOT ++
  hotWords S_TLAM_BASE S_TLAM_MASK S_TLAM_SHIFT S_TLAM_LIMIT S_TLAM_MARK (at' W W_TLAM) (lgLam inl)
    EL_LG_HOT EL_SH_HOT ++
  hotWords S_TPI_BASE S_TPI_MASK S_TPI_SHIFT S_TPI_LIMIT S_TPI_MARK (at' W W_TPI) (lgPi inl)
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

def offs : List Nat := (writes 0 0).map Prod.fst

/-- One 64-bit cell per pair, at `S + offset`. -/
def cellsAt (S : BitVec 64) : List (Nat × BitVec 64) → SepProp
  | [] => emp
  | (o, v) :: r => ((S + BitVec.ofNat 64 o) ↦₆₄ v) ∗ cellsAt S r

/-- The words of `writes` that no view of the store family takes (the store family takes the arena top and
limit, the five words of each of T_APP, T_LAM, T_PI, T_GEN but the MARK, and S_BVAR_BASE): they stay cells, for
the owners of the other areas (the kept tables' XMAP/PAIR/RULET/LEQV/INST words, the buffers' base/top/limit
words, the stack words, ...). -/
def restWords (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  (writes W inl).filter fun p => p.1 ∉
    [S_ARENA_TOP, S_ARENA_LIMIT, S_TAPP_BASE, S_TAPP_MASK, S_TAPP_SHIFT, S_TAPP_LIMIT,
     S_TLAM_BASE, S_TLAM_MASK, S_TLAM_SHIFT, S_TLAM_LIMIT, S_TPI_BASE, S_TPI_MASK, S_TPI_SHIFT, S_TPI_LIMIT,
     S_TGEN_BASE, S_TGEN_MASK, S_TGEN_SHIFT, S_TGEN_LIMIT, S_BVAR_BASE]

/-- The words `cl_check`'s prologue writes before the call: the seven
saved words S+0..48, S_FUEL, S_WBASE, S_IN, S_IN_LEN, S_PINS, S_PINS_LEN, S_WORK_LEN. They stay in its frame. -/
def clOffs : List Nat :=
  [0, 8, 16, 24, 32, 40, 48, S_FUEL, S_WBASE, S_IN, S_IN_LEN, S_PINS, S_PINS_LEN, S_WORK_LEN]

def zeroOffs : List Nat :=
  ((List.range (S_SIZE / 8)).map (8 * ·)).filter fun o => o ∉ offs ∧ o ∉ clOffs

/-- The zero words the store family's views take (the four hot tables' count words). -/
def storeZeroOffs : List Nat := [S_TAPP_COUNT, S_TLAM_COUNT, S_TPI_COUNT, S_TGEN_COUNT]

/-- The zero words handed on as cells (all of `zeroOffs` but `storeZeroOffs`): S_XMAP_COUNT, S_EAGER, S_DECL_N,
S_BLOCK_TOP, S_OVL_N, the id-map counts, every other word whose entry value is 0. -/
def zeroRest : List Nat := zeroOffs.filter (· ∉ storeZeroOffs)

/-! ## 4. The images of the EMPTY model state, and what they satisfy -/

/-- An empty hot table (4-byte slots) at `base` with `2^lg` slots, all zero. -/
def hot0 (base : BitVec 64) (lg : Nat) : HotImg := ⟨base, lg, 0, hotLimit lg, List.replicate (2 ^ lg) 0⟩

/-- The empty store's image: the arena (`C_ARENA_WORDS` words, all zero) at `W' + W_ARENA`, top 1, the three
hot tables empty at their bases with the capacities of section 1. -/
def img0 (W : BitVec 64) (inl : Nat) : StoreImg where
  ws := List.replicate C_ARENA_WORDS 0
  top := ARENA_TOP_INIT
  limit := C_ARENA_WORDS
  tapp := hot0 (at' W W_TAPP) (lgApp inl)
  tlam := hot0 (at' W W_TLAM) (lgLam inl)
  tpi := hot0 (at' W W_TPI) (lgPi inl)

/-- The empty T_GEN (8-byte slots, all zero). -/
def gen0 (W : BitVec 64) (inl : Nat) : GenImg :=
  ⟨at' W W_TGEN, lgGen inl, 0, hotLimit (lgGen inl), List.replicate (2 ^ lgGen inl) 0⟩

/-- The empty bvar table (65,536 zero cells). -/
def bv0 (W : BitVec 64) : BvarImg := ⟨at' W W_BVAR, List.replicate 65536 0⟩

variable [XHost]

def otherAreas : List (Nat × Nat) :=
  [(2490368, 147456), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN),(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES),
   (W_STACK_LO, W_STACK_HI - W_STACK_LO), (W_XSTK, C_XSTK), (W_LIMB, C_LIMB),
   (W_RULET, 16 * 2 ^ C_SIDE_MAXLOG), (W_LEQV, 16 * 2 ^ C_SIDE_MAXLOG), (W_INST, 16 * 2 ^ C_SIDE_MAXLOG),
   (W_WALK, C_WALK_KINDS * C_WALK_BYTES), (W_PAIR, 32 * 2 ^ C_PAIR_MAXLOG),
   (W_DECL, 32 * C_DECL), (W_BLOCK, 8 * C_BLOCK), (W_ORDER, 4 * C_DECL),
   (W_TAIL, C_PBUF), (W_INDBUF, C_PBUF), (W_RULEBUF, C_PBUF), (W_LISTBUF, C_PBUF), (W_STRBUF, C_STRBUF),
   (W_ORD, C_ORD), (W_IB, C_IB), (W_NMAP, 4 * C_IDMAP), (W_LMAP, 4 * C_IDMAP), (W_EMAP, 4 * C_IDMAP),
   (W_XREC, 2 ^ XR_SHIFT * C_XREC), (W_XMAP, 8 * 2 ^ C_XMAP_MAXLOG), (W_HOISTIX, C_HOISTIX), (W_ENV, C_ENV)]

/-- Zero bytes at `W' + offset` for each area. -/
def zeroAreas (W : BitVec 64) : List (Nat × Nat) → SepProp
  | [] => emp
  | (o, n) :: r => pointsToBytes (at' W o) (List.replicate n 0) ∗ zeroAreas W r

/-! ## 5. The machine contract of `entry_layout` -/

structure Args where
  W : BitVec 64
  inl : Nat
  L : Nat
  old : Nat → BitVec 64

/-- The three words it reads. -/
def readCells (S : BitVec 64) (x : Args) : SepProp :=
  ((S + BitVec.ofNat 64 S_WBASE) ↦₆₄ x.W) ∗ ((S + BitVec.ofNat 64 S_IN_LEN) ↦₆₄ nb x.inl) ∗
    ((S + BitVec.ofNat 64 S_WORK_LEN) ↦₆₄ nb x.L)

end ConLecheX86.Prove.F0.Layout
