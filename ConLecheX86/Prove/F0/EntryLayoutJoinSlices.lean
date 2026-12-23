import ConLecheX86.Isa.Bits
import ConLecheX86.Prove.F0.LayoutJoinM
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutVals
import ConLecheX86.Prove.F0.LayoutFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F0.LayoutM
open ConLecheX86.Prove.F0.LayoutCapM
open ConLecheX86.Prove.F0.LayoutJoinM

namespace ConLecheX86.Prove.F0.LayoutJoin

open X86WP.Loop in
def Keeps (s s' : MachineData) : Prop :=
  s'.regs.r10 = s.regs.r10 ∧ s'.regs.r11 = s.regs.r11 ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧
  s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧ s'.regs.r12 = s.regs.r12 ∧ s'.regs.r13 = s.regs.r13 ∧
  s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ Kept s s'

/-- `Keeps` for the end state of a chunk as the stepper writes it (a record whose kept fields are those of `s`). -/
theorem keeps_of (s : MachineData) {rax rcx rdx rsi rdi r8 r9 : UInt64} {zm : RegZmms} {st : StatusFlags}
    {dm : DataMem} :
    Keeps s { regs := { rax := rax, rbx := s.regs.rbx, rcx := rcx, rdx := rdx, rsi := rsi, rdi := rdi,
                        rsp := s.regs.rsp, rbp := s.regs.rbp, r8 := r8, r9 := r9, r10 := s.regs.r10,
                        r11 := s.regs.r11, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14,
                        r15 := s.regs.r15 },
              zmms := zm, status := st, df := s.df, dmem := dm } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The full path -/

/-! ## The small path -/

/-- The post of a chunk: its words as cells at numeral offsets, the layout's names as numerals. -/
macro "el_post" : tactic => `(tactic| simp only [cellsAt, at', genCell, ARENA_TOP_INIT, C_ARENA_WORDS, C_BLOCK, C_BLOCK_SM, C_DECL, C_DECL_SM, C_ENV, C_ENV_SM, C_HOISTIX, C_HOISTIX_SM, C_IB, C_IB_SM, C_IDMAP, C_IDMAP_SM, C_LIMB, C_LIMB_SM, C_ORD, C_ORD_SM, C_PBUF, C_PBUF_SM, C_STACK_SLACK, C_STRBUF, C_STRBUF_SM, C_XREC, C_XREC_SM, C_XSTK, C_XSTK_SM, EL_ENV_FIRST, EL_LG_GEN, EL_LG_HOT, EL_LG_PAIR, EL_LG_SIDE, EL_SH_GEN, EL_SH_HOT, EL_SH_PAIR, EL_SH_SIDE, EL_WORD_SHIFT, S_ARENA_B, S_ARENA_END, S_ARENA_LIMIT, S_ARENA_TOP, S_BLOCK_BASE, S_BLOCK_CAP, S_BVAR_BASE, S_DECL_BASE, S_DECL_CAP, S_EMAP_BASE, S_ENV_BASE, S_ENV_LIMIT, S_ENV_SCAN, S_ENV_TOP, S_HOISTIX_BASE, S_HOISTIX_BYTES, S_IB_BASE, S_IB_LIMIT, S_IB_TOP, S_IDMAP_CAP, S_IND_BASE, S_IND_LIMIT, S_IND_TOP, S_INST_BASE, S_INST_MASK, S_INST_SHIFT, S_LBV_BASE, S_LEQV_BASE, S_LEQV_MASK, S_LEQV_SHIFT, S_LIMB_BASE, S_LIMB_CAP, S_LIMB_TOP, S_LIST_BASE, S_LIST_LIMIT, S_LIST_TOP, S_LMAP_BASE, S_LOCAL_BASE, S_LOCAL_MASK, S_LOCAL_SHIFT, S_NMAP_BASE, S_ORDER_BASE, S_ORD_BASE, S_ORD_LIMIT, S_OVLMAP_BASE, S_OVLREC_BASE, S_OVLREC_TOP, S_OVL_BASE, S_OVL_GEN, S_PAIR_BASE, S_PAIR_MASK, S_PAIR_SHIFT, S_PBUF_BYTES, S_PN_BASE, S_PROMO_LIMIT, S_PROMO_TOP, S_RULET_BASE, S_RULET_MASK, S_RULET_SHIFT, S_RULE_BASE, S_RULE_LIMIT, S_RULE_TOP, S_SCR_BASE, S_SCR_MARK, S_SMALL, S_STACK_LIMIT, S_STACK_TOP, S_STRBUF_BASE, S_STRBUF_BYTES, S_STRBUF_LIMIT, S_TAIL_BASE, S_TAIL_LIMIT, S_TAPP_BASE, S_TAPP_LIMIT, S_TAPP_MARK, S_TAPP_MASK, S_TAPP_SHIFT, S_TGEN_BASE, S_TGEN_LIMIT, S_TGEN_MARK, S_TGEN_MASK, S_TGEN_SHIFT, S_TLAM_BASE, S_TLAM_LIMIT, S_TLAM_MARK, S_TLAM_MASK, S_TLAM_SHIFT, S_TPI_BASE, S_TPI_LIMIT, S_TPI_MARK, S_TPI_MASK, S_TPI_SHIFT, S_WALK_BASE, S_XMAP_BASE, S_XMAP_LIMIT, S_XMAP_MASK, S_XMAP_SHIFT, S_XREC_BASE, S_XREC_LIMIT, S_XREC_TOP, S_XSTK_LIMIT, S_XSTK_TOP, W_ARENA, W_ARENA_SM, W_BLOCK, W_BLOCK_SM, W_BVAR, W_DECL, W_DECL_SM, W_EMAP, W_ENV, W_ENV_SM, W_HOISTIX, W_IB, W_IB_SM, W_INDBUF, W_INDBUF_SM, W_INST, W_INST_SM, W_LBV, W_LBV_SM, W_LEQV, W_LEQV_SM, W_LIMB, W_LIMB_SM, W_LISTBUF, W_LISTBUF_SM, W_LMAP, W_LOCAL, W_LOCAL_SM, W_NMAP, W_ORD, W_ORDER, W_ORDER_SM, W_ORD_SM, W_OVL, W_OVLMAP, W_OVLREC, W_PAIR, W_PAIR_SM, W_PN, W_RULEBUF, W_RULEBUF_SM, W_RULET, W_RULET_SM, W_STACK_HI, W_STACK_HI_SM, W_STACK_LO, W_STRBUF, W_STRBUF_SM, W_TAIL, W_TAIL_SM, W_TAPP, W_TAPP_SM, W_TGEN, W_TGEN_SM, W_TLAM, W_TLAM_SM, W_TPI, W_TPI_SM, W_WALK, W_WALK_SM, W_XMAP, W_XMAP_SM, W_XREC, W_XREC_SM, W_XSTK, W_XSTK_SM,
  Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceDiv, Nat.reduceSub])

/-- The keeps of a chunk's end state (no register the rest reads is written). -/
macro "el_keeps" : term => `(keeps_of _)

end ConLecheX86.Prove.F0.LayoutJoin
