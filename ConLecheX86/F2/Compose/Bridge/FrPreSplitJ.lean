import ConLecheX86.Hand.PinTie.KRfl
import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.Bridge.FrPreSplitJ
import ConLecheX86.F2.Compose.Bridge.FrPreSplitM
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Compose.FrPost.FrameJ

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt zeroAreas zeroAreas_append carve Fits any_any)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM)
open ConLecheX86.F2.Prove.F0.LayoutM (lgT2M lgT1M)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small C_T1M_MAXLOG T1B_BYTES)
open ConLecheX86.Prove.F9.ClCheck (zbytes)
open ConLecheX86.Compose.Bridge.FrPreSplit (bootA zeroAreas_perm')
open ConLecheX86.Compose.Bridge.FrPreSplitM (loA loAS loAt)
open ConLecheX86.F2.Compose.Bridge.FrPreSplitM (fitL)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3)

namespace ConLecheX86.F2.Compose.Bridge.FrPreSplitJ
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The areas with T15 and LBV -/

def hiAJ (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [(M.xstk, M.cXstk), (M.far, 16 * 2 ^ M.farMaxLog), (M.limb, M.cLimb),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog), (M.inst, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (M.lbv, C_LBV_BYTES),
   (M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES), (M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES),
   (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.decl, 32 * M.cDecl), (M.block, 8 * M.cBlock), (M.order, 4 * M.cDecl),
   (M.tail, M.cPbuf), (M.indbuf, M.cPbuf), (M.rulebuf, M.cPbuf), (M.listbuf, M.cPbuf), (M.strbuf, M.cStrbuf),
   (M.ord, M.cOrd), (M.ib, M.cIb), (M.nmap, 4 * M.cIdmap), (M.lmap, 4 * M.cIdmap), (M.emap, 4 * M.cIdmap),
   (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (M.t2m, 8 * 2 ^ lgT2M M inl), (M.t1m, 8 * 2 ^ lgT1M M inl), (M.arena - T1B_BYTES, T1B_BYTES),
   (M.arena, 2 ^ EL_UNIT_SHIFT * M.arenaLimit), (M.tapp, 4 * 2 ^ lgAppM M.toLMap inl),
   (M.tlam, 4 * 2 ^ lgLamM M.toLMap inl), (M.tpi, 4 * 2 ^ lgPiM M.toLMap inl), (M.tgen, 8 * 2 ^ lgGenM M.toLMap inl),
   (M.hoistix, M.cHoistix), (M.env, M.cEnv), (M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES), (M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES),
   (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES)]

def hiAFJ (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [(ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES), (M.limb, M.cLimb),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog), (M.inst, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (M.lbv, C_LBV_BYTES),
   (M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES), (M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES),
   (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.decl, 32 * M.cDecl), (M.block, 8 * M.cBlock), (M.order, 4 * M.cDecl),
   (M.tail, M.cPbuf), (M.indbuf, M.cPbuf), (M.rulebuf, M.cPbuf), (M.listbuf, M.cPbuf), (M.strbuf, M.cStrbuf),
   (M.ord, M.cOrd), (M.ib, M.cIb), (M.nmap, 4 * M.cIdmap), (M.lmap, 4 * M.cIdmap), (M.emap, 4 * M.cIdmap),
   (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (M.t2m, 8 * 2 ^ lgT2M M inl), (M.t1m, 8 * 2 ^ lgT1M M inl), (M.arena - T1B_BYTES, T1B_BYTES),
   (M.arena, 2 ^ EL_UNIT_SHIFT * M.arenaLimit), (M.tapp, 4 * 2 ^ lgAppM M.toLMap inl), (M.far, 16 * 2 ^ M.farMaxLog), (M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES), (M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES),
   (M.tlam, 4 * 2 ^ lgLamM M.toLMap inl), (M.xstk, M.cXstk), (M.tpi, 4 * 2 ^ lgPiM M.toLMap inl), (M.tgen, 8 * 2 ^ lgGenM M.toLMap inl),
   (M.hoistix, M.cHoistix), (M.env, M.cEnv)]

def hiASJ (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [(M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG),
   (M.tlam, 4 * 2 ^ lgLamM M.toLMap inl), (M.tpi, 4 * 2 ^ lgPiM M.toLMap inl), (M.tgen, 8 * 2 ^ lgGenM M.toLMap inl),
   (M.tapp, 4 * 2 ^ lgAppM M.toLMap inl), (M.limb, M.cLimb), (M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES), (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES), (M.ib, M.cIb), (M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES),
   (M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES), (M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES), (M.far, 16 * 2 ^ M.farMaxLog), (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.lbv, C_LBV_BYTES),
   (M.t1m, 8 * 2 ^ lgT1M M inl), (M.t2m, 8 * 2 ^ lgT2M M inl), (M.arena - T1B_BYTES, T1B_BYTES),
   (M.arena, 2 ^ EL_UNIT_SHIFT * M.arenaLimit), (M.nmap, 4 * M.cIdmap), (M.lmap, 4 * M.cIdmap),
   (M.emap, 4 * M.cIdmap), (M.hoistix, M.cHoistix)]

/-- Hole's second run in the address order at L. -/
def hiAtJ (L : Nat) (M : LMap) (inl : Nat) : List (Nat × Nat) := if W_END ≤ L then hiAFJ M inl else hiASJ M inl

/-- T1B's place on the full map, `W_ARENA - T1B_BYTES`: its tag. -/
def T1B_TAG : Nat := 137170518016

def allAreasJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) :=
  [(S_BIH, S_BIH, 4 * C_BIH),
   (2490368, 2490368, 151552), (W_BVAR, W_BVAR, 4 * 65536), (W_OVL, W_OVL, 16 * C_OVL), (W_OVLMAP, W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES),
   (ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES), (W_OVLREC, W_OVLREC, C_OVLREC), (W_PN, W_PN, C_PN),(276824064, 276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (W_STACK_LO, W_STACK_LO, M.stackHi - 8 - W_STACK_LO),
   (ConLecheX86.Model.Layout.W_XSTK, M.xstk, M.cXstk), (ConLecheX86.Hand.Prove.F0.FarLayout.W_FAR_FULL, M.far, 16 * 2 ^ M.farMaxLog), (W_LIMB, M.limb, M.cLimb),
   (W_RULET, M.rulet, 16 * 2 ^ M.sideMaxLog), (W_LEQV, M.leqv, 16 * 2 ^ M.sideMaxLog),
   (W_INST, M.inst, 16 * 2 ^ M.sideMaxLog), (W_WALK, M.walk, C_WALK_KINDS * C_WALK_BYTES),
   (W_LOCAL, M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (W_LBV, M.lbv, C_LBV_BYTES),
   (ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL, M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES),
   (ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL, M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES),
   (W_PAIR, M.pair, 32 * 2 ^ M.pairMaxLog),
   (W_DECL, M.decl, 32 * M.cDecl), (W_BLOCK, M.block, 8 * M.cBlock), (W_ORDER, M.order, 4 * M.cDecl),
   (W_TAIL, M.tail, M.cPbuf), (W_INDBUF, M.indbuf, M.cPbuf), (W_RULEBUF, M.rulebuf, M.cPbuf),
   (W_LISTBUF, M.listbuf, M.cPbuf), (W_STRBUF, M.strbuf, M.cStrbuf),
   (W_ORD, M.ord, M.cOrd), (W_IB, M.ib, M.cIb), (W_NMAP, M.nmap, 4 * M.cIdmap), (W_LMAP, M.lmap, 4 * M.cIdmap),
   (W_EMAP, M.emap, 4 * M.cIdmap),
   (W_XREC, M.xrec, 2 ^ XR_SHIFT * M.cXrec), (W_XMAP, M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (W_T2M, M.t2m, 8 * 2 ^ lgT2M M inl), (W_T1M, M.t1m, 8 * 2 ^ lgT1M M inl),
   (T1B_TAG, M.arena - T1B_BYTES, T1B_BYTES),
   (W_ARENA, M.arena, 2 ^ EL_UNIT_SHIFT * M.arenaLimit), (W_TAPP, M.tapp, 4 * 2 ^ lgAppM M.toLMap inl),
   (W_TLAM, M.tlam, 4 * 2 ^ lgLamM M.toLMap inl), (W_TPI, M.tpi, 4 * 2 ^ lgPiM M.toLMap inl),
   (W_TGEN, M.tgen, 8 * 2 ^ lgGenM M.toLMap inl),
   (W_HOISTIX, M.hoistix, M.cHoistix), (W_ENV, M.env, M.cEnv),
   (ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_FULL, M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES),
   (ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_FULL, M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES), (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES)]

theorem allAreasJ_snd (M : LMap) (inl : Nat) :
    (allAreasJ M inl).map Prod.snd = bootA ++ loA M.toLMap ++ hiAJ M inl := rfl

/-! ## The second run fits, in both maps -/

set_option maxRecDepth 100000 in
theorem fitHSJ (L inl : Nat) (hL : W_SMALL_MIN ≤ L) : Fits (small L).stackHi (hiASJ (small L) inl) L := by
  have hA : 2 ^ lgAppM (small L).toLMap inl ≤ 2 ^ C_TAPP_MAXLOG_SM :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hB : 2 ^ lgLamM (small L).toLMap inl ≤ 2 ^ C_TLAM_MAXLOG_SM :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hP : 2 ^ lgPiM (small L).toLMap inl ≤ 2 ^ C_TPI_MAXLOG_SM :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hG : 2 ^ lgGenM (small L).toLMap inl ≤ 2 ^ C_TGEN_MAXLOG_SM :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hR := (ConLecheX86.F2.Prove.F0.LayoutMap.smHoist_end hL).1
  have hE : (small L).endB ≤ L := (ConLecheX86.F2.Prove.F0.LayoutMap.small_OK hL).endB_le
  simp only [hiASJ, Fits]
  rw [ConLecheX86.F2.Prove.F0.LayoutM.lgT1M_small, ConLecheX86.F2.Prove.F0.LayoutM.lgT2M_small]
  generalize 2 ^ lgAppM (small L).toLMap inl = xA at hA ⊢
  generalize 2 ^ lgLamM (small L).toLMap inl = xB at hB ⊢
  generalize 2 ^ lgPiM (small L).toLMap inl = xP at hP ⊢
  generalize 2 ^ lgGenM (small L).toLMap inl = xG at hG ⊢
  simp only [small,
    W_STACK_HI_SM, W_IB_SM, C_IB_SM, W_LIMB_SM, C_LIMB_SM, W_PAIR_SM, C_PAIR_MAXLOG_SM, W_XMAP_SM, C_XMAP_MAXLOG_SM, W_XREC_SM,
    C_XREC_SM, XR_SHIFT, W_TLAM_SM, W_TPI_SM, W_TGEN_SM, W_TAPP_SM, W_ARENA_SM, W_T2M_SM, W_T2M_SM2, C_T1M_SM_LOG,
    C_T2M_SM_SZLOG, C_TAPP_MAXLOG_SM, C_TLAM_MAXLOG_SM, C_TPI_MAXLOG_SM, C_TGEN_MAXLOG_SM, EL_UNIT_SHIFT, W_SMALL_MIN, W_LOCAL_SM, W_LBV_SM, C_LOCAL_MAXLOG, C_LBV_BYTES,
    ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_SM, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES, ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_SM, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES,
    ConLecheX86.Hand.Prove.F0.FarLayout.W_FAR_SM, ConLecheX86.Hand.Prove.F0.FarLayout.C_FAR_LOG_SM,
    ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_SM, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES, ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_SM, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES, ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.wka_num, T1B_BYTES] at hL hR hE hA hB hP hG ⊢
  and_intros <;> lia

theorem fitHFJ (inl L : Nat) (hL : W_END ≤ L) : Fits full.stackHi (hiAFJ full inl) L := by
  have hA : 2 ^ lgAppM full.toLMap inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hB : 2 ^ lgLamM full.toLMap inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hP : 2 ^ lgPiM full.toLMap inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hG : 2 ^ lgGenM full.toLMap inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hT2 : 2 ^ lgT2M full inl ≤ 2 ^ C_T2M_MAXLOG := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hT1 : 2 ^ lgT1M full inl ≤ 2 ^ C_T1M_MAXLOG := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  simp only [hiAFJ, Fits]
  generalize 2 ^ lgAppM full.toLMap inl = xA at hA ⊢
  generalize 2 ^ lgLamM full.toLMap inl = xB at hB ⊢
  generalize 2 ^ lgPiM full.toLMap inl = xP at hP ⊢
  generalize 2 ^ lgGenM full.toLMap inl = xG at hG ⊢
  generalize 2 ^ lgT2M full inl = x2 at hT2 ⊢
  generalize 2 ^ lgT1M full inl = x1 at hT1 ⊢
  simp only [full]
  simp only [ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES, ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES, W_STACK_HI, W_XSTK, W_LIMB, W_RULET, W_LEQV, W_INST, W_WALK, W_PAIR, W_DECL, W_BLOCK, W_ORDER, W_TAIL,
    W_INDBUF, W_RULEBUF, W_LISTBUF, W_STRBUF, W_ORD, W_IB, W_NMAP, W_LMAP, W_EMAP, W_XREC, W_XMAP, W_T2M, W_T1M,
    W_ARENA, W_TAPP, W_TLAM, W_TPI, W_TGEN, W_HOISTIX, W_ENV, W_END, C_XSTK, C_LIMB, C_SIDE_MAXLOG, C_WALK_KINDS,
    C_WALK_BYTES, C_PAIR_MAXLOG, C_DECL, C_BLOCK, C_PBUF, C_STRBUF, C_ORD, C_IB, C_IDMAP, C_XREC, XR_SHIFT,
    C_XMAP_MAXLOG, C_ARENA_WORDS, C_HOISTIX, C_ENV, EL_UNIT_SHIFT, C_T2M_MAXLOG, C_T1M_MAXLOG, T1B_BYTES, W_LOCAL, W_LBV, C_LOCAL_MAXLOG,
    C_LBV_BYTES, ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES, ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES,
    ConLecheX86.Hand.Prove.F0.FarLayout.W_FAR_FULL, ConLecheX86.Hand.Prove.F0.FarLayout.C_FAR_LOG,
    ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_FULL, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES, ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_FULL, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES, ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.wka_num] at hL hT2 hT1 ⊢
  and_intros <;> (first | exact trivial | lia)

theorem fitHJ {M : LMap} {L : Nat} (hM : M.Is L) (inl : Nat) : Fits M.stackHi (hiAtJ L M inl) L := by
  rcases hM with ⟨rfl, hL⟩ | ⟨rfl, hL, hL'⟩
  · simp only [hiAtJ, hL, ↓reduceIte]; exact fitHFJ inl L hL
  · have hn : ¬ W_END ≤ L := Nat.not_le.mpr hL'
    simp only [hiAtJ, hn, ↓reduceIte]; exact fitHSJ L inl hL

def smallIdxJ : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 27, 28, 29, 30, 31, 9, 14, 15, 16, 17, 11, 23, 24, 25, 47, 10, 22, 37, 18, 43, 44, 45, 42, 13, 49, 50, 32, 21, 20, 48, 12, 36, 19, 39, 38, 40, 41, 33, 34, 35, 46]

set_option maxRecDepth 100000 in
theorem smallIdxJ_perm : smallIdxJ.Perm (List.range 51) := by decide

def fullIdxJ : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 50, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 12, 48, 49, 43, 11, 44, 45, 46, 47]

set_option maxRecDepth 100000 in
theorem fullIdxJ_perm : fullIdxJ.Perm (List.range 51) := by decide

def atIdxJ (M : LMap) (inl i : Nat) : Nat × Nat := (loA M.toLMap ++ hiAJ M inl).getD i (0, 0)

theorem perm_smallJ (M : LMap) (inl : Nat) :
    (loAS M.toLMap ++ hiASJ M inl).Perm (loA M.toLMap ++ hiAJ M inl) := by
  have e1 : loAS M.toLMap ++ hiASJ M inl = smallIdxJ.map (atIdxJ M inl) := rfl
  have e2 : (List.range 51).map (atIdxJ M inl) = loA M.toLMap ++ hiAJ M inl := rfl
  have h := List.Perm.map (atIdxJ M inl) smallIdxJ_perm
  rw [e2] at h
  rw [e1]
  exact h

theorem perm_fullJ (M : LMap) (inl : Nat) : (loA M.toLMap ++ hiAFJ M inl).Perm (loA M.toLMap ++ hiAJ M inl) := by
  have e1 : loA M.toLMap ++ hiAFJ M inl = fullIdxJ.map (atIdxJ M inl) := rfl
  have e2 : (List.range 51).map (atIdxJ M inl) = loA M.toLMap ++ hiAJ M inl := rfl
  have h := List.Perm.map (atIdxJ M inl) fullIdxJ_perm
  rw [e2] at h
  rw [e1]
  exact h

variable [XHost]

theorem zeroAreas_atJ (W : BitVec 64) (L : Nat) (M : LMap) (inl : Nat) :
    zeroAreas W (loAt L M.toLMap) ∗ zeroAreas W (hiAtJ L M inl) =
      zeroAreas W (loA M.toLMap) ∗ zeroAreas W (hiAJ M inl) := by
  by_cases h : W_END ≤ L
  · have h0 : ConLecheX86.Model.Layout.W_END ≤ L := h
    simp only [loAt, hiAtJ, h, h0, ↓reduceIte]
    rw [← zeroAreas_append, ← zeroAreas_append]
    exact zeroAreas_perm' W (perm_fullJ M inl)
  · have h0 : ¬ ConLecheX86.Model.Layout.W_END ≤ L := h
    simp only [loAt, hiAtJ, h, h0, ↓reduceIte]
    rw [← zeroAreas_append, ← zeroAreas_append]
    exact zeroAreas_perm' W (perm_smallJ M inl)

/-- The bytes of the counts' table (`W_LVCNT`) and of the masks' table right behind it (`W_FMASK`), below the bvar table: a factor of
its own too, for the kept memo field. -/
def CntZ (W : BitVec 64) : SepProp := zbytes (W + 2785280#64) 327680

/-- The bytes of the line reader's memory: keys and values of its three tables, the names' images with the saved words and the list buffer,
the words of its loops (152 bytes at `W + 2425088`, 208 at `W + 2425240`, the multiplier's 8 at `W + 2425560`), and the table of the names' numbers (4,096 keys of 8 bytes at
`W + 2428928`, 4,096 words of 4 bytes at `W + 2461696`). -/
def RdZ (W : BitVec 64) : SepProp :=
  (zbytes (W + 2097152#64) 32768 ∗ zbytes (W + 2129920#64) 32768 ∗ zbytes (W + 2162688#64) 8192 ∗ zbytes (W + 2195456#64) 8192 ∗
    zbytes (W + 2359296#64) 8192 ∗ zbytes (W + 2392064#64) 8192 ∗ zbytes (W + 2424832#64) 192) ∗ zbytes (W + 2425088#64) 152 ∗
    zbytes (W + 2425240#64) 208 ∗ zbytes (W + 2425560#64) 8 ∗ zbytes (W + 2428928#64) 32768 ∗ zbytes (W + 2461696#64) 16384

/-- The rest of the page below the counts' table: the gaps between those pieces, and the bytes behind them, in which the third memo table
lies. -/
def RdRest (W : BitVec 64) : SepProp :=
  (zbytes (W + 2170880#64) 24576 ∗ zbytes (W + 2203648#64) 155648 ∗ zbytes (W + 2367488#64) 24576 ∗ zbytes (W + 2400256#64) 24576 ∗
    zbytes (W + 2425024#64) 64) ∗ (zbytes (W + 2425448#64) 112 ∗ zbytes (W + 2425568#64) 3360) ∗ zbytes (W + 2478080#64) 307200

/-- The three small tables of the reader's level name masks, below the bvar table (`MasksLayout`): the masks beside the places of the numbers' table and of the level lists' table, and the
table of the level names. -/
def MtZ (W : BitVec 64) : SepProp := zbytes (W + 3112960#64) 20480 ∗ zbytes (W + 3133440#64) 2048

/-- Hole without the line reader's memory, the counts' and the fields' masks' tables and the level name masks' tables: the first run around them, and the second run. -/
def HoleR (a : CallArgs) : SepProp :=
  (RdRest (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗
      zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 3135488#64) 63973376) ∗
    (zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 67108864#64)
        ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi - 8 - 67108864) ∗
      zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi)
        (ConLecheX86.Prove.F9.ClCheck.Lof a - (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi))

omit [XHost] in
/-- One piece off the front of a run of zeros. -/
theorem zb_cut (W : BitVec 64) (o m n o' : Nat) (h : o + m = o') :
    zbytes (W + BitVec.ofNat 64 o) (m + n) = (zbytes (W + BitVec.ofNat 64 o) m ∗ zbytes (W + BitVec.ofNat 64 o') n) := by
  rw [ConLecheX86.Prove.F9.ClCheck.zbytes_split, BitVec.add_assoc, ← BitVec.ofNat_add, h]

omit [XHost] in
/-- The page is the line reader's memory and the rest (variables only). -/
theorem ac_rd (a1 a2 a3 g1 a4 g2 a5 g3 a6 g4 a7 g5 a8 b1 g6 b2 g7 b3 b4 t : SepProp) :
    (a1 ∗ a2 ∗ a3 ∗ g1 ∗ a4 ∗ g2 ∗ a5 ∗ g3 ∗ a6 ∗ g4 ∗ a7 ∗ g5 ∗ a8 ∗ b1 ∗ g6 ∗ b2 ∗ g7 ∗ b3 ∗ b4 ∗ t) =
      (((g1 ∗ g2 ∗ g3 ∗ g4 ∗ g5) ∗ (g6 ∗ g7) ∗ t) ∗ ((a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7) ∗ a8 ∗ b1 ∗ b2 ∗ b3 ∗ b4)) := by ac_rfl

omit [XHost] in
theorem rd_split (W : BitVec 64) : zbytes (W + 2097152#64) 688128 = (RdRest W ∗ RdZ W) := by
  have h : zbytes (W + BitVec.ofNat 64 2097152) (32768 + (32768 + (8192 + (24576 + (8192 + (155648 + (8192 + (24576 + (8192 + (24576 +
      (192 + (64 + (152 + (208 + (112 + (8 + (3360 + (32768 + (16384 + 307200))))))))))))))))))) = (RdRest W ∗ RdZ W) := by
    rw [zb_cut W 2097152 _ _ 2129920 rfl, zb_cut W 2129920 _ _ 2162688 rfl, zb_cut W 2162688 _ _ 2170880 rfl, zb_cut W 2170880 _ _ 2195456 rfl,
      zb_cut W 2195456 _ _ 2203648 rfl, zb_cut W 2203648 _ _ 2359296 rfl, zb_cut W 2359296 _ _ 2367488 rfl, zb_cut W 2367488 _ _ 2392064 rfl,
      zb_cut W 2392064 _ _ 2400256 rfl, zb_cut W 2400256 _ _ 2424832 rfl, zb_cut W 2424832 _ _ 2425024 rfl, zb_cut W 2425024 _ _ 2425088 rfl,
      zb_cut W 2425088 _ _ 2425240 rfl, zb_cut W 2425240 _ _ 2425448 rfl, zb_cut W 2425448 _ _ 2425560 rfl, zb_cut W 2425560 _ _ 2425568 rfl,
      zb_cut W 2425568 _ _ 2428928 rfl, zb_cut W 2428928 _ _ 2461696 rfl, zb_cut W 2461696 _ _ 2478080 rfl]
    exact ac_rd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact h

omit [XHost] in
/-- The factors in the order of `hole_rn` (variables only). -/
theorem ac_hole (A Z N T B C H : SepProp) :
    (((A ∗ Z) ∗ (N ∗ (T ∗ B))) ∗ C) ∗ H = ((A ∗ B) ∗ (C ∗ H)) ∗ (N ∗ (Z ∗ T)) := by ac_rfl

omit [XHost] in
/-- A run of zero bytes in three parts, at free sizes. -/
theorem zbytes_three (p : BitVec 64) {n a b c : Nat} (h : n = a + (b + c)) :
    zbytes p n = zbytes p a ∗ (zbytes (p + BitVec.ofNat 64 a) b ∗
      zbytes (p + BitVec.ofNat 64 a + BitVec.ofNat 64 b) c) := by
  subst h
  rw [ConLecheX86.Prove.F9.ClCheck.zbytes_split, ConLecheX86.Prove.F9.ClCheck.zbytes_split]

omit [XHost] in
/-- **Hole is the counts' table, the line reader's memory with its masks' tables, and the rest.** -/
theorem hole_rn (a : CallArgs) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.Hole a =
      (HoleR a ∗ (CntZ (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗ (RdZ (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗ MtZ (ConLecheX86.Prove.F9.ClCheck.Wof a)))) := by
  obtain ⟨h1, -, -, -⟩ := ConLecheX86.F2.Prove.F9.ClCheck.ELM.stack_facts hok
  have c0 := W_STACK_LO.eq_1
  have e : (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi - 8 - 2097152 =
      65011712 + ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi - 8 - 67108864) := by lia
  have a2 : ConLecheX86.Prove.F9.ClCheck.Wof a + 2097152#64 + BitVec.ofNat 64 65011712 =
      ConLecheX86.Prove.F9.ClCheck.Wof a + 67108864#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : ConLecheX86.Prove.F9.ClCheck.Wof a + 2097152#64 + BitVec.ofNat 64 688128 =
      ConLecheX86.Prove.F9.ClCheck.Wof a + 2785280#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : ConLecheX86.Prove.F9.ClCheck.Wof a + 2785280#64 + BitVec.ofNat 64 327680 =
      ConLecheX86.Prove.F9.ClCheck.Wof a + 3112960#64 := by rw [BitVec.add_assoc]; rfl
  have h1 : zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 2097152#64) 65011712 =
      zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 2097152#64) 688128 ∗
        (zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 2785280#64) 327680 ∗
          (MtZ (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗ zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 3135488#64) 63973376)) := by
    have h := zbytes_three (ConLecheX86.Prove.F9.ClCheck.Wof a + 2097152#64) (n := 65011712) (a := 688128) (b := 327680)
      (c := 63995904) (by decide)
    have h' := zbytes_three (ConLecheX86.Prove.F9.ClCheck.Wof a + 3112960#64) (n := 63995904) (a := 20480) (b := 2048) (c := 63973376) (by decide)
    have a5 : ConLecheX86.Prove.F9.ClCheck.Wof a + 3112960#64 + BitVec.ofNat 64 20480 = ConLecheX86.Prove.F9.ClCheck.Wof a + 3133440#64 := by rw [BitVec.add_assoc]; rfl
    have a6 : ConLecheX86.Prove.F9.ClCheck.Wof a + 3133440#64 + BitVec.ofNat 64 2048 = ConLecheX86.Prove.F9.ClCheck.Wof a + 3135488#64 := by rw [BitVec.add_assoc]; rfl
    rw [a5, a6] at h'
    rw [a3, a4, h'] at h
    rw [h, MtZ, sepConj_assoc (zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 3112960#64) 20480)]
  unfold ConLecheX86.F2.Prove.F9.ClCheck.ELM.Hole HoleR CntZ
  rw [e, ConLecheX86.Prove.F9.ClCheck.zbytes_split, a2, h1, rd_split]
  exact ac_hole _ _ _ _ _ _ _

omit [XHost] in
/-- The first run in address order begins with six areas; OVLREC follows them. -/
theorem loAt_low (L : Nat) (M : ConLecheX86.Prove.F0.LayoutMap.LMap) :
    ∃ r, loAt L M = [(2490368, 151552), (W_BVAR, 4 * 65536), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG),
      (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES)] ++
        (W_OVLREC, C_OVLREC) :: r := by
  unfold loAt
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

omit [XHost] in
theorem fitB16 : ConLecheX86.Prove.F0.Layout.Fits 4096 bootA 2097112 := by
  simp only [ConLecheX86.Prove.F0.Layout.Fits, bootA, ConLecheX86.Model.Layout.S_BIH, ConLecheX86.Model.Layout.C_BIH]; lia

theorem carve_holeJ {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (inl : Nat) :
    zbytes (W + 4096#64) 2093016 ∗
        ((RdRest W ∗ zbytes (W + 3135488#64) 63973376) ∗
          (zbytes (W + 67108864#64) (M.stackHi - 8 - 67108864) ∗ zbytes (W + BitVec.ofNat 64 M.stackHi) (L - M.stackHi))) ⊢
      (zeroAreas W bootA ∗ (zeroAreas W (loA M.toLMap) ∗ zeroAreas W (hiAJ M inl))) ∗ anyHeap := by
  have hR : zbytes (W + 4096#64) 2093016 ⊢ zeroAreas W bootA ∗ anyHeap := carve W 4096 bootA 2097112 fitB16
  obtain ⟨r, hr⟩ := loAt_low L M.toLMap
  have hf := fitL hM
  rw [hr] at hf
  obtain ⟨-, -, -, -, -, -, -, hup⟩ := hf
  have h1a : zbytes (W + 3135488#64) 63973376 ⊢ zeroAreas W [(W_BVAR, 4 * 65536), (W_OVL, 16 * C_OVL),
      (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG),
      (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES)] ∗ anyHeap :=
    carve W 3135488 _ 67108864 ⟨by decide, by decide, by decide, by decide, by decide, Nat.le_of_ble_eq_true rfl⟩
  have h1c : (zbytes (W + 2425448#64) 112 ∗ zbytes (W + 2425568#64) 3360) ∗ zbytes (W + 2478080#64) 307200 ⊢ zeroAreas W [(2490368, 151552)] ∗ anyHeap := by
    refine entails_trans (sepConj_mono (entails_anyHeap _)
      (carve W 2478080 [(2490368, 151552)] 2785280 ⟨by decide, (by decide : 2490368 + 151552 ≤ 2785280)⟩)) ?_
    refine entails_trans (Entails.of_eq (sepConj_left_comm _ _ _)) ?_
    exact sepConj_mono_right (entails_anyHeap _)
  have h1b : RdRest W ⊢ zeroAreas W [(2490368, 151552)] ∗ anyHeap := by
    refine entails_trans (sepConj_mono (entails_anyHeap _) h1c) ?_
    refine entails_trans (Entails.of_eq (sepConj_left_comm _ _ _)) ?_
    exact sepConj_mono_right (entails_anyHeap _)
  have h1 : RdRest W ∗ zbytes (W + 3135488#64) 63973376 ⊢ zeroAreas W [(2490368, 151552),
      (W_BVAR, 4 * 65536), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG),
      (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES)] ∗ anyHeap := by
    refine entails_trans (sepConj_mono h1b h1a) (entails_trans (any_any _ _) (Entails.of_eq ?_))
    rw [← zeroAreas_append]
    rfl
  have h1' : zbytes (W + 67108864#64) (M.stackHi - 8 - 67108864) ⊢ zeroAreas W ((W_OVLREC, C_OVLREC) :: r) ∗ anyHeap :=
    carve W 67108864 _ (M.stackHi - 8) ⟨by decide, hup⟩
  have h2 : zbytes (W + BitVec.ofNat 64 M.stackHi) (L - M.stackHi) ⊢ zeroAreas W (hiAtJ L M inl) ∗ anyHeap :=
    carve W M.stackHi (hiAtJ L M inl) L (fitHJ hM inl)
  have hL := entails_trans (sepConj_mono h1 (entails_trans (sepConj_mono h1' h2) (any_any _ _))) (any_any _ _)
  have hH : (RdRest W ∗ zbytes (W + 3135488#64) 63973376) ∗
      (zbytes (W + 67108864#64) (M.stackHi - 8 - 67108864) ∗ zbytes (W + BitVec.ofNat 64 M.stackHi) (L - M.stackHi)) ⊢
      (zeroAreas W (loAt L M.toLMap) ∗ zeroAreas W (hiAtJ L M inl)) ∗ anyHeap := by
    rw [hr, zeroAreas_append, sepConj_assoc (zeroAreas W _) (zeroAreas W _) (zeroAreas W (hiAtJ L M inl))]
    exact hL
  rw [zeroAreas_atJ] at hH
  exact entails_trans (sepConj_mono hR hH) (any_any _ _)

/-! ## The carve of the whole left side -/

def allWJ (a : CallArgs) : List (Nat × BitVec 64) :=
  [(1216, ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a), (2144, ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a),
    (S_WBASE, ConLecheX86.Prove.F9.ClCheck.Wof a), (S_IN_LEN, nb a.b.size),
    (S_WORK_LEN, nb (ConLecheX86.Prove.F9.ClCheck.Lof a))] ++
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.writesNoTopB (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)
      (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size (ConLecheX86.Prove.F9.ClCheck.Lof a) ++
    [(64, 4611686018427387904#64), (1408, a.inp), (1416, 0#64), (1424, 0#64)]

def HsatLo (W : BitVec 64) : SepProp := (W + 2360#64) ↦₃₂ 0xF000#32

omit [XHost] in
theorem cellsAt_allWJ (a : CallArgs) :
    cellsAt (ConLecheX86.Prove.F9.ClCheck.Wof a) (allWJ a) =
      ((((ConLecheX86.Prove.F9.ClCheck.Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
        ((ConLecheX86.Prove.F9.ClCheck.Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
        ((ConLecheX86.Prove.F9.ClCheck.Wof a + BitVec.ofNat 64 S_WBASE) ↦₆₄ ConLecheX86.Prove.F9.ClCheck.Wof a) ∗
        ((ConLecheX86.Prove.F9.ClCheck.Wof a + BitVec.ofNat 64 S_IN_LEN) ↦₆₄ nb a.b.size) ∗
        ((ConLecheX86.Prove.F9.ClCheck.Wof a + BitVec.ofNat 64 S_WORK_LEN) ↦₆₄ nb (ConLecheX86.Prove.F9.ClCheck.Lof a)) ∗
        emp) ∗
      cellsAt (ConLecheX86.Prove.F9.ClCheck.Wof a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.writesNoTopB (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)
          (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size (ConLecheX86.Prove.F9.ClCheck.Lof a))) ∗
      (((ConLecheX86.Prove.F9.ClCheck.Wof a + 64#64) ↦₆₄ 4611686018427387904#64) ∗
        ((ConLecheX86.Prove.F9.ClCheck.Wof a + 1408#64) ↦₆₄ a.inp) ∗
        ((ConLecheX86.Prove.F9.ClCheck.Wof a + 1416#64) ↦₆₄ 0#64) ∗
        ((ConLecheX86.Prove.F9.ClCheck.Wof a + 1424#64) ↦₆₄ 0#64) ∗ emp) := by
  rw [allWJ, ConLecheX86.Prove.F0.Layout.cellsAt_append, ConLecheX86.Prove.F0.Layout.cellsAt_append]
  simp only [ConLecheX86.Compose.Bridge.FrPreSplit.cellsAt_cons', ConLecheX86.Compose.Bridge.FrPreSplit.cellsAt_nil']

omit [XHost] in
theorem zeroAreas_allAreasJ (W : BitVec 64) (M : LMap) (inl : Nat) :
    zeroAreas W ((allAreasJ M inl).map Prod.snd) =
      (zeroAreas W bootA ∗ zeroAreas W (loA M.toLMap)) ∗ zeroAreas W (hiAJ M inl) := by
  rw [allAreasJ_snd, zeroAreas_append, zeroAreas_append]

omit [XHost] in
theorem carve_acJ (A Bw r1 r2 r3 WN G HL f1 f2 f3 f4 ZO GH HH zB zL zH AH R : SepProp) :
    A ∗ Bw ∗ ((r1 ∗ r2 ∗ r3) ∗ WN ∗ G ∗ HL ∗ (f1 ∗ f2 ∗ f3 ∗ f4 ∗ ZO ∗ GH ∗ HH)) ∗ ((zB ∗ (zL ∗ zH)) ∗ AH) ∗ R =
      ((((A ∗ Bw ∗ r1 ∗ r2 ∗ r3 ∗ emp) ∗ WN) ∗ (f1 ∗ f2 ∗ f3 ∗ f4 ∗ emp)) ∗ ZO ∗ ((zB ∗ zL) ∗ zH)) ∗
        (G ∗ GH) ∗ HL ∗ (HH ∗ AH) ∗ R := by
  simp only [sepConj_emp]
  ac_rfl

theorem carve_allJ (a : CallArgs) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (R : SepProp) :
    ((ConLecheX86.Prove.F9.ClCheck.Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
        ((ConLecheX86.Prove.F9.ClCheck.Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
        ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElOut a ∗
        zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 4096#64) 2093016 ∗ HoleR a ∗ R ⊢
      Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (allWJ a) ConLecheX86.F2.Prove.F9.ClCheck.ELJ.zeroOffsJ
          (allAreasJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) ∗
        ConLecheX86.Compose.Bridge.FrPreSplitJ.GenH (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗
        HsatLo (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗ anyHeap ∗ R := by
  have hZ : zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 4096#64) 2093016 ∗ HoleR a ⊢
      (zeroAreas (ConLecheX86.Prove.F9.ClCheck.Wof a) bootA ∗
        (zeroAreas (ConLecheX86.Prove.F9.ClCheck.Wof a) (loA (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap) ∗
          zeroAreas (ConLecheX86.Prove.F9.ClCheck.Wof a) (hiAJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size))) ∗
        anyHeap :=
    carve_holeJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size
  rw [← sepConj_assoc (zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 4096#64) 2093016)
    (HoleR a) R]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hZ)))) ?_
  unfold Cells3 ConLecheX86.Compose.Bridge.FrPreSplitJ.GenH HsatLo ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElOut
    ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElF ConLecheX86.F2.Prove.F0.LayoutJoinM.readCells
  rw [cellsAt_allWJ a, zeroAreas_allAreasJ]
  refine entails_trans (Entails.of_eq (carve_acJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_anyHeap _))))

/-! ## The frame's part of the carve -/

omit [XHost] in
#kernel_rfl allWJ_fr_fn (fun (a : CallArgs) => (allWJ a).filter (fun p => inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ p.1))
  (fun (a : CallArgs) => ConLecheX86.F2.Compose.FrPost.FrameJ.frWordsJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)
        (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size (ConLecheX86.Prove.F9.ClCheck.Lof a))

omit [XHost] in
theorem allWJ_fr (a : CallArgs) :
    (allWJ a).filter (fun p => inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ p.1) =
      ConLecheX86.F2.Compose.FrPost.FrameJ.frWordsJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)
        (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size (ConLecheX86.Prove.F9.ClCheck.Lof a) := congrFun allWJ_fr_fn a

omit [XHost] in
#kernel_rfl zeroOffsJ_fr_fn (ConLecheX86.F2.Prove.F9.ClCheck.ELJ.zeroOffsJ.filter (inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ))
  (ConLecheX86.F2.Compose.FrPost.FrameJ.frZerosJ)

omit [XHost] in
theorem zeroOffsJ_fr :
    ConLecheX86.F2.Prove.F9.ClCheck.ELJ.zeroOffsJ.filter (inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ) =
      ConLecheX86.F2.Compose.FrPost.FrameJ.frZerosJ := zeroOffsJ_fr_fn

omit [XHost] in
theorem allAreasJ_fr (M : LMap) (inl : Nat) :
    ((allAreasJ M inl).filter (fun p => inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ p.1)).map Prod.snd =
      ConLecheX86.F2.Compose.FrPost.FrameJ.frAreasJ M := by
  rfl

def RestJ (a : CallArgs) : SepProp :=
  Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a)
    ((allWJ a).filter (fun p => !inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ p.1))
    (ConLecheX86.F2.Prove.F9.ClCheck.ELJ.zeroOffsJ.filter (fun o => !inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ o))
    ((allAreasJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size).filter
      (fun p => !inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ p.1))

theorem frPart_eq (a : CallArgs) :
    Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a)
        ((allWJ a).filter (fun p => inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ p.1))
        (ConLecheX86.F2.Prove.F9.ClCheck.ELJ.zeroOffsJ.filter (inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ))
        ((allAreasJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size).filter
          (fun p => inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ p.1)) ∗
        ConLecheX86.Compose.Bridge.FrPreSplitJ.GenH (ConLecheX86.Prove.F9.ClCheck.Wof a) =
      ConLecheX86.F2.Compose.FrPost.FrameJ.FrLayoutJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)
        (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size (ConLecheX86.Prove.F9.ClCheck.Lof a) := by
  unfold Cells3 ConLecheX86.Compose.Bridge.FrPreSplitJ.GenH ConLecheX86.F2.Compose.FrPost.FrameJ.FrLayoutJ
  rw [allWJ_fr a, zeroOffsJ_fr, allAreasJ_fr]
  simp only [sepConj_assoc]
  try rfl

theorem frame_takeJ (a : CallArgs) :
    Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (allWJ a) ConLecheX86.F2.Prove.F9.ClCheck.ELJ.zeroOffsJ
          (allAreasJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) ∗
        ConLecheX86.Compose.Bridge.FrPreSplitJ.GenH (ConLecheX86.Prove.F9.ClCheck.Wof a) =
      ConLecheX86.F2.Compose.FrPost.FrameJ.FrLayoutJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)
          (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size (ConLecheX86.Prove.F9.ClCheck.Lof a) ∗ RestJ a := by
  rw [ConLecheX86.Compose.Bridge.FrPreSplitM.take (ConLecheX86.Prove.F9.ClCheck.Wof a) (allWJ a)
    ConLecheX86.F2.Prove.F9.ClCheck.ELJ.zeroOffsJ (allAreasJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size)
    ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ]
  refine (ConLecheX86.Compose.Bridge.FrPreSplitJ.swap3 _ _ _).trans ?_
  exact congrArg (· ∗ RestJ a) (frPart_eq a)

theorem frame_splitJ (a : CallArgs) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (R : SepProp) :
    ((ConLecheX86.Prove.F9.ClCheck.Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
        ((ConLecheX86.Prove.F9.ClCheck.Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
        ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElOut a ∗
        zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 4096#64) 2093016 ∗ HoleR a ∗ R ⊢
      ConLecheX86.F2.Compose.FrPost.FrameJ.FrLayoutJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)
          (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size (ConLecheX86.Prove.F9.ClCheck.Lof a) ∗
        (RestJ a ∗ HsatLo (ConLecheX86.Prove.F9.ClCheck.Wof a)) ∗ anyHeap ∗ R := by
  refine entails_trans (carve_allJ a hok R) (Entails.of_eq ?_)
  rw [← sepConj_assoc (Cells3 _ _ _ _) (ConLecheX86.Compose.Bridge.FrPreSplitJ.GenH _), frame_takeJ a]
  simp only [sepConj_assoc]

end ConLecheX86.F2.Compose.Bridge.FrPreSplitJ
