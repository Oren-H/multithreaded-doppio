import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.Bridge.FrPreSplitJ
import ConLecheX86.F2.Compose.Bridge.FrPreSplitM
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Compose.FrPost.FrameJ

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt zeroAreas zeroAreas_append carve Fits any_any)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM)
open ConLecheX86.F2.Prove.F0.LayoutM (lgT2M lgT1M)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small)
open ConLecheX86.Prove.F9.ClCheck (zbytes)
open ConLecheX86.Compose.Bridge.FrPreSplit (bootA fitB zeroAreas_perm')
open ConLecheX86.Compose.Bridge.FrPreSplitM (loA loAS loAt)
open ConLecheX86.F2.Compose.Bridge.FrPreSplitM (fitL)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3)

namespace ConLecheX86.F2.Compose.Bridge.FrPreSplitJ
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The areas with T15 and LBV -/

def hiAJ (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [(M.xstk, M.cXstk), (M.limb, M.cLimb),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog), (M.inst, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (M.lbv, C_LBV_BYTES),
   (M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES),
   (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.decl, 32 * M.cDecl), (M.block, 8 * M.cBlock), (M.order, 4 * M.cDecl),
   (M.tail, M.cPbuf), (M.indbuf, M.cPbuf), (M.rulebuf, M.cPbuf), (M.listbuf, M.cPbuf), (M.strbuf, M.cStrbuf),
   (M.ord, M.cOrd), (M.ib, M.cIb), (M.nmap, 4 * M.cIdmap), (M.lmap, 4 * M.cIdmap), (M.emap, 4 * M.cIdmap),
   (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (M.t2m, 8 * 2 ^ lgT2M M inl), (M.t1m, 8 * 2 ^ lgT1M M inl),
   (M.arena, 2 ^ EL_UNIT_SHIFT * M.arenaLimit), (M.tapp, 4 * 2 ^ lgAppM M.toLMap inl),
   (M.tlam, 4 * 2 ^ lgLamM M.toLMap inl), (M.tpi, 4 * 2 ^ lgPiM M.toLMap inl), (M.tgen, 8 * 2 ^ lgGenM M.toLMap inl),
   (M.hoistix, M.cHoistix), (M.env, M.cEnv)]

def hiASJ (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [(M.limb, M.cLimb), (M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES), (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG),
   (M.tlam, 4 * 2 ^ lgLamM M.toLMap inl), (M.tpi, 4 * 2 ^ lgPiM M.toLMap inl), (M.tgen, 8 * 2 ^ lgGenM M.toLMap inl),
   (M.tapp, 4 * 2 ^ lgAppM M.toLMap inl), (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.lbv, C_LBV_BYTES),
   (M.t1m, 8 * 2 ^ lgT1M M inl), (M.t2m, 8 * 2 ^ lgT2M M inl),
   (M.arena, 2 ^ EL_UNIT_SHIFT * M.arenaLimit), (M.nmap, 4 * M.cIdmap), (M.lmap, 4 * M.cIdmap),
   (M.emap, 4 * M.cIdmap), (M.hoistix, M.cHoistix)]

/-- Hole's second run in the address order at L. -/
def hiAtJ (L : Nat) (M : LMap) (inl : Nat) : List (Nat × Nat) := if W_END ≤ L then hiAJ M inl else hiASJ M inl

def allAreasJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) :=
  [(S_BIH, S_BIH, 4 * C_BIH),
   (W_BVAR, W_BVAR, 4 * 65536), (W_OVL, W_OVL, 16 * C_OVL), (W_OVLMAP, W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES),
   (W_OVLREC, W_OVLREC, C_OVLREC), (W_PN, W_PN, C_PN),(276824064, 276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (W_STACK_LO, W_STACK_LO, M.stackHi - 8 - W_STACK_LO),
   (W_XSTK, M.xstk, M.cXstk), (W_LIMB, M.limb, M.cLimb),
   (W_RULET, M.rulet, 16 * 2 ^ M.sideMaxLog), (W_LEQV, M.leqv, 16 * 2 ^ M.sideMaxLog),
   (W_INST, M.inst, 16 * 2 ^ M.sideMaxLog), (W_WALK, M.walk, C_WALK_KINDS * C_WALK_BYTES),
   (W_LOCAL, M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (W_LBV, M.lbv, C_LBV_BYTES),
   (ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL, M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES),
   (W_PAIR, M.pair, 32 * 2 ^ M.pairMaxLog),
   (W_DECL, M.decl, 32 * M.cDecl), (W_BLOCK, M.block, 8 * M.cBlock), (W_ORDER, M.order, 4 * M.cDecl),
   (W_TAIL, M.tail, M.cPbuf), (W_INDBUF, M.indbuf, M.cPbuf), (W_RULEBUF, M.rulebuf, M.cPbuf),
   (W_LISTBUF, M.listbuf, M.cPbuf), (W_STRBUF, M.strbuf, M.cStrbuf),
   (W_ORD, M.ord, M.cOrd), (W_IB, M.ib, M.cIb), (W_NMAP, M.nmap, 4 * M.cIdmap), (W_LMAP, M.lmap, 4 * M.cIdmap),
   (W_EMAP, M.emap, 4 * M.cIdmap),
   (W_XREC, M.xrec, 2 ^ XR_SHIFT * M.cXrec), (W_XMAP, M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (W_T2M, M.t2m, 8 * 2 ^ lgT2M M inl), (W_T1M, M.t1m, 8 * 2 ^ lgT1M M inl),
   (W_ARENA, M.arena, 2 ^ EL_UNIT_SHIFT * M.arenaLimit), (W_TAPP, M.tapp, 4 * 2 ^ lgAppM M.toLMap inl),
   (W_TLAM, M.tlam, 4 * 2 ^ lgLamM M.toLMap inl), (W_TPI, M.tpi, 4 * 2 ^ lgPiM M.toLMap inl),
   (W_TGEN, M.tgen, 8 * 2 ^ lgGenM M.toLMap inl),
   (W_HOISTIX, M.hoistix, M.cHoistix), (W_ENV, M.env, M.cEnv)]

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
    W_STACK_HI_SM, W_LIMB_SM, C_LIMB_SM, W_PAIR_SM, C_PAIR_MAXLOG_SM, W_XMAP_SM, C_XMAP_MAXLOG_SM, W_XREC_SM,
    C_XREC_SM, XR_SHIFT, W_TLAM_SM, W_TPI_SM, W_TGEN_SM, W_TAPP_SM, W_ARENA_SM, W_T2M_SM, W_T2M_SM2, C_T1M_SM_LOG,
    C_T2M_SM_SZLOG, C_TAPP_MAXLOG_SM, C_TLAM_MAXLOG_SM, C_TPI_MAXLOG_SM, C_TGEN_MAXLOG_SM, EL_UNIT_SHIFT, W_SMALL_MIN, W_LOCAL_SM, W_LBV_SM, C_LOCAL_MAXLOG, C_LBV_BYTES,
    ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_SM, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES] at hL hR hE hA hB hP hG ⊢
  and_intros <;> omega

theorem fitHFJ (inl L : Nat) (hL : W_END ≤ L) : Fits full.stackHi (hiAJ full inl) L := by
  have hA : 2 ^ lgAppM full.toLMap inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hB : 2 ^ lgLamM full.toLMap inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hP : 2 ^ lgPiM full.toLMap inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hG : 2 ^ lgGenM full.toLMap inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hT2 : 2 ^ lgT2M full inl ≤ 2 ^ C_T2M_MAXLOG := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hT1 : 2 ^ lgT1M full inl ≤ 2 ^ C_T2M_MAXLOG := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  simp only [hiAJ, Fits]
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
    C_XMAP_MAXLOG, C_ARENA_WORDS, C_HOISTIX, C_ENV, EL_UNIT_SHIFT, C_T2M_MAXLOG, W_LOCAL, W_LBV, C_LOCAL_MAXLOG,
    C_LBV_BYTES, ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES] at hL hT2 hT1 ⊢
  and_intros <;> (first | exact trivial | omega)

theorem fitHJ {M : LMap} {L : Nat} (hM : M.Is L) (inl : Nat) : Fits M.stackHi (hiAtJ L M inl) L := by
  rcases hM with ⟨rfl, hL⟩ | ⟨rfl, hL, hL'⟩
  · simp only [hiAtJ, hL, ↓reduceIte]; exact fitHFJ inl L hL
  · have hn : ¬ W_END ≤ L := Nat.not_le.mpr hL'
    simp only [hiAtJ, hn, ↓reduceIte]; exact fitHSJ L inl hL

def smallIdxJ : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 22, 23, 24, 25, 26, 27, 7, 11, 12, 13, 14, 9, 19, 20, 21, 42, 28, 8, 10, 17, 18, 33, 15, 38, 39, 40, 37, 32, 16, 35, 34, 36, 29, 30, 31, 41]

set_option maxRecDepth 100000 in
theorem smallIdxJ_perm : smallIdxJ.Perm (List.range 43) := by decide

def atIdxJ (M : LMap) (inl i : Nat) : Nat × Nat := (loA M.toLMap ++ hiAJ M inl).getD i (0, 0)

theorem perm_smallJ (M : LMap) (inl : Nat) :
    (loAS M.toLMap ++ hiASJ M inl).Perm (loA M.toLMap ++ hiAJ M inl) := by
  have e1 : loAS M.toLMap ++ hiASJ M inl = smallIdxJ.map (atIdxJ M inl) := rfl
  have e2 : (List.range 43).map (atIdxJ M inl) = loA M.toLMap ++ hiAJ M inl := rfl
  have h := List.Perm.map (atIdxJ M inl) smallIdxJ_perm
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
  · have h0 : ¬ ConLecheX86.Model.Layout.W_END ≤ L := h
    simp only [loAt, hiAtJ, h, h0, ↓reduceIte]
    rw [← zeroAreas_append, ← zeroAreas_append]
    exact zeroAreas_perm' W (perm_smallJ M inl)

/-- The bytes of the renumbering tables. -/
def RnZ (W : BitVec 64) : SepProp := zbytes (W + 54525952#64) 12582912

/-- Hole without the renumbering tables: the first run below and above them, and the second run. -/
def HoleR (a : CallArgs) : SepProp :=
  zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 2097152#64) 52428800 ∗
    (zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 67108864#64)
        ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi - 8 - 67108864) ∗
      zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi)
        (ConLecheX86.Prove.F9.ClCheck.Lof a - (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi))

omit [XHost] in
/-- The third factor to the end (variables only). -/
theorem ac_hole (A R C H : SepProp) : (A ∗ (R ∗ C)) ∗ H = (A ∗ (C ∗ H)) ∗ R := by ac_rfl

omit [XHost] in
/-- **Hole is the renumbering tables and the rest.** -/
theorem hole_rn (a : CallArgs) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) :
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.Hole a = (HoleR a ∗ RnZ (ConLecheX86.Prove.F9.ClCheck.Wof a)) := by
  obtain ⟨h1, -, -, -⟩ := ConLecheX86.F2.Prove.F9.ClCheck.ELM.stack_facts hok
  have c0 := W_STACK_LO.eq_1
  have e : (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi - 8 - 2097152 =
      52428800 + (12582912 + ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi - 8 - 67108864)) := by omega
  have a1 : ConLecheX86.Prove.F9.ClCheck.Wof a + 2097152#64 + BitVec.ofNat 64 52428800 =
      ConLecheX86.Prove.F9.ClCheck.Wof a + 54525952#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : ConLecheX86.Prove.F9.ClCheck.Wof a + 54525952#64 + BitVec.ofNat 64 12582912 =
      ConLecheX86.Prove.F9.ClCheck.Wof a + 67108864#64 := by rw [BitVec.add_assoc]; rfl
  unfold ConLecheX86.F2.Prove.F9.ClCheck.ELM.Hole HoleR RnZ
  rw [e, ConLecheX86.Prove.F9.ClCheck.zbytes_split, a1, ConLecheX86.Prove.F9.ClCheck.zbytes_split, a2]
  exact ac_hole _ _ _ _

omit [XHost] in
/-- The first run in address order begins with the four areas below the renumbering tables; OVLREC follows them. -/
theorem loAt_low (L : Nat) (M : ConLecheX86.Prove.F0.LayoutMap.LMap) :
    ∃ r, loAt L M = [(W_BVAR, 4 * 65536), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG),
      (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES)] ++
        (W_OVLREC, C_OVLREC) :: r := by
  unfold loAt
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem carve_holeJ {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (inl : Nat) :
    zbytes (W + 4096#64) 2093048 ∗
        (zbytes (W + 2097152#64) 52428800 ∗
          (zbytes (W + 67108864#64) (M.stackHi - 8 - 67108864) ∗ zbytes (W + BitVec.ofNat 64 M.stackHi) (L - M.stackHi))) ⊢
      (zeroAreas W bootA ∗ (zeroAreas W (loA M.toLMap) ∗ zeroAreas W (hiAJ M inl))) ∗ anyHeap := by
  have hR : zbytes (W + 4096#64) 2093048 ⊢ zeroAreas W bootA ∗ anyHeap := carve W 4096 bootA 2097144 fitB
  obtain ⟨r, hr⟩ := loAt_low L M.toLMap
  have hf := fitL hM
  rw [hr] at hf
  obtain ⟨-, -, -, -, -, hup⟩ := hf
  have h1 : zbytes (W + 2097152#64) 52428800 ⊢ zeroAreas W [(W_BVAR, 4 * 65536), (W_OVL, 16 * C_OVL),
      (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG),
      (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES)] ∗ anyHeap :=
    carve W 2097152 _ 54525952 ⟨by decide, by decide, by decide, by decide, Nat.le_of_ble_eq_true rfl⟩
  have h1' : zbytes (W + 67108864#64) (M.stackHi - 8 - 67108864) ⊢ zeroAreas W ((W_OVLREC, C_OVLREC) :: r) ∗ anyHeap :=
    carve W 67108864 _ (M.stackHi - 8) ⟨by decide, hup⟩
  have h2 : zbytes (W + BitVec.ofNat 64 M.stackHi) (L - M.stackHi) ⊢ zeroAreas W (hiAtJ L M inl) ∗ anyHeap :=
    carve W M.stackHi (hiAtJ L M inl) L (fitHJ hM inl)
  have hL := entails_trans (sepConj_mono h1 (entails_trans (sepConj_mono h1' h2) (any_any _ _))) (any_any _ _)
  have hH : zbytes (W + 2097152#64) 52428800 ∗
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
        zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 4096#64) 2093048 ∗ HoleR a ∗ R ⊢
      Cells3 (ConLecheX86.Prove.F9.ClCheck.Wof a) (allWJ a) ConLecheX86.F2.Prove.F9.ClCheck.ELJ.zeroOffsJ
          (allAreasJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size) ∗
        ConLecheX86.Compose.Bridge.FrPreSplitJ.GenH (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗
        HsatLo (ConLecheX86.Prove.F9.ClCheck.Wof a) ∗ anyHeap ∗ R := by
  have hZ : zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 4096#64) 2093048 ∗ HoleR a ⊢
      (zeroAreas (ConLecheX86.Prove.F9.ClCheck.Wof a) bootA ∗
        (zeroAreas (ConLecheX86.Prove.F9.ClCheck.Wof a) (loA (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).toLMap) ∗
          zeroAreas (ConLecheX86.Prove.F9.ClCheck.Wof a) (hiAJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a) a.b.size))) ∗
        anyHeap :=
    carve_holeJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hok) (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size
  rw [← sepConj_assoc (zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 4096#64) 2093048)
    (HoleR a) R]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hZ)))) ?_
  unfold Cells3 ConLecheX86.Compose.Bridge.FrPreSplitJ.GenH HsatLo ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElOut
    ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElF ConLecheX86.F2.Prove.F0.LayoutJoinM.readCells
  rw [cellsAt_allWJ a, zeroAreas_allAreasJ]
  refine entails_trans (Entails.of_eq (carve_acJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_anyHeap _))))

/-! ## The frame's part of the carve -/

omit [XHost] in
set_option maxHeartbeats 2000000 in
theorem allWJ_fr (a : CallArgs) :
    (allWJ a).filter (fun p => inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ p.1) =
      ConLecheX86.F2.Compose.FrPost.FrameJ.frWordsJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)
        (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size (ConLecheX86.Prove.F9.ClCheck.Lof a) := by
  rfl

omit [XHost] in
set_option maxRecDepth 100000 in
theorem zeroOffsJ_fr :
    ConLecheX86.F2.Prove.F9.ClCheck.ELJ.zeroOffsJ.filter (inT ConLecheX86.Compose.Bridge.FrPreSplitJ.frOffsJ) =
      ConLecheX86.F2.Compose.FrPost.FrameJ.frZerosJ := by
  decide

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
        zbytes (ConLecheX86.Prove.F9.ClCheck.Wof a + 4096#64) 2093048 ∗ HoleR a ∗ R ⊢
      ConLecheX86.F2.Compose.FrPost.FrameJ.FrLayoutJ (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)
          (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size (ConLecheX86.Prove.F9.ClCheck.Lof a) ∗
        (RestJ a ∗ HsatLo (ConLecheX86.Prove.F9.ClCheck.Wof a)) ∗ anyHeap ∗ R := by
  refine entails_trans (carve_allJ a hok R) (Entails.of_eq ?_)
  rw [← sepConj_assoc (Cells3 _ _ _ _) (ConLecheX86.Compose.Bridge.FrPreSplitJ.GenH _), frame_takeJ a]
  simp only [sepConj_assoc]

end ConLecheX86.F2.Compose.Bridge.FrPreSplitJ
