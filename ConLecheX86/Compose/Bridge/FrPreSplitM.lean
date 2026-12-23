import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.Bridge.FrPreSplit
import ConLecheX86.Prove.F9.FrPreLCells
import ConLecheX86.Prove.F9.FrPreLCellsM
import ConLecheX86.Compose.Bridge.FrPreHcells
import ConLecheX86.Compose.Bridge.FrPreHcellsM
import ConLecheX86.Compose.Bridge.FrPreIds
import ConLecheX86.Compose.Bridge.FrPreIdsM
import ConLecheX86.Compose.Values.FrPreDecl
import ConLecheX86.Compose.Values.FrPreDeclM
import ConLecheX86.Prove.F9.FrPreWords
import ConLecheX86.Prove.F9.ClFixed
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F9.ClPartsEL
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutSpecM
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutCapM
import ConLecheX86.Prove.F10.HoistSpec
import ConLecheX86.M1.Layout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt zeroAreas zeroOffs cellsAt_append cellsAt_perm zeroAreas_append
  carve Fits any_any readCells)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK ElOut ElF Hole top B elx writesNoTopB zeroOffsC mapOf mapOf_is
  mapOf_full)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells ownWords)
open ConLecheX86.Prove.F9.FrPreLCells (lrecWords)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F10.Hoist (hoistV depsA depsBytes)
open ConLecheX86.Compose.Bridge.FrPreHcellsM (hiOf hcells_of_layout)
open ConLecheX86.Compose.Values.FrPreDeclM (declImg0 declCells_init)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT T3 T6 takenZ taken2Z bootA fitB cellsAt_take' cellsAt_map_take
  zeroAreas_perm' cellsAt_cons' cellsAt_nil')

namespace ConLecheX86.Compose.Bridge.FrPreSplitM

def loA (M : LMap) : List (Nat × Nat) :=
  [(2490368, 147456), (W_BVAR, 4 * 65536), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN),(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES),
   (W_STACK_LO, M.stackHi - 8 - W_STACK_LO)]

theorem loA_full : loA full = FrPreSplit.loA := rfl

def hiA (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [(M.xstk, M.cXstk), (M.limb, M.cLimb),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog), (M.inst, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.decl, 32 * M.cDecl), (M.block, 8 * M.cBlock), (M.order, 4 * M.cDecl),
   (M.tail, M.cPbuf), (M.indbuf, M.cPbuf), (M.rulebuf, M.cPbuf), (M.listbuf, M.cPbuf), (M.strbuf, M.cStrbuf),
   (M.ord, M.cOrd), (M.ib, M.cIb), (M.nmap, 4 * M.cIdmap), (M.lmap, 4 * M.cIdmap), (M.emap, 4 * M.cIdmap),
   (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (M.arena, 8 * M.arenaLimit), (M.tapp, 4 * 2 ^ lgAppM M inl), (M.tlam, 4 * 2 ^ lgLamM M inl),
   (M.tpi, 4 * 2 ^ lgPiM M inl), (M.tgen, 8 * 2 ^ lgGenM M inl),
   (M.hoistix, M.cHoistix), (M.env, M.cEnv)]

theorem hiA_full (inl : Nat) : hiA full inl = (FrPreSplit.hiA inl).map xfix := by
  simp (disch := decide) only [FrPreSplit.hiA, List.map_cons, List.map_nil, xfix_xrec, xfix_of_ne]
  rfl

def allAreas (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) :=
  [(S_BIH, S_BIH, 4 * C_BIH),
   (2490368, 2490368, 147456), (W_BVAR, W_BVAR, 4 * 65536), (W_OVL, W_OVL, 16 * C_OVL), (W_OVLMAP, W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES),
   (W_OVLREC, W_OVLREC, C_OVLREC), (W_PN, W_PN, C_PN),(276824064, 276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (W_STACK_LO, W_STACK_LO, M.stackHi - 8 - W_STACK_LO),
   (W_XSTK, M.xstk, M.cXstk), (W_LIMB, M.limb, M.cLimb),
   (W_RULET, M.rulet, 16 * 2 ^ M.sideMaxLog), (W_LEQV, M.leqv, 16 * 2 ^ M.sideMaxLog),
   (W_INST, M.inst, 16 * 2 ^ M.sideMaxLog), (W_WALK, M.walk, C_WALK_KINDS * C_WALK_BYTES),
   (W_PAIR, M.pair, 32 * 2 ^ M.pairMaxLog),
   (W_DECL, M.decl, 32 * M.cDecl), (W_BLOCK, M.block, 8 * M.cBlock), (W_ORDER, M.order, 4 * M.cDecl),
   (W_TAIL, M.tail, M.cPbuf), (W_INDBUF, M.indbuf, M.cPbuf), (W_RULEBUF, M.rulebuf, M.cPbuf),
   (W_LISTBUF, M.listbuf, M.cPbuf), (W_STRBUF, M.strbuf, M.cStrbuf),
   (W_ORD, M.ord, M.cOrd), (W_IB, M.ib, M.cIb), (W_NMAP, M.nmap, 4 * M.cIdmap), (W_LMAP, M.lmap, 4 * M.cIdmap),
   (W_EMAP, M.emap, 4 * M.cIdmap),
   (W_XREC, M.xrec, 2 ^ XR_SHIFT * M.cXrec), (W_XMAP, M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (W_ARENA, M.arena, 8 * M.arenaLimit), (W_TAPP, M.tapp, 4 * 2 ^ lgAppM M inl),
   (W_TLAM, M.tlam, 4 * 2 ^ lgLamM M inl), (W_TPI, M.tpi, 4 * 2 ^ lgPiM M inl),
   (W_TGEN, M.tgen, 8 * 2 ^ lgGenM M inl),
   (W_HOISTIX, M.hoistix, M.cHoistix), (W_ENV, M.env, M.cEnv)]

theorem allAreas_snd (M : LMap) (inl : Nat) : (allAreas M inl).map Prod.snd = bootA ++ loA M ++ hiA M inl := rfl

/-- An untagged list, each area tagged by its own offset (the full map's lists). -/
def tag (l : List (Nat × Nat)) : List (Nat × Nat × Nat) := l.map (fun p => (p.1, p))

theorem map_snd_tag (l : List (Nat × Nat)) : (tag l).map Prod.snd = l := by
  induction l with
  | nil => rfl
  | cons p l ih => exact congrArg (p :: ·) ih

/-- A filter by tag of a list tagged by its own offsets is the filter by offset. -/
theorem filter_tag (l : List (Nat × Nat)) (q : Nat → Bool) :
    (tag l).filter (fun x => q x.1) = tag (l.filter (fun p => q p.1)) := by
  unfold tag
  rw [List.filter_map]
  rfl

/-- At the full map every tag is the area's own offset. -/
theorem allAreas_full0 (inl : Nat) : allAreas full inl = tag (bootA ++ loA full ++ hiA full inl) := rfl

theorem bootA_xfix : bootA.map xfix = bootA := by decide

theorem loA_xfix : FrPreSplit.loA.map xfix = FrPreSplit.loA := by decide

theorem allAreas_full (inl : Nat) : allAreas full inl = tag ((FrPreSplit.allAreas inl).map xfix) := by
  rw [allAreas_full0, hiA_full, loA_full, FrPreSplit.allAreas, List.map_append, List.map_append, bootA_xfix,
    loA_xfix]

/-! ## The address order at L -/

/-- Hole's first run of the SMALL map in address order: the low areas, the buffers, the side tables, WALK, XSTK,
DECL, BLOCK, ORDER, ENV, IB (which ends at `W_STACK_LO`), then the stack range without the call slot. -/
def loAS (M : LMap) : List (Nat × Nat) :=
  [(2490368, 147456), (W_BVAR, 4 * 65536), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN),(276824064, 58720256),
   (M.tail, M.cPbuf), (M.indbuf, M.cPbuf), (M.rulebuf, M.cPbuf), (M.listbuf, M.cPbuf), (M.strbuf, M.cStrbuf),
   (M.ord, M.cOrd), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog),
   (M.inst, 16 * 2 ^ M.sideMaxLog), (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.xstk, M.cXstk),
   (M.decl, 32 * M.cDecl), (M.block, 8 * M.cBlock), (M.order, 4 * M.cDecl), (M.env, M.cEnv), (M.ib, M.cIb),
   (W_STACK_LO, M.stackHi - 8 - W_STACK_LO)]

/-- Hole's second run of the SMALL map in address order: LIMB, PAIR, XMAP, the four hot tables' used
prefixes (T_LAM, T_PI, T_GEN, T_APP), XREC (since the join: 32-byte records, above T_APP), the arena up to the parse's room, the three id maps, HOISTIX. -/
def hiAS (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [(M.limb, M.cLimb), (M.pair, 32 * 2 ^ M.pairMaxLog), (M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (M.tlam, 4 * 2 ^ lgLamM M inl), (M.tpi, 4 * 2 ^ lgPiM M inl), (M.tgen, 8 * 2 ^ lgGenM M inl),
   (M.tapp, 4 * 2 ^ lgAppM M inl), (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.arena, 8 * M.arenaLimit), (M.nmap, 4 * M.cIdmap), (M.lmap, 4 * M.cIdmap),
   (M.emap, 4 * M.cIdmap), (M.hoistix, M.cHoistix)]

def loAt (L : Nat) (M : LMap) : List (Nat × Nat) := if W_END ≤ L then loA M else loAS M

/-- Hole's second run in the address order at L. -/
def hiAt (L : Nat) (M : LMap) (inl : Nat) : List (Nat × Nat) := if W_END ≤ L then hiA M inl else hiAS M inl

theorem fitLS (L : Nat) : Fits 2097152 (loAS (small L)) ((small L).stackHi - 8) := by
  simp only [ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES, ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES, Fits, loAS, small, W_BVAR, W_OVL, C_OVL, W_OVLMAP, C_OVLMAP_LOG, W_OVLREC, C_OVLREC, W_PN, C_PN,
    W_TAIL_SM, C_PBUF_SM, W_INDBUF_SM, W_RULEBUF_SM, W_LISTBUF_SM, W_STRBUF_SM, C_STRBUF_SM, W_ORD_SM, C_ORD_SM,
    W_RULET_SM, W_LEQV_SM, W_INST_SM, C_SIDE_MAXLOG_SM, W_WALK_SM, C_WALK_KINDS, C_WALK_BYTES, W_XSTK_SM, C_XSTK_SM,
    W_DECL_SM, C_DECL_SM, W_BLOCK_SM, C_BLOCK_SM, W_ORDER_SM, W_ENV_SM, C_ENV_SM, W_IB_SM, C_IB_SM, W_STACK_LO,
    W_STACK_HI_SM]
  omega

theorem fitHS (L inl : Nat) (hL : W_SMALL_MIN ≤ L) : Fits (small L).stackHi (hiAS (small L) inl) L := by
  have hA : 2 ^ lgAppM (small L) inl ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hB : 2 ^ lgLamM (small L) inl ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hP : 2 ^ lgPiM (small L) inl ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hG : 2 ^ lgGenM (small L) inl ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hR := smTop_le_words hL
  have hE : (small L).endB ≤ L := (small_OK hL).endB_le
  simp only [hiAS, Fits]
  generalize 2 ^ lgAppM (small L) inl = xA at hA ⊢
  generalize 2 ^ lgLamM (small L) inl = xB at hB ⊢
  generalize 2 ^ lgPiM (small L) inl = xP at hP ⊢
  generalize 2 ^ lgGenM (small L) inl = xG at hG ⊢
  simp only [small, smArenaLimit, smTopBytes, W_STACK_HI_SM, W_LIMB_SM, C_LIMB_SM, W_PAIR_SM, C_PAIR_MAXLOG_SM,
    W_XMAP_SM, C_XMAP_MAXLOG_SM, W_XREC_SM, C_XREC_SM, XR_SHIFT, W_TLAM_SM, W_TPI_SM, W_TGEN_SM, W_TAPP_SM, W_ARENA_SM,
    C_IDMAP_SM, C_HOISTIX_SM, EL_WORD_SHIFT, W_SMALL_MIN] at hL hR hE ⊢
  and_intros <;> omega

theorem fitHF (inl L : Nat) (hL : W_END ≤ L) : Fits full.stackHi (hiA full inl) L := by
  have hA : 2 ^ lgAppM full inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hB : 2 ^ lgLamM full inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hP : 2 ^ lgPiM full inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hG : 2 ^ lgGenM full inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  obtain ⟨pA, hpA⟩ : ∃ p, p = 2 ^ lgAppM full inl := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, p = 2 ^ lgLamM full inl := ⟨_, rfl⟩
  obtain ⟨pP, hpP⟩ : ∃ p, p = 2 ^ lgPiM full inl := ⟨_, rfl⟩
  obtain ⟨pG, hpG⟩ : ∃ p, p = 2 ^ lgGenM full inl := ⟨_, rfl⟩
  rw [← hpA] at hA
  rw [← hpB] at hB
  rw [← hpP] at hP
  rw [← hpG] at hG
  simp only [hiA, Fits]
  rw [← hpA, ← hpB, ← hpP, ← hpG]
  simp only [full]
  simp only [ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES, ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES, W_STACK_HI, W_XSTK, W_LIMB, W_RULET, W_LEQV, W_INST, W_WALK, W_PAIR, W_DECL, W_BLOCK, W_ORDER, W_TAIL,
    W_INDBUF, W_RULEBUF, W_LISTBUF, W_STRBUF, W_ORD, W_IB, W_NMAP, W_LMAP, W_EMAP, W_XREC, W_XMAP, W_ARENA, W_TAPP,
    W_TLAM, W_TPI, W_TGEN, W_HOISTIX, W_ENV, W_END, C_XSTK, C_LIMB, C_SIDE_MAXLOG, C_WALK_KINDS, C_WALK_BYTES,
    C_PAIR_MAXLOG, C_DECL, C_BLOCK, C_PBUF, C_STRBUF, C_ORD, C_IB, C_IDMAP, C_XREC, XR_SHIFT, C_XMAP_MAXLOG,
    C_ARENA_WORDS, C_HOISTIX, C_ENV] at hL ⊢
  and_intros <;> (first | exact trivial | omega)

/-- Hole's first run fits `[2 MiB, stack top - 8)` in the map's address order. -/
theorem fitL {M : LMap} {L : Nat} (hM : M.Is L) : Fits 2097152 (loAt L M) (M.stackHi - 8) := by
  rcases hM with ⟨rfl, hL⟩ | ⟨rfl, -, hL'⟩
  · simp only [loAt, hL, ↓reduceIte]; exact FrPreSplit.fitL
  · have hn : ¬ W_END ≤ L := Nat.not_le.mpr hL'
    simp only [loAt, hn, ↓reduceIte]; exact fitLS L

/-- Hole's second run fits `[stack top, L)` in the map's address order. -/
theorem fitH {M : LMap} {L : Nat} (hM : M.Is L) (inl : Nat) : Fits M.stackHi (hiAt L M inl) L := by
  rcases hM with ⟨rfl, hL⟩ | ⟨rfl, hL, hL'⟩
  · simp only [hiAt, hL, ↓reduceIte]; exact fitHF inl L hL
  · have hn : ¬ W_END ≤ L := Nat.not_le.mpr hL'
    simp only [hiAt, hn, ↓reduceIte]; exact fitHS L inl hL

def smallIdx : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 20, 21, 22, 23, 24, 25, 8, 12, 13, 14, 15, 10, 17, 18, 19, 38, 26, 9, 11, 16, 31, 34, 35, 36, 33, 30, 32, 27, 28, 29, 37]

set_option maxRecDepth 100000 in
theorem smallIdx_perm : smallIdx.Perm (List.range 39) := by decide

def atIdx (M : LMap) (inl i : Nat) : Nat × Nat := (loA M ++ hiA M inl).getD i (0, 0)

theorem perm_small (M : LMap) (inl : Nat) : (loAS M ++ hiAS M inl).Perm (loA M ++ hiA M inl) := by
  have e1 : loAS M ++ hiAS M inl = smallIdx.map (atIdx M inl) := rfl
  have e2 : (List.range 39).map (atIdx M inl) = loA M ++ hiA M inl := rfl
  have h := List.Perm.map (atIdx M inl) smallIdx_perm
  rw [e2] at h
  rw [e1]
  exact h

/-! ## The one shape, and the one step of a taker -/

variable [XHost]

/-- Single words, zero words and zero areas (tagged), all at `W`. -/
def Cells3 (W : BitVec 64) (lw : List (Nat × BitVec 64)) (lz : List Nat) (la : List (Nat × Nat × Nat)) : SepProp :=
  cellsAt W lw ∗ cellsAt W (lz.map (·, 0#64)) ∗ zeroAreas W (la.map Prod.snd)

/-- The two orders of the areas give the same zero bytes. -/
theorem zeroAreas_at (W : BitVec 64) (L : Nat) (M : LMap) (inl : Nat) :
    zeroAreas W (loAt L M) ∗ zeroAreas W (hiAt L M inl) = zeroAreas W (loA M) ∗ zeroAreas W (hiA M inl) := by
  by_cases h : W_END ≤ L
  · simp only [loAt, hiAt, h, ↓reduceIte]
  · simp only [loAt, hiAt, h, ↓reduceIte]
    rw [← zeroAreas_append, ← zeroAreas_append]
    exact zeroAreas_perm' W (perm_small M inl)

theorem zeroAreas_take (W : BitVec 64) (l : List (Nat × Nat × Nat)) (p : Nat × Nat × Nat → Bool) :
    zeroAreas W (l.map Prod.snd) =
      zeroAreas W ((l.filter p).map Prod.snd) ∗ zeroAreas W ((l.filter (fun x => !p x)).map Prod.snd) := by
  rw [← zeroAreas_append, ← List.map_append]
  exact zeroAreas_perm' W ((List.filter_append_perm p l).symm.map _)

/-- **A taker's step**: the part of a `Cells3` at the offsets (areas: tags) `T`, and the rest. -/
theorem take (W : BitVec 64) (lw : List (Nat × BitVec 64)) (lz : List Nat) (la : List (Nat × Nat × Nat))
    (T : List Nat) :
    Cells3 W lw lz la =
      Cells3 W (lw.filter (fun p => inT T p.1)) (lz.filter (inT T)) (la.filter (fun p => inT T p.1)) ∗
        Cells3 W (lw.filter (fun p => !inT T p.1)) (lz.filter (fun o => !inT T o))
          (la.filter (fun p => !inT T p.1)) := by
  simp only [Cells3]
  rw [cellsAt_take' W lw (fun p => inT T p.1), cellsAt_map_take W lz (inT T),
    zeroAreas_take W la (fun p => inT T p.1)]
  ac_rfl

/-! ## The whole left side in the one shape -/

/-- Every single word of the left side: the stack top word, the arena base word (S+2144), the three words
`entry_layout` read, the words it wrote but those two (the capped list over the map, with the six other new words),
the four argument words of `ElF`. -/
def allW (a : CallArgs) : List (Nat × BitVec 64) :=
  [(1216, top a), (2144, B a), (S_WBASE, Wof a), (S_IN_LEN, nb a.b.size), (S_WORK_LEN, nb (Lof a))] ++
    writesNoTopB (mapOf a) (Wof a) a.b.size (Lof a) ++
    [(64, 4611686018427387904#64), (1408, a.inp), (1416, a.pins), (1424, BitVec.ofNat 64 a.pb.size)]

omit [XHost] in
/-- `allW`'s cells: the five words in front, the written words, the four argument words. -/
theorem cellsAt_allW (a : CallArgs) :
    cellsAt (Wof a) (allW a) =
      ((((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗
        ((Wof a + BitVec.ofNat 64 S_WBASE) ↦₆₄ Wof a) ∗
        ((Wof a + BitVec.ofNat 64 S_IN_LEN) ↦₆₄ nb a.b.size) ∗ ((Wof a + BitVec.ofNat 64 S_WORK_LEN) ↦₆₄ nb (Lof a)) ∗
        emp) ∗
      cellsAt (Wof a) (writesNoTopB (mapOf a) (Wof a) a.b.size (Lof a))) ∗
      (((Wof a + 64#64) ↦₆₄ 4611686018427387904#64) ∗ ((Wof a + 1408#64) ↦₆₄ a.inp) ∗
        ((Wof a + 1416#64) ↦₆₄ a.pins) ∗ ((Wof a + 1424#64) ↦₆₄ BitVec.ofNat 64 a.pb.size) ∗ emp) := by
  rw [allW, cellsAt_append, cellsAt_append]
  simp only [cellsAt_cons', cellsAt_nil']

omit [XHost] in
theorem zeroAreas_allAreas (W : BitVec 64) (M : LMap) (inl : Nat) :
    zeroAreas W ((allAreas M inl).map Prod.snd) = (zeroAreas W bootA ∗ zeroAreas W (loA M)) ∗ zeroAreas W (hiA M inl) := by
  rw [allAreas_snd, zeroAreas_append, zeroAreas_append]

theorem carve_hole {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (inl : Nat) :
    zbytes (W + 4096#64) 2093048 ∗
        (zbytes (W + 2097152#64) (M.stackHi - 8 - 2097152) ∗ zbytes (W + BitVec.ofNat 64 M.stackHi) (L - M.stackHi)) ⊢
      (zeroAreas W bootA ∗ (zeroAreas W (loA M) ∗ zeroAreas W (hiA M inl))) ∗ anyHeap := by
  have hR : zbytes (W + 4096#64) 2093048 ⊢ zeroAreas W bootA ∗ anyHeap := carve W 4096 bootA 2097144 fitB
  have h1 : zbytes (W + 2097152#64) (M.stackHi - 8 - 2097152) ⊢ zeroAreas W (loAt L M) ∗ anyHeap :=
    carve W 2097152 (loAt L M) (M.stackHi - 8) (fitL hM)
  have h2 : zbytes (W + BitVec.ofNat 64 M.stackHi) (L - M.stackHi) ⊢ zeroAreas W (hiAt L M inl) ∗ anyHeap :=
    carve W M.stackHi (hiAt L M inl) L (fitH hM inl)
  have hH := entails_trans (sepConj_mono h1 h2) (any_any _ _)
  rw [zeroAreas_at] at hH
  exact entails_trans (sepConj_mono hR hH) (any_any _ _)

omit [XHost] in
/-- The sixteen factors of `carve_all`, reassociated (variables only). -/
theorem carve_ac (A Bw r1 r2 r3 WN f1 f2 f3 f4 ZO zB zL zH AH R : SepProp) :
    A ∗ Bw ∗ ((r1 ∗ r2 ∗ r3) ∗ WN ∗ (f1 ∗ f2 ∗ f3 ∗ f4 ∗ ZO)) ∗ ((zB ∗ (zL ∗ zH)) ∗ AH) ∗ R =
      ((((A ∗ Bw ∗ r1 ∗ r2 ∗ r3 ∗ emp) ∗ WN) ∗ (f1 ∗ f2 ∗ f3 ∗ f4 ∗ emp)) ∗ ZO ∗ ((zB ∗ zL) ∗ zH)) ∗ AH ∗ R := by
  simp only [sepConj_emp]
  ac_rfl

/-- **The carve**: the read-write left side of the capped `PartsC.fr_pre` is `Cells3` of its words, `zeroOffsC`
and `allAreas` of the map, with the gaps in `anyHeap`; `R` (RO3 at the call site) passes through. -/
theorem carve_all (a : CallArgs) (hok : ElOK a) (R : SepProp) :
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ElOut a ∗ zbytes (Wof a + 4096#64) 2093048 ∗
        Hole a ∗ R ⊢
      Cells3 (Wof a) (allW a) zeroOffsC (allAreas (mapOf a) a.b.size) ∗ anyHeap ∗ R := by
  have hZ : zbytes (Wof a + 4096#64) 2093048 ∗ Hole a ⊢
      (zeroAreas (Wof a) bootA ∗ (zeroAreas (Wof a) (loA (mapOf a)) ∗ zeroAreas (Wof a) (hiA (mapOf a) a.b.size))) ∗
        anyHeap :=
    carve_hole (mapOf_is hok) (Wof a) a.b.size
  rw [← sepConj_assoc (zbytes (Wof a + 4096#64) 2093048) (Hole a) R]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hZ)))) ?_
  unfold Cells3
  rw [cellsAt_allW a, zeroAreas_allAreas]
  exact Entails.of_eq (carve_ac ((Wof a + 1216#64) ↦₆₄ top a) ((Wof a + 2144#64) ↦₆₄ B a)
    ((Wof a + BitVec.ofNat 64 S_WBASE) ↦₆₄ Wof a)
    ((Wof a + BitVec.ofNat 64 S_IN_LEN) ↦₆₄ nb a.b.size) ((Wof a + BitVec.ofNat 64 S_WORK_LEN) ↦₆₄ nb (Lof a))
    (cellsAt (Wof a) (writesNoTopB (mapOf a) (Wof a) a.b.size (Lof a))) ((Wof a + 64#64) ↦₆₄ 4611686018427387904#64)
    ((Wof a + 1408#64) ↦₆₄ a.inp) ((Wof a + 1416#64) ↦₆₄ a.pins) ((Wof a + 1424#64) ↦₆₄ BitVec.ofNat 64 a.pb.size)
    (cellsAt (Wof a) (zeroOffsC.map (·, 0#64))) (zeroAreas (Wof a) bootA) (zeroAreas (Wof a) (loA (mapOf a)))
    (zeroAreas (Wof a) (hiA (mapOf a) a.b.size)) anyHeap R)

def hPre (M : LMap) (W : BitVec 64) : SepProp :=
  ((W + 1608#64) ↦₆₄ (W + BitVec.ofNat 64 M.hoistix)) ∗ zbytes (W + BitVec.ofNat 64 M.hoistix) M.cHoistix

/-- `FrPreHcellsM.hcells_of_layout` from `hPre` and the deps table. -/
theorem hcells_of_split (a : CallArgs) :
    hPre (mapOf a) (Wof a) ∗ (depsA ↦ᵣ depsBytes) ⊢ hoistV.cells (Wof a) (hiOf a) := by
  rw [hPre, sepConj_assoc]
  exact hcells_of_layout a

/-- The words the three takers take, in the order of `allW`, over the map. -/
def takenW (M : LMap) (W : BitVec 64) : List (Nat × BitVec 64) :=
  [(S_XSTK_TOP, at' W M.xstk), (S_XSTK_LIMIT, at' W (M.xstk + M.cXstk)),
   (S_LIST_BASE, at' W M.listbuf), (S_LIST_TOP, at' W M.listbuf), (S_LIST_LIMIT, at' W (M.listbuf + M.cPbuf)),
   (S_IND_BASE, at' W M.indbuf), (S_IND_TOP, at' W M.indbuf), (S_IND_LIMIT, at' W (M.indbuf + M.cPbuf)),
   (S_RULE_BASE, at' W M.rulebuf), (S_RULE_TOP, at' W M.rulebuf), (S_RULE_LIMIT, at' W (M.rulebuf + M.cPbuf)),
   (S_ORD_BASE, at' W M.ord), (S_ORD_LIMIT, at' W (M.ord + M.cOrd)), (S_STRBUF_BASE, at' W M.strbuf),
   (S_NMAP_BASE, at' W M.nmap), (S_LMAP_BASE, at' W M.lmap), (S_EMAP_BASE, at' W M.emap), (S_IDMAP_CAP, nb M.cIdmap),
   (S_HOISTIX_BASE, at' W M.hoistix), (S_STACK_LIMIT, at' W (W_STACK_LO + C_STACK_SLACK)),
   (64, 4611686018427387904#64)]

/-- The areas they take, in the order of `allAreas`, over the map. -/
def takenA (M : LMap) : List (Nat × Nat × Nat) :=
  [(W_XSTK, M.xstk, M.cXstk), (W_INDBUF, M.indbuf, M.cPbuf), (W_RULEBUF, M.rulebuf, M.cPbuf),
   (W_LISTBUF, M.listbuf, M.cPbuf), (W_STRBUF, M.strbuf, M.cStrbuf), (W_ORD, M.ord, M.cOrd),
   (W_NMAP, M.nmap, 4 * M.cIdmap), (W_LMAP, M.lmap, 4 * M.cIdmap), (W_EMAP, M.emap, 4 * M.cIdmap),
   (W_HOISTIX, M.hoistix, M.cHoistix)]

omit [XHost] in
theorem allW_T3 (a : CallArgs) : (allW a).filter (fun p => inT T3 p.1) = takenW (mapOf a) (Wof a) := by
  rfl

set_option maxRecDepth 100000 in
omit [XHost] in
theorem zeroOffs_T3 : zeroOffsC.filter (inT T3) = takenZ := by
  decide

omit [XHost] in
theorem allAreas_T3 (M : LMap) (inl : Nat) : (allAreas M inl).filter (fun p => inT T3 p.1) = takenA M := by
  rfl

set_option maxRecDepth 100000 in
omit [XHost] in
/-- **The taken part IS the three premises**, over the map. -/
theorem taken_eq (M : LMap) (W : BitVec 64) :
    Cells3 W (takenW M W) takenZ (takenA M) = ownCells M W ∗ hPre M W ∗ (idWords M W ∗ idBytes M W) := by
  simp only [Cells3, takenW, takenZ, takenA, cellsAt, zeroAreas, List.map_cons, List.map_nil, sepConj_emp,
    ownCells, ownWords, lrecWords, List.cons_append, List.nil_append, hPre, idWords, idBytes, zbytes, at', nb,
    S_STACK_LIMIT, S_FUEL, S_XSTK_TOP, S_XSTK_LIMIT, S_LIT_RES, S_LIST_BASE, S_LIST_TOP, S_LIST_LIMIT,
    S_IND_BASE, S_IND_TOP, S_IND_LIMIT, S_RULE_BASE, S_RULE_TOP, S_RULE_LIMIT, S_ORD_BASE, S_ORD_LIMIT,
    S_STRBUF_BASE, S_HOISTIX_BASE, S_NMAP_BASE, S_LMAP_BASE, S_EMAP_BASE, S_IDMAP_CAP, S_NNAMES, S_NLVLS, S_NEXPRS,
    BitVec.ofNat_eq_ofNat]
  ac_rfl

/-! ## The split -/

/-- The words left for the other takers (with the S+2144 word and the six other new words). -/
def restW (a : CallArgs) : List (Nat × BitVec 64) := (allW a).filter (fun p => !inT T3 p.1)

/-- The zero words left for the other takers (of `zeroOffsC`). -/
def restZ : List Nat := zeroOffsC.filter (fun o => !inT T3 o)

/-- The areas left for the other takers, over the map. -/
def restA (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (allAreas M inl).filter (fun p => !inT T3 p.1)

omit [XHost] in
theorem restA_full' (inl : Nat) : restA full inl = tag ((FrPreSplit.restA inl).map xfix) := by
  rw [restA, allAreas_full]
  rw [filter_tag _ (fun o => !inT T3 o), filter_map_xfix _ (fun o => !inT T3 o)]
  rfl

theorem fr_pre_split (a : CallArgs) (hok : ElOK a) (R : SepProp) :
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ElOut a ∗ zbytes (Wof a + 4096#64) 2093048 ∗
        Hole a ∗ R ⊢
      ownCells (mapOf a) (Wof a) ∗ hPre (mapOf a) (Wof a) ∗ (idWords (mapOf a) (Wof a) ∗ idBytes (mapOf a) (Wof a)) ∗
        (Cells3 (Wof a) (restW a) restZ (restA (mapOf a) a.b.size) ∗ anyHeap) ∗ R := by
  refine entails_trans (carve_all a hok R) (Entails.of_eq ?_)
  rw [take (Wof a) (allW a) zeroOffsC (allAreas (mapOf a) a.b.size) T3, allW_T3, zeroOffs_T3, allAreas_T3,
    taken_eq]
  simp only [restW, restZ, restA, sepConj_assoc]

def declPre (M : LMap) (W : BitVec 64) : SepProp :=
  ((W + 1080#64) ↦₆₄ at' W M.decl) ∗ ((W + 1088#64) ↦₆₄ 0#64) ∗ ((W + 1096#64) ↦₆₄ nb M.cDecl) ∗
    ((W + 1112#64) ↦₆₄ at' W M.block) ∗ ((W + 1120#64) ↦₆₄ 0#64) ∗ ((W + 1128#64) ↦₆₄ nb M.cBlock) ∗
    zbytes (at' W M.decl) (32 * M.cDecl) ∗ zbytes (at' W M.block) (8 * M.cBlock)

def FixOwn (a : CallArgs) : SepProp :=
  zbytes (at' (Wof a) (mapOf a).tail) (mapOf a).cPbuf ∗ ((Wof a + 744#64) ↦₆₄ at' (Wof a) (mapOf a).tail) ∗
    ((Wof a + 1408#64) ↦₆₄ a.inp) ∗ ((Wof a + 520#64) ↦₆₄ BitVec.ofNat 64 a.b.size)

/-- The words the three take from the rest, in the order of `allW`, over the map. -/
def taken2W (a : CallArgs) : List (Nat × BitVec 64) :=
  [(S_IN_LEN, nb a.b.size), (S_TAIL_BASE, at' (Wof a) (mapOf a).tail), (S_DECL_BASE, at' (Wof a) (mapOf a).decl),
   (S_DECL_CAP, nb (mapOf a).cDecl), (S_BLOCK_BASE, at' (Wof a) (mapOf a).block),
   (S_BLOCK_CAP, nb (mapOf a).cBlock),
   (1408, a.inp), (1416, a.pins), (1424, BitVec.ofNat 64 a.pb.size)]

/-- The areas they take, in the order of `allAreas`, over the map. -/
def taken2A (M : LMap) : List (Nat × Nat × Nat) :=
  [(W_DECL, M.decl, 32 * M.cDecl), (W_BLOCK, M.block, 8 * M.cBlock), (W_TAIL, M.tail, M.cPbuf)]

omit [XHost] in
theorem restW_T6 (a : CallArgs) : (restW a).filter (fun p => inT T6 p.1) = taken2W a := by
  rfl

set_option maxRecDepth 100000 in
omit [XHost] in
theorem restZ_T6 : restZ.filter (inT T6) = taken2Z := by
  decide

omit [XHost] in
theorem restA_T6 (M : LMap) (inl : Nat) : (restA M inl).filter (fun p => inT T6 p.1) = taken2A M := by
  rfl

set_option maxRecDepth 100000 in
omit [XHost] in
/-- **The second taken part IS the three premises**, over the map. -/
theorem taken2_eq (a : CallArgs) :
    Cells3 (Wof a) (taken2W a) taken2Z (taken2A (mapOf a)) =
      declPre (mapOf a) (Wof a) ∗ Words (Wof a) 0#64 a.pins (BitVec.ofNat 64 a.pb.size) 0#64 0#64 ∗ FixOwn a := by
  simp only [Cells3, taken2W, taken2Z, taken2A, cellsAt, zeroAreas, List.map_cons, List.map_nil, sepConj_emp,
    declPre, Words, FixOwn, zbytes, at', nb, S_IN_LEN, S_TAIL_BASE, S_DECL_BASE, S_DECL_N, S_DECL_CAP, S_DECL_IN0,
    S_BLOCK_BASE, S_BLOCK_TOP, S_BLOCK_CAP, S_PN_N, S_PN_NEXT, BitVec.ofNat_eq_ofNat]
  ac_rfl

/-- The words left after the six takers. -/
def rest2W (a : CallArgs) : List (Nat × BitVec 64) := (restW a).filter (fun p => !inT T6 p.1)

/-- The zero words left after the six takers. -/
def rest2Z : List Nat := restZ.filter (fun o => !inT T6 o)

/-- The areas left after the six takers, over the map. -/
def rest2A (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (restA M inl).filter (fun p => !inT T6 p.1)

omit [XHost] in
theorem rest2A_full' (inl : Nat) : rest2A full inl = tag ((FrPreSplit.rest2A inl).map xfix) := by
  rw [rest2A, restA_full']
  rw [filter_tag _ (fun o => !inT T6 o), filter_map_xfix _ (fun o => !inT T6 o)]
  rfl

theorem fr_pre_split6 (a : CallArgs) (hok : ElOK a) (R : SepProp) :
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ElOut a ∗ zbytes (Wof a + 4096#64) 2093048 ∗
        Hole a ∗ R ⊢
      ownCells (mapOf a) (Wof a) ∗ hPre (mapOf a) (Wof a) ∗ (idWords (mapOf a) (Wof a) ∗ idBytes (mapOf a) (Wof a)) ∗
        declPre (mapOf a) (Wof a) ∗ Words (Wof a) 0#64 a.pins (BitVec.ofNat 64 a.pb.size) 0#64 0#64 ∗ FixOwn a ∗
        (Cells3 (Wof a) (rest2W a) rest2Z (rest2A (mapOf a) a.b.size) ∗ anyHeap) ∗ R := by
  refine entails_trans (fr_pre_split a hok R) (Entails.of_eq ?_)
  rw [take (Wof a) (restW a) restZ (restA (mapOf a) a.b.size) T6, restW_T6, restZ_T6, restA_T6, taken2_eq]
  simp only [rest2W, rest2Z, rest2A, sepConj_assoc]

end ConLecheX86.Compose.Bridge.FrPreSplitM

/-! ## The axioms of what this file adds -/


/-! Axiom prints: bare in this commit; guarded from its build. -/
