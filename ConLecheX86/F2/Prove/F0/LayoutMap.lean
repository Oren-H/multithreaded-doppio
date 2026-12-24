import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Hand.Prove.F0.PwmLayout
import ConLecheX86.Hand.Prove.F0.AskLayout
import ConLecheX86.Hand.Prove.F0.FarLayout
import ConLecheX86.Hand.Prove.F0.Pair2Layout
import ConLecheX86.Hand.Prove.F0.X2Layout
import ConLecheX86.Hand.Prove.F0.WkLayout
import ConLecheX86.Hand.Prove.F0.IdmapLayout
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.F2.Model.Layout

open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.LayoutMap (Apart Adj adj_tail adj_head pairwise_of_adj)

namespace ConLecheX86.F2.Prove.F0.LayoutMap

structure LMap extends ConLecheX86.Prove.F0.LayoutMap.LMap where
  /-- T2M's place (`S_T2M_BASE` - W') -/
  t2m : Nat
  /-- T2M's largest log (`2^t2mMaxLog` slots of `XM_SLOT_BYTES`) -/
  t2mMaxLog : Nat
  /-- T1M's place (`S_T1M_BASE` - W') -/
  t1m : Nat
  /-- T1M's largest log (`2^t1mMaxLog` slots of `XM_SLOT_BYTES`) -/
  t1mMaxLog : Nat
  /-- PWM's place (`S_PWM_BASE` - W'): `W_PWM_FULL` on the full map, `W_PWM_SM` on the small one -/
  pwm : Nat
  /-- The place of the table of the states met before (`S_ASK_BASE` - W'): `W_ASK_FULL` on the full map, `W_ASK_SM` on the
  small one -/
  ask : Nat
  /-- The place of the list of far numbers: `W_FAR_FULL` on the full map, `W_FAR_SM` on the small one -/
  far : Nat
  /-- The list's largest log (`2^farMaxLog` slots of 16 bytes) -/
  farMaxLog : Nat
  /-- The place of the second home of the pairs' table (`S_PAIR2_BASE` - W'): `W_PAIR2_FULL` on the full map, `W_PAIR2_SM` on the small one -/
  pair2 : Nat
  x2 : Nat
  /-- The bytes `pr_hoist` may use from HOISTIX's place on (`S_HOISTIX_BYTES`), at most `cHoistix` -/
  hoistBytes : Nat

/-- T1M's largest log on the full map (`C_T1M_MAXLOG`): 2^29 slots of 8 bytes, 120 to 124 GiB. -/
def C_T1M_MAXLOG : Nat := 29

/-- The bytes of T1B, the bits "this node's type is kept in T1M" (`-T1B_OFF`), right below the arena on both maps. -/
def T1B_BYTES : Nat := 268435456

def full : LMap where
  stackHi := W_STACK_HI
  xstk := W_XSTK
  cXstk := C_XSTK
  limb := W_LIMB
  cLimb := C_LIMB
  rulet := W_RULET
  leqv := W_LEQV
  inst := W_INST
  sideMaxLog := C_SIDE_MAXLOG
  walk := W_WALK
  pair := W_PAIR
  pairMaxLog := C_PAIR_MAXLOG
  xmap := W_XMAP
  xmapMaxLog := C_XMAP_MAXLOG
  xrec := W_XREC
  cXrec := C_XREC
  lmemo := W_LOCAL
  lbv := W_LBV
  decl := W_DECL
  cDecl := C_DECL
  block := W_BLOCK
  cBlock := C_BLOCK
  order := W_ORDER
  tail := W_TAIL
  indbuf := W_INDBUF
  rulebuf := W_RULEBUF
  listbuf := W_LISTBUF
  cPbuf := C_PBUF
  strbuf := W_STRBUF
  cStrbuf := C_STRBUF
  ord := W_ORD
  cOrd := C_ORD
  ib := W_IB
  cIb := C_IB
  env := W_ENV
  cEnv := C_ENV
  tapp := W_TAPP
  tlam := W_TLAM
  tpi := W_TPI
  tgen := W_TGEN
  tappMaxLog := C_TINT_MAXLOG
  tlamMaxLog := C_TINT_MAXLOG
  tpiMaxLog := C_TINT_MAXLOG
  tgenMaxLog := C_TINT_MAXLOG
  arena := W_ARENA
  arenaWords := C_ARENA_WORDS
  arenaLimit := C_ARENA_WORDS
  nmap := W_NMAP
  lmap := W_LMAP
  emap := W_EMAP
  cIdmap := C_IDMAP
  hoistix := W_HOISTIX
  cHoistix := C_HOISTIX
  endB := W_END
  quarterMark := false
  t2m := W_T2M
  t2mMaxLog := C_T2M_MAXLOG
  t1m := W_T1M
  t1mMaxLog := C_T1M_MAXLOG
  pwm := ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL
  ask := ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL
  far := ConLecheX86.Hand.Prove.F0.FarLayout.W_FAR_FULL
  farMaxLog := ConLecheX86.Hand.Prove.F0.FarLayout.C_FAR_LOG
  pair2 := ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_FULL
  x2 := ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_FULL
  hoistBytes := C_HOISTIX

/-- The small map's arena units: `min((L - W_ARENA_SM) >> EL_UNIT_SHIFT, C_ARENA_WORDS)` rounded down to an even
count (`entry_layout.s`:657-662; the `2` is the text's immediate `andq $-2`, which no row names). -/
def smArenaWords (L : Nat) : Nat := min ((L - W_ARENA_SM) / 2 ^ EL_UNIT_SHIFT) C_ARENA_WORDS / 2 * 2

/-- The entries of each of the small map's three id maps: `C_IDMAP_BIG` when the arena has at least
`C_IDMAP_BIG_MIN` units, else `C_IDMAP_SM`. -/
def smIdmap (L : Nat) : Nat :=
  if ConLecheX86.Hand.Prove.F0.IdmapLayout.C_IDMAP_BIG_MIN ≤ smArenaWords L then ConLecheX86.Hand.Prove.F0.IdmapLayout.C_IDMAP_BIG else C_IDMAP_SM

/-- The bytes of the three id maps and HOISTIX at the small arena's top end. -/
def smTopBytes (L : Nat) : Nat := 12 * smIdmap L + C_HOISTIX_SM

/-- The bound on the small map's parse room in units: none when the arena is whole, else `C_PARSE_ROOM_SM`. -/
def smRoomMax (L : Nat) : Nat :=
  if smArenaWords L = C_ARENA_WORDS then C_ARENA_WORDS else ConLecheX86.Hand.Prove.F0.IdmapLayout.C_PARSE_ROOM_SM

/-- The small map's parse room in units: `A - R >> EL_UNIT_SHIFT`, at most `smRoomMax L`. -/
def smArenaLimit (L : Nat) : Nat := min (smArenaWords L - smTopBytes L / 2 ^ EL_UNIT_SHIFT) (smRoomMax L)

/-- The bytes from HOISTIX's place to the small arena's end. -/
def smHoistRoom (L : Nat) : Nat := 2 ^ EL_UNIT_SHIFT * (smArenaWords L - smArenaLimit L) - 12 * smIdmap L

/-- The small map at L (`W_SMALL_MIN ≤ L < W_END`). -/
def small (L : Nat) : LMap where
  stackHi := W_STACK_HI_SM
  xstk := W_XSTK_SM
  cXstk := C_XSTK_SM
  limb := W_LIMB_SM
  cLimb := C_LIMB_SM
  rulet := W_RULET_SM
  leqv := W_LEQV_SM
  inst := W_INST_SM
  sideMaxLog := C_SIDE_MAXLOG_SM
  walk := W_WALK_SM
  pair := W_PAIR_SM
  pairMaxLog := C_PAIR_MAXLOG_SM
  xmap := W_XMAP_SM
  xmapMaxLog := C_XMAP_MAXLOG_SM
  xrec := W_XREC_SM
  cXrec := C_XREC_SM
  lmemo := W_LOCAL_SM
  lbv := W_LBV_SM
  decl := W_DECL_SM
  cDecl := C_DECL_SM
  block := W_BLOCK_SM
  cBlock := C_BLOCK_SM
  order := W_ORDER_SM
  tail := W_TAIL_SM
  indbuf := W_INDBUF_SM
  rulebuf := W_RULEBUF_SM
  listbuf := W_LISTBUF_SM
  cPbuf := C_PBUF_SM
  strbuf := W_STRBUF_SM
  cStrbuf := C_STRBUF_SM
  ord := W_ORD_SM
  cOrd := C_ORD_SM
  ib := W_IB_SM
  cIb := C_IB_SM
  env := W_ENV_SM
  cEnv := C_ENV_SM
  tapp := W_TAPP_SM
  tlam := W_TLAM_SM
  tpi := W_TPI_SM
  tgen := W_TGEN_SM
  tappMaxLog := C_TAPP_MAXLOG_SM
  tlamMaxLog := C_TLAM_MAXLOG_SM
  tpiMaxLog := C_TPI_MAXLOG_SM
  tgenMaxLog := C_TGEN_MAXLOG_SM
  arena := W_ARENA_SM
  arenaWords := smArenaWords L
  arenaLimit := smArenaLimit L
  nmap := W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit L
  lmap := W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit L + 4 * smIdmap L
  emap := W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit L + 8 * smIdmap L
  cIdmap := smIdmap L
  hoistix := W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaLimit L + 12 * smIdmap L
  cHoistix := smHoistRoom L
  endB := W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaWords L
  quarterMark := true
  t2m := W_T2M_SM2
  t2mMaxLog := C_T2M_SM_SZLOG
  t1m := W_T2M_SM
  t1mMaxLog := C_T1M_SM_LOG
  pwm := ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_SM
  ask := ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_SM
  far := ConLecheX86.Hand.Prove.F0.FarLayout.W_FAR_SM
  farMaxLog := ConLecheX86.Hand.Prove.F0.FarLayout.C_FAR_LOG_SM
  pair2 := ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_SM
  x2 := ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_SM
  hoistBytes := C_HOISTIX_SM

/-! ## The regions and the map's facts -/

def fixedAreas (M : LMap) : List (Nat × Nat) :=
  [(2490368, 151552), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_CTX_SER, ConLecheX86.Hand.Prove.F0.CellsLayout.C_PLACES_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN),(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES),
   (W_STACK_LO, M.stackHi - W_STACK_LO), (M.xstk, M.cXstk), (M.limb, M.cLimb),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog), (M.inst, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.decl, 32 * M.cDecl), (M.block, 8 * M.cBlock), (M.order, 4 * M.cDecl),
   (M.tail, M.cPbuf), (M.indbuf, M.cPbuf), (M.rulebuf, M.cPbuf), (M.listbuf, M.cPbuf), (M.strbuf, M.cStrbuf),
   (M.ord, M.cOrd), (M.ib, M.cIb), (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (M.t2m, XM_SLOT_BYTES * 2 ^ M.t2mMaxLog), (M.t1m, XM_SLOT_BYTES * 2 ^ M.t1mMaxLog),
   (M.arena - T1B_BYTES, T1B_BYTES), (M.env, M.cEnv),
   (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (M.lbv, C_LBV_BYTES),
   (M.tapp, 4 * 2 ^ M.tappMaxLog), (M.tlam, 4 * 2 ^ M.tlamMaxLog), (M.tpi, 4 * 2 ^ M.tpiMaxLog),
   (M.tgen, 8 * 2 ^ M.tgenMaxLog), (M.pwm, ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES),
   (M.ask, ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES), (M.far, 16 * 2 ^ M.farMaxLog),
   (M.pair2, ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES),
   (M.x2, ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES), (ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES)]

/-- The arena up to the parse's room (4-byte units), the three id maps and HOISTIX. -/
def topAreas (M : LMap) : List (Nat × Nat) :=
  [(M.arena, 2 ^ EL_UNIT_SHIFT * M.arenaLimit), (M.nmap, 4 * M.cIdmap), (M.lmap, 4 * M.cIdmap),
   (M.emap, 4 * M.cIdmap), (M.hoistix, M.cHoistix)]

/-- Every region of the map. -/
def areas (M : LMap) : List (Nat × Nat) := fixedAreas M ++ topAreas M

/-- The map's facts at L: every region inside `[0, M.endB)`, `M.endB ≤ L`, no two regions overlap, and the
parse's room is at most the arena's units, which are at most `C_ARENA_WORDS` (handles are u32). -/
structure LMap.OK (M : LMap) (L : Nat) : Prop where
  inside : ∀ a ∈ areas M, a.1 + a.2 ≤ M.endB
  endB_le : M.endB ≤ L
  apart : (areas M).Pairwise Apart
  limit_le : M.arenaLimit ≤ M.arenaWords
  words_le : M.arenaWords ≤ C_ARENA_WORDS

theorem full_areas_apart : (areas full).Pairwise Apart := by decide

theorem full_inside : ∀ a ∈ areas full, a.1 + a.2 ≤ full.endB := by decide

/-- The full map's facts, at every `L ≥ W_END`. -/
theorem full_OK {L : Nat} (hL : W_END ≤ L) : full.OK L where
  inside := full_inside
  endB_le := hL
  apart := full_areas_apart
  limit_le := Nat.le_refl _
  words_le := Nat.le_refl _

/-- The small map's L-free regions are those of `small 0`. -/
theorem small_fixedAreas (L : Nat) : fixedAreas (small L) = fixedAreas (small 0) := by
  simp only [fixedAreas, small]

theorem small_fixed_apart (L : Nat) : (fixedAreas (small L)).Pairwise Apart := by
  rw [small_fixedAreas L]; decide

/-- The small map's L-free regions all end at or below the arena (T1B ends exactly at it). -/
theorem small_fixed_below (L : Nat) : ∀ a ∈ fixedAreas (small L), a.1 + a.2 ≤ W_ARENA_SM := by
  rw [small_fixedAreas L]; decide

/-- The small map's top regions, laid end to end from the arena's base. -/
theorem small_top_adj (L : Nat) : Adj (topAreas (small L)) := by
  simp only [Adj, topAreas, small, EL_UNIT_SHIFT, and_true]
  lia

/-- The three cases of the sizes that depend on the arena's units: the whole arena; one of `C_IDMAP_BIG_MIN` units or more; a smaller one. -/
theorem smIdmap_cases (L : Nat) :
    (smArenaWords L = 4294967296 ∧ smIdmap L = 536870912 ∧ smTopBytes L = 6710886400 ∧ smRoomMax L = 4294967296) ∨
      ((2936012800 ≤ smArenaWords L ∧ smArenaWords L < 4294967296) ∧ smIdmap L = 536870912 ∧ smTopBytes L = 6710886400 ∧
        smRoomMax L = 1258291200) ∨
      (smArenaWords L < 2936012800 ∧ smIdmap L = 134217728 ∧ smTopBytes L = 1879048192 ∧
        smRoomMax L = 1258291200) := by
  have hW : smArenaWords L ≤ 4294967296 := by
    simp only [smArenaWords, C_ARENA_WORDS]; lia
  by_cases h : smArenaWords L = C_ARENA_WORDS
  · refine Or.inl ⟨h, ?_⟩
    have hb : ConLecheX86.Hand.Prove.F0.IdmapLayout.C_IDMAP_BIG_MIN ≤ smArenaWords L := by rw [h]; decide
    have hi : smIdmap L = 536870912 := by unfold smIdmap; rw [if_pos hb]; rfl
    exact ⟨hi, by unfold smTopBytes; rw [hi]; rfl, by unfold smRoomMax; rw [if_pos h]; rfl⟩
  · have h' : smArenaWords L ≠ 4294967296 := h
    by_cases hb : 2936012800 ≤ smArenaWords L
    · refine Or.inr (Or.inl ⟨⟨hb, by lia⟩, ?_⟩)
      have hi : smIdmap L = 536870912 := by unfold smIdmap; rw [if_pos (show ConLecheX86.Hand.Prove.F0.IdmapLayout.C_IDMAP_BIG_MIN ≤ _ from hb)]; rfl
      exact ⟨hi, by unfold smTopBytes; rw [hi]; rfl, by unfold smRoomMax; rw [if_neg h]; rfl⟩
    · refine Or.inr (Or.inr ⟨by lia, ?_⟩)
      have hi : smIdmap L = 134217728 := by unfold smIdmap; rw [if_neg (show ¬ ConLecheX86.Hand.Prove.F0.IdmapLayout.C_IDMAP_BIG_MIN ≤ _ from hb)]; rfl
      exact ⟨hi, by unfold smTopBytes; rw [hi]; rfl, by unfold smRoomMax; rw [if_neg h]; rfl⟩

/-- At `W_SMALL_MIN ≤ L` the arena has at least 973,078,528 units. -/
theorem smArenaWords_ge {L : Nat} (hL : W_SMALL_MIN ≤ L) : 973078528 ≤ smArenaWords L := by
  simp only [smArenaWords, W_SMALL_MIN, W_ARENA_SM, EL_UNIT_SHIFT, C_ARENA_WORDS] at hL ⊢
  lia

/-- At `W_SMALL_MIN ≤ L` the arena has room for its top end: `R >> EL_UNIT_SHIFT ≤ A`. -/
theorem smTop_le_words {L : Nat} (hL : W_SMALL_MIN ≤ L) :
    smTopBytes L / 2 ^ EL_UNIT_SHIFT ≤ smArenaWords L := by
  have hA := smArenaWords_ge hL
  simp only [EL_UNIT_SHIFT]
  rcases smIdmap_cases L with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩ <;> rw [h3] <;> lia

/-- The parse's room and the top end fit in the arena: `4 limit + 12 I + C_HOISTIX_SM ≤ 4 A`, and the room is not
empty. -/
theorem smTop_fits {L : Nat} (hL : W_SMALL_MIN ≤ L) :
    4 * smArenaLimit L + 12 * smIdmap L + 268435456 ≤ 4 * smArenaWords L ∧ 503316480 ≤ smArenaLimit L := by
  have hA := smArenaWords_ge hL
  unfold smArenaLimit
  simp only [EL_UNIT_SHIFT]
  rcases smIdmap_cases L with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h2, h3, h4] <;> lia

/-- HOISTIX's area ends at the arena's end, and `pr_hoist`'s bytes lie in it. -/
theorem smHoist_end {L : Nat} (hL : W_SMALL_MIN ≤ L) :
    4 * smArenaLimit L + 12 * smIdmap L + smHoistRoom L = 4 * smArenaWords L ∧ C_HOISTIX_SM ≤ smHoistRoom L := by
  have h := (smTop_fits hL).1
  simp only [smHoistRoom, EL_UNIT_SHIFT, C_HOISTIX_SM]
  lia

/-- The small map's facts, at every `L ≥ W_SMALL_MIN`. -/
theorem small_OK {L : Nat} (hL : W_SMALL_MIN ≤ L) : (small L).OK L := by
  have hE := (smHoist_end hL).1
  have hW : smArenaWords L ≤ C_ARENA_WORDS := by
    simp only [smArenaWords]; lia
  have hR : smArenaLimit L ≤ smArenaWords L := by lia
  have hA : W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaWords L ≤ L := by
    simp only [smArenaWords, W_SMALL_MIN, W_ARENA_SM, EL_UNIT_SHIFT] at hL ⊢
    lia
  have hfix := small_fixed_below L
  refine ⟨?_, hA, ?_, hR, hW⟩
  · intro a ha
    simp only [areas, List.mem_append] at ha
    rcases ha with ha | ha
    · have := hfix a ha
      show a.1 + a.2 ≤ W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaWords L
      lia
    · simp only [topAreas, small, List.mem_cons, List.not_mem_nil, or_false] at ha
      simp only [EL_UNIT_SHIFT] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [small, EL_UNIT_SHIFT] <;> lia
  · simp only [areas, List.pairwise_append]
    refine ⟨small_fixed_apart L, pairwise_of_adj (small_top_adj L), ?_⟩
    · intro a ha b hb
      have := hfix a ha
      simp only [topAreas, small, List.mem_cons, List.not_mem_nil, or_false] at hb
      unfold Apart
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp only [] <;> lia

/-! ## The map `entry_layout` chooses at L -/

/-- The map the layout lays out at L: the full map from `W_END`, the small map below it
(`entry_layout.s`:175-177, `cmpq W_END; jb entry_layout__small`). -/
def ofL (L : Nat) : LMap := if W_END ≤ L then full else small L

/-- `M` is the map the layout chose at L, and L is large enough for it (no give-up). -/
def LMap.Is (M : LMap) (L : Nat) : Prop :=
  (M = full ∧ W_END ≤ L) ∨ (M = small L ∧ W_SMALL_MIN ≤ L ∧ L < W_END)

theorem ofL_is {L : Nat} (hL : W_SMALL_MIN ≤ L) : (ofL L).Is L := by
  unfold ofL LMap.Is
  by_cases h : W_END ≤ L
  · rw [ite_eq_left h]; exact Or.inl ⟨rfl, h⟩
  · rw [ite_eq_right h]; exact Or.inr ⟨rfl, hL, by lia⟩

theorem LMap.Is.ok {M : LMap} {L : Nat} (h : M.Is L) : M.OK L := by
  rcases h with ⟨rfl, hL⟩ | ⟨rfl, hL, -⟩
  · exact full_OK hL
  · exact small_OK hL

theorem full_is {L : Nat} (hL : W_END ≤ L) : full.Is L := Or.inl ⟨rfl, hL⟩

theorem small_is {L : Nat} (hL : W_SMALL_MIN ≤ L) (hL' : L < W_END) : (small L).Is L := Or.inr ⟨rfl, hL, hL'⟩

/-- Both maps reach at least `W_SMALL_MIN` past W'. -/
theorem LMap.Is.small_le_endB {M : LMap} {L : Nat} (h : M.Is L) : W_SMALL_MIN ≤ M.endB := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, hL, -⟩
  · decide
  · show W_SMALL_MIN ≤ W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaWords L
    simp only [smArenaWords, W_ARENA_SM, EL_UNIT_SHIFT, W_SMALL_MIN, C_ARENA_WORDS] at hL ⊢
    lia

/-- PWM's area ends below `W_SMALL_MIN`, so below both maps' ends. -/
theorem LMap.Is.pwm_lt_endB {M : LMap} {L : Nat} (h : M.Is L) :
    M.pwm + ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES < M.endB := by
  have he := h.small_le_endB
  have hp : M.pwm + ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES ≤ 10703863808 := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · show ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL + ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES ≤
        10703863808
      decide
    · show ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_SM + ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES ≤
        10703863808
      decide
  have c : W_SMALL_MIN = 14159970304 := rfl
  lia

/-- The table of the states met before ends below `W_SMALL_MIN`, so below both maps' ends. -/
theorem LMap.Is.ask_lt_endB {M : LMap} {L : Nat} (h : M.Is L) :
    M.ask + ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES < M.endB := by
  have he := h.small_le_endB
  have hp : M.ask + ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES ≤ 10737418240 := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · show ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL + ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES ≤
        10737418240
      decide
    · show ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_SM + ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES ≤
        10737418240
      decide
  have c : W_SMALL_MIN = 14159970304 := rfl
  lia

/-- The table of the states met before is 64-aligned on both maps: a place is one line. -/
theorem LMap.Is.ask_mod64 {M : LMap} {L : Nat} (h : M.Is L) : M.ask % 64 = 0 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · show ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL % 64 = 0
    decide
  · show ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_SM % 64 = 0
    decide

/-- The list of far numbers ends inside both maps. -/
theorem LMap.Is.far_lt_endB {M : LMap} {L : Nat} (h : M.Is L) : M.far + 16 * 2 ^ M.farMaxLog < M.endB := by
  have he := h.small_le_endB
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · have hp : (small L).far + 16 * 2 ^ (small L).farMaxLog = 8589934592 := by
      show ConLecheX86.Hand.Prove.F0.FarLayout.W_FAR_SM + 16 * 2 ^ ConLecheX86.Hand.Prove.F0.FarLayout.C_FAR_LOG_SM = 8589934592
      decide
    have c : W_SMALL_MIN = 14159970304 := rfl
    lia

theorem LMap.Is.x2_lt_endB {M : LMap} {L : Nat} (h : M.Is L) : M.x2 + ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES < M.endB := by
  have he := h.small_le_endB
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · have hp : (small L).x2 + ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES = 7113543680 := by
      show ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_SM + ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES = 7113543680
      decide
    have c : W_SMALL_MIN = 14159970304 := rfl
    lia

theorem LMap.Is.wka_lt_endB {M : LMap} {L : Nat} (h : M.Is L) : ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA + ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES < M.endB := by
  have he := h.small_le_endB
  have c : ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA + ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES < W_SMALL_MIN := by decide
  lia

/-- The second home of the pairs' table ends inside both maps. -/
theorem LMap.Is.pair2_lt_endB {M : LMap} {L : Nat} (h : M.Is L) : M.pair2 + ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES < M.endB := by
  have he := h.small_le_endB
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · have hp : (small L).pair2 + ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES = 7851737088 := by
      show ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_SM + ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES = 7851737088
      decide
    have c : W_SMALL_MIN = 14159970304 := rfl
    lia

/-- PWM's place is 8-aligned on both maps. -/
theorem LMap.Is.pwm_mod8 {M : LMap} {L : Nat} (h : M.Is L) : M.pwm % 8 = 0 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · show ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL % 8 = 0
    decide
  · show ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_SM % 8 = 0
    decide

/-! ## The zero areas handed on at the entry, over the map -/

end ConLecheX86.F2.Prove.F0.LayoutMap
