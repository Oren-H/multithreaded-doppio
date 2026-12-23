import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.M1.Layout

open ConLecheX86.Model.Layout

namespace ConLecheX86.Prove.F0.LayoutMap

/-- The offsets (bytes past W') and capacities that differ between the full and the small map. -/
structure LMap where
  /-- the call stack's top (the stack is `[W_STACK_LO, stackHi)`) -/
  stackHi : Nat
  xstk : Nat
  cXstk : Nat
  limb : Nat
  cLimb : Nat
  rulet : Nat
  leqv : Nat
  inst : Nat
  /-- the side tables' largest log (RULET, LEQV, INST: `2^sideMaxLog` slots of 16 bytes) -/
  sideMaxLog : Nat
  walk : Nat
  pair : Nat
  pairMaxLog : Nat
  xmap : Nat
  xmapMaxLog : Nat
  xrec : Nat
  cXrec : Nat
  /-- the LOCAL memo T15 (at most `2^C_LOCAL_MAXLOG` sets of 32 bytes) -/
  lmemo : Nat
  /-- the LBV table (`C_LBV_BYTES`) -/
  lbv : Nat
  decl : Nat
  cDecl : Nat
  block : Nat
  cBlock : Nat
  order : Nat
  tail : Nat
  indbuf : Nat
  rulebuf : Nat
  listbuf : Nat
  cPbuf : Nat
  strbuf : Nat
  cStrbuf : Nat
  ord : Nat
  cOrd : Nat
  ib : Nat
  cIb : Nat
  env : Nat
  cEnv : Nat
  tapp : Nat
  tlam : Nat
  tpi : Nat
  tgen : Nat
  tappMaxLog : Nat
  tlamMaxLog : Nat
  tpiMaxLog : Nat
  tgenMaxLog : Nat
  arena : Nat
  /-- A: the arena's words (handles `[0, A)`); `S_ARENA_END`'s entry value -/
  arenaWords : Nat
  /-- the parse's room in words; `S_ARENA_LIMIT`'s entry value -/
  arenaLimit : Nat
  nmap : Nat
  lmap : Nat
  emap : Nat
  cIdmap : Nat
  hoistix : Nat
  cHoistix : Nat
  /-- the bytes past W' the map uses -/
  endB : Nat
  quarterMark : Bool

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

/-- The small map's arena words: `min((L - W_ARENA_SM) >> 3, C_ARENA_WORDS)` (handles are u32). -/
def smArenaWords (L : Nat) : Nat := min ((L - W_ARENA_SM) / 2 ^ EL_WORD_SHIFT) C_ARENA_WORDS

/-- The bytes of the three id maps and HOISTIX at the small arena's top end. -/
def smTopBytes : Nat := 12 * C_IDMAP_SM + C_HOISTIX_SM

/-- The small map's parse room in words: `A - R/8`. -/
def smArenaLimit (L : Nat) : Nat := smArenaWords L - smTopBytes / 2 ^ EL_WORD_SHIFT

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
  nmap := W_ARENA_SM + 8 * smArenaLimit L
  lmap := W_ARENA_SM + 8 * smArenaLimit L + 4 * C_IDMAP_SM
  emap := W_ARENA_SM + 8 * smArenaLimit L + 8 * C_IDMAP_SM
  cIdmap := C_IDMAP_SM
  hoistix := W_ARENA_SM + 8 * smArenaLimit L + 12 * C_IDMAP_SM
  cHoistix := C_HOISTIX_SM
  endB := W_ARENA_SM + 8 * smArenaWords L
  quarterMark := true

/-! ## The regions and the map's facts -/

def fixedAreas (M : LMap) : List (Nat × Nat) :=
  [(2490368, 147456), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN),(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES),
   (W_STACK_LO, M.stackHi - W_STACK_LO), (M.xstk, M.cXstk), (M.limb, M.cLimb),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog), (M.inst, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.decl, 32 * M.cDecl), (M.block, 8 * M.cBlock), (M.order, 4 * M.cDecl),
   (M.tail, M.cPbuf), (M.indbuf, M.cPbuf), (M.rulebuf, M.cPbuf), (M.listbuf, M.cPbuf), (M.strbuf, M.cStrbuf),
   (M.ord, M.cOrd), (M.ib, M.cIb), (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog), (M.env, M.cEnv),
   (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (M.lbv, C_LBV_BYTES),
   (M.tapp, 4 * 2 ^ M.tappMaxLog), (M.tlam, 4 * 2 ^ M.tlamMaxLog), (M.tpi, 4 * 2 ^ M.tpiMaxLog),
   (M.tgen, 8 * 2 ^ M.tgenMaxLog)]

/-- The arena up to the parse's room, the three id maps and HOISTIX. -/
def topAreas (M : LMap) : List (Nat × Nat) :=
  [(M.arena, 8 * M.arenaLimit), (M.nmap, 4 * M.cIdmap), (M.lmap, 4 * M.cIdmap), (M.emap, 4 * M.cIdmap),
   (M.hoistix, M.cHoistix)]

/-- Every region of the map. -/
def areas (M : LMap) : List (Nat × Nat) := fixedAreas M ++ topAreas M

/-- Two regions do not overlap. -/
def Apart (a b : Nat × Nat) : Prop := a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

instance (a b : Nat × Nat) : Decidable (Apart a b) := by unfold Apart; infer_instance

/-- The map's facts at L: every region inside `[0, M.endB)`, `M.endB ≤ L`, no two regions overlap, and the
parse's room is at most the arena's words, which are at most `C_ARENA_WORDS` (handles are u32). -/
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

/-- Regions laid end to end: each ends at or before the next one starts. -/
def Adj : List (Nat × Nat) → Prop
  | a :: b :: r => a.1 + a.2 ≤ b.1 ∧ Adj (b :: r)
  | _ => True

theorem adj_tail {a : Nat × Nat} {l : List (Nat × Nat)} (h : Adj (a :: l)) : Adj l := by
  cases l with
  | nil => trivial
  | cons b r => exact h.2

theorem adj_head : ∀ {a : Nat × Nat} {l : List (Nat × Nat)}, Adj (a :: l) → ∀ b ∈ l, a.1 + a.2 ≤ b.1
  | _, [], _, _, hb => nomatch hb
  | a, b :: r, h, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · have := adj_head h.2 c hc
      have := h.1
      omega

/-- Regions laid end to end are pairwise apart. -/
theorem pairwise_of_adj : ∀ {l : List (Nat × Nat)}, Adj l → l.Pairwise Apart
  | [], _ => List.Pairwise.nil
  | _ :: _, h => List.Pairwise.cons (fun b hb => Or.inl (adj_head h b hb)) (pairwise_of_adj (adj_tail h))

/-- The small map's L-free regions are those of `small 0`. -/
theorem small_fixedAreas (L : Nat) : fixedAreas (small L) = fixedAreas (small 0) := by
  simp only [fixedAreas, small]

theorem small_fixed_apart (L : Nat) : (fixedAreas (small L)).Pairwise Apart := by
  rw [small_fixedAreas L]; decide

/-- The small map's L-free regions all end at or below the arena. -/
theorem small_fixed_below (L : Nat) : ∀ a ∈ fixedAreas (small L), a.1 + a.2 ≤ W_ARENA_SM := by
  rw [small_fixedAreas L]; decide

/-- The small map's top regions, laid end to end from the arena's base. -/
theorem small_top_adj (L : Nat) : Adj (topAreas (small L)) := by
  simp only [Adj, topAreas, small, and_true]
  omega

/-- At `W_SMALL_MIN ≤ L` the arena has room for its top end: `R/8 ≤ A`. -/
theorem smTop_le_words {L : Nat} (hL : W_SMALL_MIN ≤ L) :
    smTopBytes / 2 ^ EL_WORD_SHIFT ≤ smArenaWords L := by
  simp only [smArenaWords, smTopBytes, W_SMALL_MIN, W_ARENA_SM, C_IDMAP_SM, C_HOISTIX_SM, EL_WORD_SHIFT,
    C_ARENA_WORDS] at hL ⊢
  omega

/-- The small map's facts, at every `L ≥ W_SMALL_MIN`. -/
theorem small_OK {L : Nat} (hL : W_SMALL_MIN ≤ L) : (small L).OK L := by
  have hR := smTop_le_words hL
  have hW : smArenaWords L ≤ C_ARENA_WORDS := Nat.min_le_right _ _
  have hA : W_ARENA_SM + 8 * smArenaWords L ≤ L := by
    simp only [smArenaWords, W_SMALL_MIN, W_ARENA_SM, EL_WORD_SHIFT] at hL ⊢
    omega
  have hfix := small_fixed_below L
  refine ⟨?_, hA, ?_, Nat.sub_le _ _, hW⟩
  · intro a ha
    simp only [areas, List.mem_append] at ha
    rcases ha with ha | ha
    · have := hfix a ha
      show a.1 + a.2 ≤ W_ARENA_SM + 8 * smArenaWords L
      omega
    · simp only [topAreas, small, List.mem_cons, List.not_mem_nil, or_false] at ha
      simp only [smArenaLimit, smTopBytes, C_IDMAP_SM, C_HOISTIX_SM, EL_WORD_SHIFT] at ha hR ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [small] <;> omega
  · simp only [areas, List.pairwise_append]
    refine ⟨small_fixed_apart L, pairwise_of_adj (small_top_adj L), ?_⟩
    · intro a ha b hb
      have := hfix a ha
      simp only [topAreas, small, List.mem_cons, List.not_mem_nil, or_false] at hb
      unfold Apart
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp only [] <;> omega

/-! ## The map `entry_layout` chooses at L -/

/-- The map the layout lays out at L: the full map from `W_END`, the small map below it. -/
def ofL (L : Nat) : LMap := if W_END ≤ L then full else small L

/-- `M` is the map the layout chose at L, and L is large enough for it (no give-up): the full map at
`W_END ≤ L`, the small map at `W_SMALL_MIN ≤ L < W_END`. A statement over the map takes `M.Is L`; its proof
splits the two cases, and in each case the map's fields are the layout's constants (the full map's `W_*`, the
small map's `*_SM` and the L-dependent top), so `rw`/`subst` then `decide`/`omega` close what they closed
before, and the full case is the old declaration itself. -/
def LMap.Is (M : LMap) (L : Nat) : Prop :=
  (M = full ∧ W_END ≤ L) ∨ (M = small L ∧ W_SMALL_MIN ≤ L ∧ L < W_END)

theorem ofL_is {L : Nat} (hL : W_SMALL_MIN ≤ L) : (ofL L).Is L := by
  unfold ofL LMap.Is
  by_cases h : W_END ≤ L
  · rw [if_pos h]; exact Or.inl ⟨rfl, h⟩
  · rw [if_neg h]; exact Or.inr ⟨rfl, hL, by omega⟩

theorem LMap.Is.ok {M : LMap} {L : Nat} (h : M.Is L) : M.OK L := by
  rcases h with ⟨rfl, hL⟩ | ⟨rfl, hL, -⟩
  · exact full_OK hL
  · exact small_OK hL

theorem full_is {L : Nat} (hL : W_END ≤ L) : full.Is L := Or.inl ⟨rfl, hL⟩

theorem small_is {L : Nat} (hL : W_SMALL_MIN ≤ L) (hL' : L < W_END) : (small L).Is L := Or.inr ⟨rfl, hL, hL'⟩

/-- Both maps lie below `W_END` and L bounds them: `M.endB ≤ W_END` and `M.endB ≤ L`. -/
theorem LMap.Is.endB_le_W_END {M : LMap} {L : Nat} (h : M.Is L) : M.endB ≤ W_END := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -, hL'⟩
  · exact Nat.le_refl _
  · show W_ARENA_SM + 8 * smArenaWords L ≤ W_END
    simp only [smArenaWords, W_ARENA_SM, EL_WORD_SHIFT, W_END, C_ARENA_WORDS] at hL' ⊢
    omega

/-- Both maps reach at least `W_SMALL_MIN` past W'. -/
theorem LMap.Is.small_le_endB {M : LMap} {L : Nat} (h : M.Is L) : W_SMALL_MIN ≤ M.endB := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, hL, -⟩
  · decide
  · show W_SMALL_MIN ≤ W_ARENA_SM + 8 * smArenaWords L
    simp only [smArenaWords, W_ARENA_SM, EL_WORD_SHIFT, W_SMALL_MIN, C_ARENA_WORDS] at hL ⊢
    omega

/-! ## The zero areas handed on at the entry, over the map -/

def otherAreasM (M : LMap) : List (Nat × Nat) :=
  [(2490368, 147456), (W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (W_OVLREC, C_OVLREC), (W_PN, C_PN),(276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES),
   (W_STACK_LO, M.stackHi - W_STACK_LO), (M.xstk, M.cXstk), (M.limb, M.cLimb),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog), (M.inst, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (M.lbv, C_LBV_BYTES),
   (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.decl, 32 * M.cDecl), (M.block, 8 * M.cBlock), (M.order, 4 * M.cDecl),
   (M.tail, M.cPbuf), (M.indbuf, M.cPbuf), (M.rulebuf, M.cPbuf), (M.listbuf, M.cPbuf), (M.strbuf, M.cStrbuf),
   (M.ord, M.cOrd), (M.ib, M.cIb), (M.nmap, 4 * M.cIdmap), (M.lmap, 4 * M.cIdmap), (M.emap, 4 * M.cIdmap),
   (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog), (M.hoistix, M.cHoistix), (M.env, M.cEnv)]

/-- Every zero area is a region of the map. -/
theorem otherAreasM_sub (M : LMap) : ∀ a ∈ otherAreasM M, a ∈ areas M := by
  intro a ha
  simp only [otherAreasM, List.mem_cons, List.not_mem_nil, or_false] at ha
  simp only [areas, fixedAreas, topAreas, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h <;> simp [h]

def xfix (a : Nat × Nat) : Nat × Nat := if a.1 = W_XREC then (W_XREC, 2 ^ XR_SHIFT * C_XREC) else a

def fixOld (l : List (Nat × Nat)) : List (Nat × Nat) :=
  l.flatMap fun a =>
    if a.1 = W_WALK then [a, (W_LOCAL, 32 * 2 ^ C_LOCAL_MAXLOG), (W_LBV, C_LBV_BYTES)] else [xfix a]

theorem xfix_of_ne {o s : Nat} (h : o ≠ W_XREC) : xfix (o, s) = (o, s) := if_neg h

theorem xfix_xrec (s : Nat) : xfix (W_XREC, s) = (W_XREC, 2 ^ XR_SHIFT * C_XREC) := if_pos rfl

theorem xfix_fst (a : Nat × Nat) : (xfix a).1 = a.1 := by
  unfold xfix
  split
  · next h => exact h.symm
  · rfl

/-- `xfix` keeps the offsets, so a filter by offset commutes with it. -/
theorem filter_map_xfix (l : List (Nat × Nat)) (q : Nat → Bool) :
    (l.map xfix).filter (fun p => q p.1) = (l.filter (fun p => q p.1)).map xfix := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro a _
  simp only [Function.comp_apply, Function.comp_def, xfix_fst]

theorem fixOld_nil : fixOld [] = [] := rfl

theorem fixOld_walk (s : Nat) (l : List (Nat × Nat)) :
    fixOld ((W_WALK, s) :: l) =
      (W_WALK, s) :: (W_LOCAL, 32 * 2 ^ C_LOCAL_MAXLOG) :: (W_LBV, C_LBV_BYTES) :: fixOld l := by
  show (if W_WALK = W_WALK then [(W_WALK, s), (W_LOCAL, 32 * 2 ^ C_LOCAL_MAXLOG), (W_LBV, C_LBV_BYTES)]
    else [xfix (W_WALK, s)]) ++ fixOld l = _
  rw [if_pos rfl]
  rfl

theorem fixOld_xrec (s : Nat) (l : List (Nat × Nat)) :
    fixOld ((W_XREC, s) :: l) = (W_XREC, 2 ^ XR_SHIFT * C_XREC) :: fixOld l := by
  have h : W_XREC ≠ W_WALK := by decide
  show (if W_XREC = W_WALK then _ else [xfix (W_XREC, s)]) ++ fixOld l = _
  rw [if_neg h, xfix_xrec]
  rfl

theorem fixOld_cons {o s : Nat} (l : List (Nat × Nat)) (h1 : o ≠ W_WALK) (h2 : o ≠ W_XREC) :
    fixOld ((o, s) :: l) = (o, s) :: fixOld l := by
  show (if o = W_WALK then _ else [xfix (o, s)]) ++ fixOld l = _
  rw [if_neg h1, xfix_of_ne h2]
  rfl

end ConLecheX86.Prove.F0.LayoutMap

/-! Axiom prints: bare in this commit; guarded from its build. -/
