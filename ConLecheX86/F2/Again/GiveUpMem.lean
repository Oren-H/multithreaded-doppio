import ConLecheX86.F2.Again.GiveUp
import ConLecheX86.F2.Again.Restart.Areas
import ConLecheX86.Isa.Pick

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK padOf)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Prove.F0.LayoutMap (small smArenaLimit)
open ConLecheX86.F2.Model.Layout (W_ARENA_SM W_TAPP_SM W_TLAM_SM W_TPI_SM W_TGEN_SM W_INST_SM C_TAPP_MAXLOG_SM C_TLAM_MAXLOG_SM C_TPI_MAXLOG_SM C_TGEN_MAXLOG_SM W_SMALL_MIN)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT2 (FrontAt viewImg)
open ConLecheX86.Isa.Loose

namespace ConLecheX86.F2.Again

/-! ## 1. The state block's words -/

/-- Where `StoreWords` stands. -/
def storeOffs : List (Nat × Nat) :=
  [(72, 8), (80, 8), (88, 8), (128, 8), (136, 8), (144, 8), (152, 8), (160, 8), (2304, 8), (2320, 8), (2360, 4), (192, 8), (200, 8), (208, 8), (216, 8), (224, 8), (2328, 8), (2336, 8),
   (256, 8), (264, 8), (272, 8), (280, 8), (288, 8), (2344, 8), (2352, 8)]

/-- Where `GenWords` stands. -/
def genOffs : List (Nat × Nat) := [(320, 8), (328, 8), (336, 8), (344, 8), (352, 8), (3704, 8)]

theorem owns_storeWords (S : BitVec 64) (img : StoreImg2) : OwnsL (StoreWords S img) (offs S storeOffs) := by
  unfold StoreWords
  exact (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <|
    (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word32 _ _).sep <| (ownsL_word64 _ _).sep <|
    (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <|
    (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep (ownsL_word64 _ _)

theorem owns_genWords (S : BitVec 64) (g : GenImg) : OwnsL (GenWords S g) (offs S genOffs) := by
  unfold GenWords
  exact (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep <| (ownsL_word64 _ _).sep (ownsL_word64 _ _)

theorem ownsL_append {A : SepProp} {S : BitVec 64} {l l' : List (Nat × Nat)} (h : OwnsL A (offs S l ++ offs S l')) : OwnsL A (offs S (l ++ l')) := by
  unfold offs at h ⊢; rwa [List.map_append]

/-- **Two assertions of one memory at numbered places of one region.** -/
theorem sat_two {m : DataMem} {S : BitVec 64} {A A' F G : SepProp} {l l' : List (Nat × Nat)} {N : Nat} (hS : S.toNat + N ≤ 2 ^ 64) (hA : OwnsL A (offs S l)) (hA' : OwnsL A' (offs S l'))
    (hl : ∀ p ∈ l, p.1 + p.2 ≤ N) (hl' : ∀ p ∈ l', p.1 + p.2 ≤ N) (hb : ∀ p ∈ l, ∀ q ∈ l', Beside p q) (h : m ⊨ A ∗ F) (h' : m ⊨ A' ∗ G) :
    OwnsL (A ∗ A') (offs S (l ++ l')) ∧ m ⊨ (A ∗ A') ∗ anyHeap :=
  ⟨ownsL_append (hA.sep hA'), sat_both hA hA' (apart_off hS hl hl' hb) h h'⟩

theorem drop_left {A B X : SepProp} (h : B ⊢ X ∗ anyHeap) : A ∗ B ⊢ X ∗ anyHeap := by
  refine entails_trans (sepConj_mono (entails_anyHeap A) h) ?_
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = X ∗ (anyHeap ∗ anyHeap))) ?_
  exact sepConj_mono_right (entails_anyHeap _)

theorem drop_right {A B X : SepProp} (h : A ⊢ X ∗ anyHeap) : A ∗ B ⊢ X ∗ anyHeap := by
  rw [sepConj_comm]; exact drop_left h

section View
variable [XHost]

/-- The words of the state block that the view holds for the restart. -/
theorem whole_words (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.View.WholeImg) :
    ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B x ⊢ ((StoreWords S x.img ∗ GenWords S x.tv.gen) ∗ ((S + 384#64) ↦₆₄ x.tv.bv.base)) ∗ anyHeap := by
  unfold ConLecheX86.F2.Prove.View.WholeM.WholeCells
  generalize ConLecheX86.F2.Prove.View.wEnvCells S B x.env = E1
  generalize ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs = E2
  generalize ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B x.kept = E3
  show StoreCells2 B S x.img ∗ ((BvarCells S x.tv.bv ∗ GenCells S x.tv.gen) ∗ (E1 ∗ (E2 ∗ E3))) ⊢ _
  rw [storeCells2_words, genCells_words]
  unfold BvarCells
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = ((StoreWords S x.img ∗ GenWords S x.tv.gen) ∗ ((S + 384#64) ↦₆₄ x.tv.bv.base)) ∗
    (StoreArrays B x.img ∗ (ConLecheX86.Prove.Store.pointsToWords32 x.tv.bv.base x.tv.bv.slots) ∗ (x.tv.gen.base ↦₆₄* x.tv.gen.slots) ∗ (E1 ∗ (E2 ∗ E3))))) ?_
  exact sepConj_mono_right (entails_anyHeap _)

/-- The same out of the front's output at `q`. -/
theorem front_words {a : CallArgs} {E : (MMi a).I.G → Prop} {b pb : ByteArray} {S B lo r : BitVec 64} {q : FrontGhost (MMi a).I} :
    FrontAt (MMi a).I E b pb S B lo r q ⊢ ((StoreWords S (imgAt a q) ∗ GenWords S (genAt a q)) ∗ ((S + 384#64) ↦₆₄ (viewImg a q.g0).tv.bv.base)) ∗ anyHeap := by
  unfold FrontAt
  refine pure_elim fun _ => drop_right (drop_right (drop_left ?_))
  exact entails_trans (Entails.of_eq (ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole (ConLecheX86.F2.Compose.HostT.OutAt a) (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M S B q.σ0 q.g0))
    (drop_right (whole_words _ _ _ _))

variable {a : CallArgs} {E : (MMi a).I.G → Prop} {q : FrontGhost (MMi a).I} {ws : List (BitVec 64)} {w : Saved} {v : BitVec 64} {W : Nat → Prop} {hF : Heap} {m0 mg : DataMem}

/-- The region does not wrap, holds the small map at least, and its base is a multiple of 2 MiB. -/
theorem GaveUp.nums (h : GaveUp a E q ws w v W hF m0 mg) : (Wof a).toNat + Lof a ≤ 2 ^ 64 ∧ 14159970304 ≤ Lof a ∧ (Wof a).toNat % 2 ^ 21 = 0 := by
  have hb : (padOf a.work).toNat + 2097152 ≤ a.wlen := h.boot
  have hs : a.work.toNat + a.wlen ≤ 2 ^ 64 := h.slice
  have hL : Lof a = a.wlen - (padOf a.work).toNat := rfl
  obtain ⟨e1, e2⟩ := ConLecheX86.Prove.F9.ClCheck.wbase_aligned a.work a.wlen hs (by lia)
  have eW : (Wof a).toNat = (a.work + padOf a.work).toNat := rfl
  refine ⟨by lia, h.el, by lia⟩

/-- **Outside the call's work region the two memories agree**: the first fold writes the region alone. -/
theorem GaveUp.outside (h : GaveUp a E q ws w v W hF m0 mg) {x : BitVec 64} (hx : ¬ InRegion a.work a.wlen x) : mg[x]? = m0[x]? :=
  h.out x fun hW => hx (h.inside x hW)

/-- A word of the block at its place. -/
theorem GaveUp.word (h : GaveUp a E q ws w v W hF m0 mg) {i : Nat} (hi : i < 512) : m0 ⊨ ((Wof a + BitVec.ofNat 64 (8 * i)) ↦₆₄ ws.getD i 0#64) ∗ anyHeap :=
  words_word h.block (by rw [h.len]; exact hi)

/-- **The block's words are the state behind the reading and a rest.** -/
theorem GaveUp.block_state (h : GaveUp a E q ws w v W hF m0 mg) (hbv : (viewImg a q.g0).tv.bv.base = Wof a + BitVec.ofNat 64 bvarOff) :
    ∃ r : Heap, (Wof a ↦₆₄* ws) ⊢ StateW (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (imgAt a q) (genAt a q) (Wof a + BitVec.ofNat 64 bvarOff) (ws.getD 263 0#64) (ws.getD 256 0#64)
      (ws.getD 115 0#64) (ws.getD 80 0#64) ∗ exactly r := by
  obtain ⟨hS, hL, -⟩ := h.nums
  have hS' : (Wof a).toNat + 4096 ≤ 2 ^ 64 := Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (by decide) hL) _) hS
  have h1 : m0 ⊨ ((StoreWords (Wof a) (imgAt a q) ∗ GenWords (Wof a) (genAt a q)) ∗ ((Wof a + 384#64) ↦₆₄ (Wof a + BitVec.ofNat 64 bvarOff))) ∗ anyHeap := by
    rw [← hbv]
    exact Satisfies.mono (drop_right front_words) h.front
  have o1 : OwnsL ((StoreWords (Wof a) (imgAt a q) ∗ GenWords (Wof a) (genAt a q)) ∗ ((Wof a + 384#64) ↦₆₄ (Wof a + BitVec.ofNat 64 bvarOff))) (offs (Wof a) ((storeOffs ++ genOffs) ++ [(384, 8)])) :=
    ownsL_append ((ownsL_append ((owns_storeWords _ _).sep (owns_genWords _ _))).sep (ownsL_word64 _ _))
  have w1 : m0 ⊨ ((Wof a + 2104#64) ↦₆₄ ws.getD 263 0#64) ∗ anyHeap := h.word (i := 263) (by decide)
  have w2 : m0 ⊨ ((Wof a + 2048#64) ↦₆₄ ws.getD 256 0#64) ∗ anyHeap := h.word (i := 256) (by decide)
  have w3 : m0 ⊨ ((Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗ anyHeap := by rw [← h.warena]; exact h.word (i := 268) (by decide)
  have w4 : m0 ⊨ ((Wof a + 920#64) ↦₆₄ ws.getD 115 0#64) ∗ anyHeap := h.word (i := 115) (by decide)
  have w5 : m0 ⊨ ((Wof a + 640#64) ↦₆₄ ws.getD 80 0#64) ∗ anyHeap := h.word (i := 80) (by decide)
  obtain ⟨o2, h2⟩ := sat_two hS' o1 (l' := [(2104, 8)]) (ownsL_word64 _ _) (by decide) (by decide) (by decide) h1 w1
  obtain ⟨o3, h3⟩ := sat_two hS' o2 (l' := [(2048, 8)]) (ownsL_word64 _ _) (by decide) (by decide) (by decide) h2 w2
  obtain ⟨o4, h4⟩ := sat_two hS' o3 (l' := [(2144, 8)]) (ownsL_word64 _ _) (by decide) (by decide) (by decide) h3 w3
  obtain ⟨o5, h5⟩ := sat_two hS' o4 (l' := [(920, 8)]) (ownsL_word64 _ _) (by decide) (by decide) (by decide) h4 w4
  obtain ⟨o6, h6⟩ := sat_two hS' o5 (l' := [(640, 8)]) (ownsL_word64 _ _) (by decide) (by decide) (by decide) h5 w5
  obtain ⟨r, hr⟩ := words_pick o6 (fun x hx => by rw [h.len]; exact in_off hS' (by decide) hx) h.block h6
  refine ⟨r, entails_trans hr (Entails.of_eq ?_)⟩
  unfold StateW
  ac_rfl

end View

/-! ## 2. The stretches -/

/-- The stretches below the arena, `(offset, bytes)`: the block, its copy, the flag, the stack's top, the areas of the restart, the instantiation memo, the four tables. -/
def headOffs (n sa sl sp sg : Nat) : List (Nat × Nat) :=
  [(0, 4096), (57737216, 4096), (57741312, 8), (2751463384, 40)] ++ (restartAreas ++ [(570425344, n), (4294967296, sa), (3221225472, sl), (3489660928, sp), (3758096384, sg)])

/-- The same at their largest lengths. -/
def headMax : List (Nat × Nat) := headOffs 16777216 2147483648 268435456 268435456 536870912

set_option maxRecDepth 100000 in
theorem headMax_beside : headMax.Pairwise Beside := by decide

set_option maxRecDepth 100000 in
theorem headMax_in : ∀ p ∈ headMax, p.1 + p.2 ≤ 10267656192 := by decide

theorem shrunk_refl : ∀ l : List (Nat × Nat), Shrunk l l
  | [] => trivial
  | _ :: l => ⟨⟨rfl, Nat.le_refl _⟩, shrunk_refl l⟩

theorem shrunk_append : ∀ {l b l' b' : List (Nat × Nat)}, Shrunk l b → Shrunk l' b' → Shrunk (l ++ l') (b ++ b')
  | [], [], _, _, _, h' => h'
  | _ :: _, _ :: _, _, _, h, h' => ⟨h.1, shrunk_append h.2 h'⟩

theorem headOffs_shrunk {n sa sl sp sg : Nat} (h1 : n ≤ 16777216) (h2 : sa ≤ 2147483648) (h3 : sl ≤ 268435456) (h4 : sp ≤ 268435456) (h5 : sg ≤ 536870912) :
    Shrunk (headOffs n sa sl sp sg) headMax :=
  shrunk_append (shrunk_refl _) (shrunk_append (shrunk_refl _) ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩, ⟨rfl, h3⟩, ⟨rfl, h4⟩, ⟨rfl, h5⟩, trivial⟩)

/-- **With the arena behind them: no two share a byte, and all lie in the region.** -/
theorem heads_beside {n sa sl sp sg u L : Nat} (h : Shrunk (headOffs n sa sl sp sg) headMax) (hu : 10267656192 + u ≤ L) :
    (headOffs n sa sl sp sg ++ [(10267656192, u)]).Pairwise Beside ∧ ∀ p ∈ headOffs n sa sl sp sg ++ [(10267656192, u)], p.1 + p.2 ≤ L := by
  have hin : ∀ p ∈ headOffs n sa sl sp sg, p.1 + p.2 ≤ 10267656192 := fun p hp => by
    obtain ⟨s, hs, e1, e2⟩ := h.mem p hp
    have := headMax_in s hs
    lia
  refine ⟨List.pairwise_append.mpr ⟨h.beside headMax_beside, List.pairwise_singleton _ _, fun p hp q hq => ?_⟩, fun p hp => ?_⟩
  · rw [List.mem_singleton.mp hq]; exact Or.inl (hin p hp)
  · rcases List.mem_append.mp hp with hp | hp
    · have := hin p hp; lia
    · rw [List.mem_singleton.mp hp]; exact hu

theorem anyAreas_pieces (S : BitVec 64) : ∀ l : List (Nat × Nat), pieces (offs S l) = anyAreas S l
  | [] => rfl
  | (o, n) :: l => by
    show memRegion (S + BitVec.ofNat 64 o) n ∗ pieces (offs S l) = memRegion (S + BitVec.ofNat 64 o) n ∗ anyAreas S l
    rw [anyAreas_pieces S l]

theorem offs_append (S : BitVec 64) (l l' : List (Nat × Nat)) : offs S (l ++ l') = offs S l ++ offs S l' := List.map_append

/-- The stretches one by one. -/
theorem pieces_heads (S : BitVec 64) (n sa sl sp sg u : Nat) : pieces (offs S (headOffs n sa sl sp sg ++ [(10267656192, u)])) =
    memRegion S 4096 ∗ (memRegion (S + 57737216#64) 4096 ∗ (memRegion (S + 57741312#64) 8 ∗ (memRegion (S + 2751463384#64) 40 ∗ (anyAreas S restartAreas ∗ (memRegion (S + 570425344#64) n ∗
      (memRegion (S + 4294967296#64) sa ∗ (memRegion (S + 3221225472#64) sl ∗ (memRegion (S + 3489660928#64) sp ∗ (memRegion (S + 3758096384#64) sg ∗ memRegion (S + 10267656192#64) u))))))))) := by
  unfold headOffs
  rw [offs_append, offs_append, offs_append, pieces_append, pieces_append, pieces_append, anyAreas_pieces S restartAreas]
  simp only [offs, List.map_cons, List.map_nil, pieces, sepConj_emp, BitVec.add_zero]
  ac_rfl

/-! ## 3. The memory at the give-up -/

/-- `HeadArgs.mem` with every place as the region's base and a number. -/
def HeadMem (S : BitVec 64) (vs ws : List (BitVec 64)) (v : BitVec 64) (us sa sl sp : List (BitVec 32)) (sg : List (BitVec 64)) (n : Nat) : SepProp :=
  (S ↦₆₄* vs) ∗ ((S + 57737216#64) ↦₆₄* ws) ∗ ((S + 57741312#64) ↦₆₄ v) ∗ memRegion (S + 2751463384#64) 40 ∗ (anyAreas S restartAreas ∗ memRegion (S + 570425344#64) n ∗
    ((X86WP.Heap.pointsToWords32 (S + 10267656192#64) us) ∗ (X86WP.Heap.pointsToWords32 (S + 4294967296#64) sa) ∗ (X86WP.Heap.pointsToWords32 (S + 3221225472#64) sl) ∗
      (X86WP.Heap.pointsToWords32 (S + 3489660928#64) sp)) ∗ ((S + 3758096384#64) ↦₆₄* sg))

/-- Units, any. -/
theorem region_words32 : ∀ (n : Nat) (a : BitVec 64), 4 * n ≤ 2 ^ 64 → memRegion a (4 * n) ⊢ ∃∗ vs : List (BitVec 32), ⌜vs.length = n⌝ ∗ X86WP.Heap.pointsToWords32 a vs :=
  fun n a h => ConLecheX86.F2.Prove.F1.PsLines2.region32 n a h

section Mem
variable [XHost] {a : CallArgs} {E : (MMi a).I.G → Prop} {q : FrontGhost (MMi a).I} {ws : List (BitVec 64)} {w : Saved} {v : BitVec 64} {W : Nat → Prop} {hF : Heap} {m0 mg : DataMem}

/-- The slots of the four tables fill their places. -/
structure Lens (a : CallArgs) (q : FrontGhost (MMi a).I) : Prop where
  sa : (imgAt a q).tapp.slots.length = 2 ^ (imgAt a q).tapp.lg
  sl : (imgAt a q).tlam.slots.length = 2 ^ (imgAt a q).tlam.lg
  sp : (imgAt a q).tpi.slots.length = 2 ^ (imgAt a q).tpi.lg
  sg : (genAt a q).slots.length = 2 ^ (genAt a q).lg

theorem HeadPure.lens (hp : HeadPure a q ws mg) : Lens a q :=
  ⟨hp.imgs.1.tapp.len, hp.imgs.1.tlam.len, hp.imgs.1.tpi.len, hp.imgs.2.1.len⟩

/-- What the numbers of `HeadPure` say of the stretches. -/
theorem HeadPure.shrunk (hp : HeadPure a q ws mg) : Shrunk (headOffs (memoBytes (ws.getD 80 0#64)) (4 * (imgAt a q).tapp.slots.length) (4 * (imgAt a q).tlam.slots.length)
    (4 * (imgAt a q).tpi.slots.length) (8 * (genAt a q).slots.length)) headMax := by
  obtain ⟨l1, l2, l3, l4⟩ := hp.lens
  have p1 : 2 ^ (imgAt a q).tapp.lg ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) hp.tapp.2
  have p2 : 2 ^ (imgAt a q).tlam.lg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hp.tlam.2
  have p3 : 2 ^ (imgAt a q).tpi.lg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hp.tpi.2
  have p4 : 2 ^ (genAt a q).lg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hp.tgen.2
  exact headOffs_shrunk hp.memoLe (by lia) (by lia) (by lia) (by lia)

/-- The arena lies in the region. -/
theorem HeadPure.arena (hp : HeadPure a q ws mg) (h : GaveUp a E q ws w v W hF m0 mg) : 10267656192 + 4 * (imgAt a q).us.length ≤ Lof a := by
  have hM := (mapOf_is h.el).ok
  have i := hM.inside ((mapOf a).arena, 2 ^ ConLecheX86.F2.Model.Layout.EL_UNIT_SHIFT * (mapOf a).arenaLimit)
    (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.topAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have i2 := hM.endB_le
  have e1 : (mapOf a).arena = 10267656192 := by rw [hp.small]; rfl
  have e2 : (mapOf a).arenaLimit = smArenaLimit (Lof a) := by rw [hp.small]; rfl
  have u := hp.units
  dsimp only at i
  rw [e1, e2, show 2 ^ ConLecheX86.F2.Model.Layout.EL_UNIT_SHIFT = 4 from rfl] at i
  lia

theorem HeadPure.top (hp : HeadPure a q ws mg) : ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a = Wof a + 2751463424#64 := by
  show Wof a + BitVec.ofNat 64 (mapOf a).stackHi = _
  rw [hp.small]; rfl

theorem HeadPure.base (hp : HeadPure a q ws mg) : ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a = Wof a + 10267656192#64 := by
  show Wof a + BitVec.ofNat 64 (mapOf a).arena = _
  rw [hp.small]; rfl

/-- By the small map's places `HeadArgs.mem` is that. -/
theorem headMem_eq (hp : HeadPure a q ws mg) (f : Found) {Rst : SepProp} :
    (headOf a q ws w v f Rst).mem = HeadMem (Wof a) f.vs ws v f.us f.sa f.sl f.sp f.sg (memoBytes (ws.getD 80 0#64)) := by
  have et : ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 40#64 = Wof a + 2751463384#64 := by rw [hp.top]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  show ((Wof a ↦₆₄* f.vs) ∗ ((Wof a + 57737216#64) ↦₆₄* ws) ∗ ((Wof a + 57741312#64) ↦₆₄ v) ∗ memRegion (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 40#64) 40 ∗
    (anyAreas (Wof a) restartAreas ∗ memRegion (ws.getD 115 0#64) (memoBytes (ws.getD 80 0#64)) ∗
      ((X86WP.Heap.pointsToWords32 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) f.us) ∗ (ConLecheX86.Prove.Store.pointsToWords32 (imgAt a q).tapp.base f.sa) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (imgAt a q).tlam.base f.sl) ∗ (ConLecheX86.Prove.Store.pointsToWords32 (imgAt a q).tpi.base f.sp)) ∗ ((genAt a q).base ↦₆₄* f.sg))) = _
  rw [et, hp.base, hp.memo, hp.tapp.1, hp.tlam.1, hp.tpi.1, hp.tgen.1, ConLecheX86.F2.Compose.HostT2.store_words32_eq, ConLecheX86.F2.Compose.HostT2.store_words32_eq,
    ConLecheX86.F2.Compose.HostT2.store_words32_eq]
  rfl

/-- **The memory at the give-up is what `cl_again` works on, beside anything.** -/
theorem giveUp_mem (h : GaveUp a E q ws w v W hF m0 mg) (hp : HeadPure a q ws mg) :
    ∃ f : Found, (f.vs.length = 512 ∧ f.us.length = (imgAt a q).us.length ∧ f.sa.length = (imgAt a q).tapp.slots.length ∧ f.sl.length = (imgAt a q).tlam.slots.length ∧
      f.sp.length = (imgAt a q).tpi.slots.length ∧ f.sg.length = (genAt a q).slots.length) ∧ mg ⊨ HeadMem (Wof a) f.vs ws v f.us f.sa f.sl f.sp f.sg (memoBytes (ws.getD 80 0#64)) ∗ anyHeap := by
  obtain ⟨hS, hL, -⟩ := h.nums
  have hA := hp.arena h
  obtain ⟨hbs, hins⟩ := heads_beside hp.shrunk hA
  have h0 : mg ⊨ memRegion (Wof a) (Lof a) ∗ exactly hF := sat_region_again h.keys h.frame h.region
  have h1 : mg ⊨ pieces (offs (Wof a) (headOffs (memoBytes (ws.getD 80 0#64)) (4 * (imgAt a q).tapp.slots.length) (4 * (imgAt a q).tlam.slots.length)
      (4 * (imgAt a q).tpi.slots.length) (8 * (genAt a q).slots.length) ++ [(10267656192, 4 * (imgAt a q).us.length)])) ∗ anyHeap := by
    refine Satisfies.mono (drop_right (region_carve (pairwise_off hS hins hbs) fun p hp x hx => ?_)) h0
    exact in_off hS hins ⟨p, hp, hx⟩
  rw [pieces_heads] at h1
  replace h1 := Satisfies.mono (Entails.of_eq (sepConj_assoc _ _ _)) h1
  have b1 : 4 * (imgAt a q).us.length ≤ 2 ^ 64 := by lia
  obtain ⟨l1, l2, l3, l4⟩ := hp.lens
  have p1 : 2 ^ (imgAt a q).tapp.lg ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) hp.tapp.2
  have p2 : 2 ^ (imgAt a q).tlam.lg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hp.tlam.2
  have p3 : 2 ^ (imgAt a q).tpi.lg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hp.tpi.2
  have p4 : 2 ^ (genAt a q).lg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hp.tgen.2
  obtain ⟨vs, lvs, h2⟩ := sat_open (Restart.region_words 512 (Wof a) (by decide)) h1
  have h3 := sat_swap (owns_region _ _) (Owns.congr (owns_words64 (Wof a + 57737216#64) ws) fun x => by rw [h.len]) (sat_next h2) h.copy
  have h4 := sat_swap (owns_region _ _) (owns_word64 (Wof a + 57741312#64) v) (sat_next h3) h.flag
  have h5 := sat_next (sat_next (sat_next (sat_next h4)))
  obtain ⟨sa, lsa, h6⟩ := sat_open (region_words32 _ (Wof a + 4294967296#64) (by lia)) h5
  obtain ⟨sl, lsl, h7⟩ := sat_open (region_words32 _ (Wof a + 3221225472#64) (by lia)) (sat_next h6)
  obtain ⟨sp, lsp, h8⟩ := sat_open (region_words32 _ (Wof a + 3489660928#64) (by lia)) (sat_next h7)
  obtain ⟨sg, lsg, h9⟩ := sat_open (Restart.region_words _ (Wof a + 3758096384#64) (by lia)) (sat_next h8)
  obtain ⟨us, lus, h10⟩ := sat_open (region_words32 _ (Wof a + 10267656192#64) (by lia)) (sat_rot h9)
  refine ⟨⟨vs, us, sa, sl, sp, sg⟩, ⟨lvs, lus, lsa, lsl, lsp, lsg⟩, Satisfies.mono (Entails.of_eq ?_) h10⟩
  unfold HeadMem
  ac_rfl

end Mem

end ConLecheX86.F2.Again
