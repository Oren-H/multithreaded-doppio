import DoppioParAsm.Release.ViewCells
import DoppioParAsm.EntryCounts
import ConLecheX86.F2.Again.Twice

/-!
# The front's view leaves the word at 2560 alone

`loFree_of`: at every parts that read as the release's (`Reads`), so at the concrete ones, the hypothesis `LoFree` of
`rg_cl_fold`'s theorem holds. `ViewCells.lean` has the cells that lie at fixed places; here are the store's, the
free stretches, the stack and the arena's room.

STRBUF needs its own argument: the view does not say where it starts. But it is one block of 32 MB or more, and the view
holds the words at 2360 and at 3704 of the state block beside it (`strbuf_apart`).
-/

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Isa.Loose
open ConLecheX86.F2.Again
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_pure supp_memRegion)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full small)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof padOf)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Compose.ValueM (mapAtOf mapAtOf_M)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.PinsM (ERec2 ERec2Q)
open ConLecheX86.F2.Compose.HostT2 (Placed FrontAtQ)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.View (wT)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (PureW VW)
open ConLecheX86.F2.Compose.FrPostM (OFM)
open ConLecheX86.F2.Model.Layout (EL_UNIT_SHIFT W_SMALL_MIN W_STACK_LO)
open ConLecheX86.Prove.F0.Layout (at')

namespace Doppio.Par.ViewCells

/-- A cell that is read-only, or does not lie in the eight bytes at 2560 of the state block `S`. -/
abbrev Kf (S : BitVec 64) : BitVec 64 → HeapCell → Prop := fun x c => InRegion (S + 2560#64) 8 x → ∃ b, c = .ro b

/-- A stretch above the word that does not wrap. -/
theorem above {S : BitVec 64} {o n : Nat} (ho : 2568 ≤ o) (hn : S.toNat + (o + n) ≤ 2 ^ 64) : ∀ x, InRegion (S + BitVec.ofNat 64 o) n x → ¬ InRegion (S + 2560#64) 8 x := by
  intro x hx
  by_cases h0 : n = 0
  · subst h0; exact absurd hx (Nat.not_lt_zero _)
  have hS := S.isLt
  have e1 : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  unfold InRegion at *
  generalize BitVec.ofNat 64 o = u at *
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem supp_owns {P : SepProp} {D : BitVec 64 → Prop} {S : BitVec 64} (h : Owns P D) (hD : ∀ x, D x → ¬ InRegion (S + 2560#64) 8 x) : Supp (Kf S) P :=
  fun g hg => ⟨fun x c hc hi => absurd hi (hD x (((h g hg).1 x).mpr (by rw [hc]; exact nofun))), (h g hg).2.2⟩

theorem supp_reg {S : BitVec 64} {o n : Nat} (ho : 2568 ≤ o) (hn : S.toNat + (o + n) ≤ 2 ^ 64) : Supp (Kf S) (memRegion (S + BitVec.ofNat 64 o) n) :=
  supp_owns (owns_region _ _) (above ho hn)

/-- **One block of 1352 bytes or more that misses the words at 2360 and 3704 misses the word at 2560.** -/
theorem strbuf_apart {S b : BitVec 64} {n : Nat} (hn : 1352 ≤ n) (h1 : ¬ InRegion b n (S + 2360#64)) (h2 : ¬ InRegion b n (S + 3704#64)) :
    ∀ x, InRegion b n x → ¬ InRegion (S + 2560#64) 8 x := by
  intro x hx hy
  unfold InRegion at *
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- What an image's lists take of the region. -/
structure In (S B : BitVec 64) (img : StoreImg2) (tv : StoreTImg) : Prop where
  us : ∀ x, InRegion B (4 * img.us.length) x → ¬ InRegion (S + 2560#64) 8 x
  app : ∀ x, InRegion img.tapp.base (4 * img.tapp.slots.length) x → ¬ InRegion (S + 2560#64) 8 x
  lam : ∀ x, InRegion img.tlam.base (4 * img.tlam.slots.length) x → ¬ InRegion (S + 2560#64) 8 x
  pi : ∀ x, InRegion img.tpi.base (4 * img.tpi.slots.length) x → ¬ InRegion (S + 2560#64) 8 x
  gen : ∀ x, InRegion tv.gen.base (8 * tv.gen.slots.length) x → ¬ InRegion (S + 2560#64) 8 x
  bv : ∀ x, InRegion tv.bv.base (4 * tv.bv.slots.length) x → ¬ InRegion (S + 2560#64) 8 x

/-- A word of the state block beside the one at 2560. -/
theorem word_apart {S : BitVec 64} (o n : Nat) (h : o + n ≤ 2560 ∨ 2568 ≤ o) (h2 : o + n < 2 ^ 63) : ∀ x, InRegion (S + BitVec.ofNat 64 o) n x → ¬ InRegion (S + 2560#64) 8 x :=
  fun _ hx => two_apart h h2 hx

theorem storeD_apart {S B : BitVec 64} {img : StoreImg2} {tv : StoreTImg} (h : In S B img tv) :
    ∀ x, storeD S B img.us.length img.tapp.base img.tapp.slots.length img.tlam.base img.tlam.slots.length img.tpi.base img.tpi.slots.length tv.gen.base
      tv.gen.slots.length tv.bv.base tv.bv.slots.length x → ¬ InRegion (S + 2560#64) 8 x := by
  intro x
  have w : ∀ o n : Nat, (o + n ≤ 2560 ∨ 2568 ≤ o) → o + n < 2 ^ 63 → InRegion (S + BitVec.ofNat 64 o) n x → ¬ InRegion (S + 2560#64) 8 x := fun o n h1 h2 => word_apart o n h1 h2 x
  have w8 : ∀ o : Nat, (o + 8 ≤ 2560 ∨ 2568 ≤ o) → o + 8 < 2 ^ 63 → InRegion (S + BitVec.ofNat 64 o) 8 x → ¬ InRegion (S + 2560#64) 8 x := fun o => w o 8
  unfold storeD
  exact Or.rec
    (Or.rec (h.us x) <| Or.rec (w8 72 (by decide) (by decide)) <| Or.rec (w8 80 (by decide) (by decide)) <| Or.rec (w8 88 (by decide) (by decide)) <|
      Or.rec (Or.rec (Or.rec (w8 128 (by decide) (by decide)) <| Or.rec (w8 136 (by decide) (by decide)) <| Or.rec (w8 144 (by decide) (by decide)) <|
          Or.rec (w8 152 (by decide) (by decide)) <| Or.rec (w8 160 (by decide) (by decide)) (h.app x))
        (Or.rec (w8 2304 (by decide) (by decide)) <| Or.rec (w8 2320 (by decide) (by decide)) (w 2360 4 (by decide) (by decide)))) <|
      Or.rec (Or.rec (Or.rec (w8 192 (by decide) (by decide)) <| Or.rec (w8 200 (by decide) (by decide)) <| Or.rec (w8 208 (by decide) (by decide)) <|
          Or.rec (w8 216 (by decide) (by decide)) <| Or.rec (w8 224 (by decide) (by decide)) (h.lam x))
        (Or.rec (w8 2328 (by decide) (by decide)) (w8 2336 (by decide) (by decide))))
      (Or.rec (Or.rec (w8 256 (by decide) (by decide)) <| Or.rec (w8 264 (by decide) (by decide)) <| Or.rec (w8 272 (by decide) (by decide)) <|
          Or.rec (w8 280 (by decide) (by decide)) <| Or.rec (w8 288 (by decide) (by decide)) (h.pi x))
        (Or.rec (w8 2344 (by decide) (by decide)) (w8 2352 (by decide) (by decide)))))
    (Or.rec (Or.rec (w8 384 (by decide) (by decide)) (h.bv x))
      (Or.rec (Or.rec (w8 320 (by decide) (by decide)) <| Or.rec (w8 328 (by decide) (by decide)) <| Or.rec (w8 336 (by decide) (by decide)) <|
          Or.rec (w8 344 (by decide) (by decide)) <| Or.rec (w8 352 (by decide) (by decide)) (w8 3704 (by decide) (by decide))) (h.gen x)))

/-- **The store's cells with STRBUF beside them**: neither has a cell at 2560. -/
theorem supp_store_strbuf [XHost] {S B sb : BitVec 64} {img : StoreImg2} {tv : StoreTImg} {bs : List (BitVec 8)} (hf : Fits img tv) (hi : In S B img tv) (hl : 1352 ≤ bs.length)
    (hl2 : bs.length ≤ 2 ^ 64) : Supp (Kf S) ((StoreCells2 B S img ∗ wT.cells S tv) ∗ (sb ↦ₛ bs)) := by
  have o1 := owns_store S B img tv hf
  have o2 := owns_bytes sb bs
  rintro _ ⟨g1, g2, hd, rfl, h1, h2⟩
  have s1 := supp_owns o1 (storeD_apart hi) g1 h1
  have at1 : ∀ y, storeD S B img.us.length img.tapp.base img.tapp.slots.length img.tlam.base img.tlam.slots.length img.tpi.base img.tpi.slots.length tv.gen.base
      tv.gen.slots.length tv.bv.base tv.bv.slots.length y → ¬ InRegion sb bs.length y := by
    intro y hy hz
    rcases hd.1 y with h | h
    · exact ((o1 g1 h1).1 y).mp hy h
    · rcases h with h | ⟨b, h, -⟩
      · exact ((o2 g2 h2).1 y).mp hz h
      · exact (o1 g1 h1).2.1 y b h
  have hz : ∀ (a : BitVec 64) (n : Nat), 0 < n → InRegion a n a := fun a n h => by show (a - a).toNat < n; rw [BitVec.sub_self]; exact h
  have s2 : Supp (Kf S) (sb ↦ₛ bs) := supp_owns o2 (strbuf_apart hl (at1 _ (by unfold storeD; simp only [hz _ 4 (by decide), true_or, or_true])) (at1 _ (by
    unfold storeD; simp only [hz (S + 3704#64) 8 (by decide), true_or, or_true])))
  exact supp_sepConj (Q := Kf S) (P1 := exactly g1) (P2 := exactly g2) (fun g e => by rw [show g = g1 from e]; exact s1) (fun g e => by rw [show g = g2 from e]; exact s2 g2 h2) _ ⟨g1, g2, hd, rfl, rfl, rfl⟩

/-! ## The free stretches -/

/-- The free stretches less STRBUF. -/
def Free3 (M : LMap) (S : BitVec 64) (lsp : List (BitVec 64)) (lw : List (BitVec 32)) : SepProp :=
  X2Fits (at' S M.x2) ∗ (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S ↦₆₄* lsp) ∗ memRegion (at' S M.xstk) ((at' S (M.xstk + M.cXstk)).toNat - (at' S M.xstk).toNat) ∗
    (X86WP.Heap.pointsToWords32 (S + 58720320#64) lw)

theorem freeCells_eq (M : LMap) (S : BitVec 64) (lsp : List (BitVec 64)) (lw : List (BitVec 32)) (sb : BitVec 64) (sbuf : List (BitVec 8)) :
    FreeCells M S lsp lw sb sbuf = Free3 M S lsp lw ∗ (sb ↦ₛ sbuf) := by
  unfold FreeCells Free3; ac_rfl

/-- A region between two offsets has their distance for its size. -/
theorem at_len {S : BitVec 64} {o n : Nat} (h : S.toNat + (o + n) < 2 ^ 64) : (at' S (o + n)).toNat - (at' S o).toNat = n := by
  unfold ConLecheX86.Prove.F0.Layout.at'
  rw [ConLecheX86.F2.Compose.HostT.toNat_add_ofNat, ConLecheX86.F2.Compose.HostT.toNat_add_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by lia)]; lia

/-- The places in the region that the free stretches ask for. -/
structure Rooms (M : LMap) (S : BitVec 64) : Prop where
  limb : 2568 ≤ M.limb ∧ S.toNat + (M.limb + M.cLimb) ≤ 2 ^ 64
  xstk : 2568 ≤ M.xstk ∧ S.toNat + (M.xstk + M.cXstk) < 2 ^ 64
  later : S.toNat + (58720320 + 4 * 2097136) ≤ 2 ^ 64

theorem free3_out {M : LMap} {S : BitVec 64} (h : Rooms M S) {lsp : List (BitVec 64)} {lw : List (BitVec 32)} (h1 : 8 * lsp.length ≤ M.cLimb) (h2 : lw.length ≤ 2097136) :
    Supp (Kf S) (Free3 M S lsp lw) := by
  unfold Free3
  refine supp_sepConj (supp_pure _) (supp_sepConj ?_ (supp_sepConj ?_ ?_))
  · exact supp_owns (owns_words64 _ _) (above h.limb.1 (by have := h.limb.2; lia))
  · rw [at_len h.xstk.2]
    exact supp_reg h.xstk.1 (Nat.le_of_lt h.xstk.2)
  · exact supp_owns (owns_words32H _ _ (by lia)) (above (o := 58720320) (by decide) (by have := h.later; lia))

/-! ## The whole view -/

/-- **Places of either map above the state block's words.** -/
structure Offs (M : LMap) (L : Nat) : Prop where
  far : Far M
  at_ : ∀ o ∈ [M.limb, M.xstk, M.tapp, M.tlam, M.tpi, M.tgen, M.inst, M.decl, M.block, M.order, M.arena], 2568 ≤ o
  inst : M.inst + 2 ^ 25 ≤ W_SMALL_MIN
  buf : 1352 ≤ M.cStrbuf ∧ M.cStrbuf ≤ 2 ^ 64
  end_ : M.xstk + M.cXstk < L

theorem offs_of {M : LMap} {L : Nat} (h : M.Is L) : Offs M L := by
  rcases h with ⟨rfl, hL⟩ | ⟨rfl, hL, -⟩
  · exact ⟨inferInstance, by decide, by decide, by decide, Nat.lt_of_lt_of_le (by decide) hL⟩
  · exact ⟨inferInstance, (by decide : ∀ o ∈ [(small 0).limb, (small 0).xstk, (small 0).tapp, (small 0).tlam, (small 0).tpi, (small 0).tgen, (small 0).inst, (small 0).decl, (small 0).block,
      (small 0).order, (small 0).arena], 2568 ≤ o), (by decide : (small 0).inst + 2 ^ 25 ≤ W_SMALL_MIN), (by decide : 1352 ≤ (small 0).cStrbuf ∧ (small 0).cStrbuf ≤ 2 ^ 64),
      Nat.lt_of_lt_of_le (by decide : (small 0).xstk + (small 0).cXstk < W_SMALL_MIN) hL⟩

/-- The region behind its padding does not wrap. -/
theorem region_fits {a : CallArgs} (hS : SliceOk a.work a.wlen) (hok : ElOK a) : (Wof a).toNat + Lof a ≤ 2 ^ 64 := by
  have h1 : a.work.toNat + a.wlen ≤ 2 ^ 64 := hS
  have h2 : W_SMALL_MIN ≤ a.wlen - (padOf a.work).toNat := hok
  have h3 : 0 < W_SMALL_MIN := by decide
  show (a.work + padOf a.work).toNat + (a.wlen - (padOf a.work).toNat) ≤ 2 ^ 64
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by lia)]; lia

section
variable [XHost]

theorem apart_of {a : CallArgs} (hS : SliceOk a.work a.wlen) (hok : ElOK a) {q : FrontGhost (MMi a).I}
    (hP : Placed a q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length (gOf q).w.img.us.length (gOf q).w.hs.length) : Apart (placesOf a q) := by
  have hr := region_fits hS hok
  have hL : W_SMALL_MIN ≤ Lof a := hok
  have ho := offs_of (mapOf_is hok)
  obtain ⟨d1, d2, d3, d4, d5⟩ := ConLecheX86.F2.Again.Narrow.five_in hok
  have at_ : ∀ o, o ∈ [(mapOf a).limb, (mapOf a).xstk, (mapOf a).tapp, (mapOf a).tlam, (mapOf a).tpi, (mapOf a).tgen, (mapOf a).inst, (mapOf a).decl, (mapOf a).block, (mapOf a).order, (mapOf a).arena] → 2568 ≤ o := ho.at_
  refine ⟨fun p hp => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact above (o := 8192) (by decide) (by have := hP.hlen; show (Wof a).toNat + (8192 + 4 * (gOf q).w.hs.length) ≤ _; lia)
  · show ∀ x, InRegion (Wof a + BitVec.ofNat 64 (mapAtOf a).M.inst) (8 * (2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapAtOf a).M a.b.size +
      2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapAtOf a).M a.b.size)) x → _
    rw [mapAtOf_M hok]
    have h1 : 2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) a.b.size ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) (ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_le (mapOf a) _)
    have h2 := ho.inst
    exact above (at_ _ (by simp only [List.mem_cons, true_or, or_true])) (by lia)
  · show ∀ x, InRegion q.d.db (8 * q.d.dw.length) x → _
    rw [hP.db]; exact above (at_ _ (by simp only [List.mem_cons, true_or, or_true])) (by have := hP.dlen; lia)
  · show ∀ x, InRegion q.d.bb (8 * q.d.bw.length) x → _
    rw [hP.bb]; exact above (at_ _ (by simp only [List.mem_cons, true_or, or_true])) (by have := hP.blen; lia)
  · show ∀ x, InRegion q.ob (4 * q.os.length) x → _
    rw [hP.ob]; exact above (at_ _ (by simp only [List.mem_cons, true_or, or_true])) (by have := hP.olen; lia)

/-- The image's lists lie above the word. -/
theorem in_of {a : CallArgs} (hS : SliceOk a.work a.wlen) (hok : ElOK a) {st : ConLecheX86.Model.Store} {img : StoreImg2} {tv : StoreTImg} (hi : StoreImgOK2 st img) (ht : wT.ok st img tv)
    (h : StorePlaces (mapAtOf a).M (Wof a) img tv) : In (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) img tv := by
  rw [mapAtOf_M hok] at h
  have hr := region_fits hS hok
  have hL : W_SMALL_MIN ≤ Lof a := hok
  have ho := offs_of (mapOf_is hok)
  have hM := (mapOf_is hok).ok
  have ins : ∀ s ∈ ConLecheX86.F2.Prove.F0.LayoutMap.areas (mapOf a), s.1 + s.2 ≤ Lof a := fun s hs => Nat.le_trans (hM.inside s hs) hM.endB_le
  have t1 := ins ((mapOf a).tapp, 4 * 2 ^ (mapOf a).tappMaxLog) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have t2 := ins ((mapOf a).tlam, 4 * 2 ^ (mapOf a).tlamMaxLog) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have t3 := ins ((mapOf a).tpi, 4 * 2 ^ (mapOf a).tpiMaxLog) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have t4 := ins ((mapOf a).tgen, 8 * 2 ^ (mapOf a).tgenMaxLog) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have t5 := (ConLecheX86.F2.Again.Narrow.five_in hok).2.2.2.1
  dsimp only at t1 t2 t3 t4
  have p : ∀ {x y : Nat}, x ≤ y → 2 ^ x ≤ 2 ^ y := fun h => Nat.pow_le_pow_right (by decide) h
  have e5 : 2 ^ EL_UNIT_SHIFT = 4 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.us]
    exact above (o := (mapOf a).arena) (ho.at_ _ (by simp only [List.mem_cons, true_or, or_true])) (by lia)
  · rw [h.app, show img.tapp.slots.length = 2 ^ img.tapp.lg from hi.tapp.len]
    exact above (ho.at_ _ (by simp only [List.mem_cons, true_or, or_true])) (by have := p h.appLg; lia)
  · rw [h.lam, show img.tlam.slots.length = 2 ^ img.tlam.lg from hi.tlam.len]
    exact above (ho.at_ _ (by simp only [List.mem_cons, true_or, or_true])) (by have := p h.lamLg; lia)
  · rw [h.pi, show img.tpi.slots.length = 2 ^ img.tpi.lg from hi.tpi.len]
    exact above (ho.at_ _ (by simp only [List.mem_cons, true_or, or_true])) (by have := p h.piLg; lia)
  · rw [h.gen, show tv.gen.slots.length = 2 ^ tv.gen.lg from ht.2.1.len]
    exact above (ho.at_ _ (by simp only [List.mem_cons, true_or, or_true])) (by have := p h.genLg; lia)
  · rw [h.bv, show tv.bv.slots.length = 65536 from ht.1.len]
    exact above (o := bvarOff) (by decide) (by have : bvarOff + 4 * 65536 ≤ W_SMALL_MIN := by decide
                                               lia)

theorem rooms_of {a : CallArgs} (hS : SliceOk a.work a.wlen) (hok : ElOK a) : Rooms (mapOf a) (Wof a) := by
  have hr := region_fits hS hok
  have hL : W_SMALL_MIN ≤ Lof a := hok
  have ho := offs_of (mapOf_is hok)
  have hM := (mapOf_is hok).ok
  have ins : ∀ s ∈ ConLecheX86.F2.Prove.F0.LayoutMap.areas (mapOf a), s.1 + s.2 ≤ Lof a := fun s hs => Nat.le_trans (hM.inside s hs) hM.endB_le
  have t1 := ins ((mapOf a).limb, (mapOf a).cLimb) (by simp only [ConLecheX86.F2.Prove.F0.LayoutMap.areas, ConLecheX86.F2.Prove.F0.LayoutMap.fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have t2 := ho.end_
  dsimp only at t1
  exact ⟨⟨ho.at_ _ (by simp only [List.mem_cons, true_or, or_true]), by lia⟩, ⟨ho.at_ _ (by simp only [List.mem_cons, true_or, or_true]), by lia⟩,
    by have : 58720320 + 4 * 2097136 ≤ W_SMALL_MIN := by decide
       lia⟩

/-- **The body of the front's view has no read-write cell at 2560.** -/
theorem frontBody_free {a : CallArgs} (hS : SliceOk a.work a.wlen) (hok : ElOK a) (q : FrontGhost (MMi a).I) (hQ : ERec2Q a q) (hd : ConLecheX86.Prove.F9.Decl.DeclShape q.d)
    (hos : q.os.length < 2 ^ 32) :
    Supp (Kf (Wof a)) (frontBody a q (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64)) := by
  obtain ⟨-, hP, ⟨⟨st, img, tv, lsp, lw, hs, wi, cg, hg⟩, hSP⟩, -⟩ := hQ
  change Placed a q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length (gOf q).w.img.us.length (gOf q).w.hs.length at hP
  haveI hA := apart_of hS hok hP
  have hg' : gOf q = gE (mapAtOf a).M (mapAtOf a).Lw (Wof a) a.b.size st img tv lsp lw hs wi a cg := hg
  have e1 : (gOf q).w.img = img := by rw [hg']; rfl
  have e2 : (gOf q).w.tv = tv := by rw [hg']; rfl
  have e3 : (gOf q).w.hs = hs := by rw [hg']; rfl
  have e4 : (gOf q).w.kept.lsp = lsp := by rw [hg']; rfl
  have e5 : (gOf q).w.kept.mem.fr.later.ws = lw := by rw [hg']; rfl
  change StorePlaces (mapAtOf a).M (Wof a) (gOf q).w.img (gOf q).w.tv at hSP
  have hr := region_fits hS hok
  have hL : W_SMALL_MIN ≤ Lof a := hok
  have ho := offs_of (mapOf_is hok)
  have hMM := mapAtOf_M hok
  haveI : Far (mapAtOf a).M := by rw [hMM]; exact ho.far
  rw [frontBody_eq]
  -- the stack and the arena's room
  have hst : Supp (Kf (Wof a)) (memRegion (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64).toNat - (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a).toNat)) := by
    have hf := ConLecheX86.F2.Prove.F9.ClCheck.ELM.stack_facts hok
    refine supp_reg (o := W_STACK_LO) (by decide) ?_
    have h1 := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64).isLt
    have h2 : (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a).toNat = (Wof a).toNat + W_STACK_LO := by
      show (Wof a + BitVec.ofNat 64 W_STACK_LO).toNat = _
      rw [ConLecheX86.F2.Compose.HostT.toNat_add_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia
  have hrm : Supp (Kf (Wof a)) (ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) := by
    rw [hMM]
    unfold ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom
    rintro g ⟨wt, hwt⟩
    dsimp only at hwt
    rw [pure_sepConj] at hwt
    obtain ⟨hl, hwt⟩ := hwt
    have h1 := ConLecheX86.F2.Again.Narrow.words_in hok
    have h2 := (mapOf_is hok).ok.limit_le
    have e : ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a + BitVec.ofNat 64 (4 * (mapOf a).arenaLimit) = Wof a + BitVec.ofNat 64 ((mapOf a).arena + 4 * (mapOf a).arenaLimit) := by
      show Wof a + BitVec.ofNat 64 (mapOf a).arena + _ = _
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e] at hwt
    have h3 := ho.at_ (mapOf a).arena (by simp only [List.mem_cons, true_or, or_true])
    exact supp_owns (owns_words32H _ _ (by lia)) (above (by lia) (by lia)) g hwt
  refine supp_sepConj ?_ (supp_sepConj hst hrm)
  have hdl : 8 * q.d.dw.length ≤ 2 ^ 64 := by obtain ⟨-, -, -, -, -, hb1, hb2⟩ := hd; lia
  have hbl : 8 * q.d.bw.length ≤ 2 ^ 64 := by obtain ⟨-, -, -, -, -, hb1, hb2⟩ := hd; lia
  have hB : Supp (Kf (Wof a)) (ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) q.d) := decl_out (p := placesOf a q) q.d rfl rfl rfl rfl hdl hbl
  have hO : Supp (Kf (Wof a)) (ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) q.ob q.os) := order_out (p := placesOf a q) q.ob q.os rfl rfl (by show 4 * q.os.length ≤ _; lia)
  refine supp_sepConj (supp_sepConj hB ?_) hO
  rw [hg', view_split]
  rintro g hg0
  rw [sepConj_assoc] at hg0
  rw [pure_sepConj, sepConj_assoc, pure_sepConj, pure_sepConj] at hg0
  obtain ⟨hpw, hpp, -, hg0⟩ := hg0
  rw [← hg'] at hpw
  obtain ⟨hio, htv, -, -, hko⟩ := hpw.1
  have hhs := hpw.2.2.2.1
  have hI : In (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) img tv := by rw [← e1, ← e2]; exact in_of hS hok hio htv hSP
  have hf : Fits img tv := by rw [← e1, ← e2]; exact fits_of hok hio htv hSP.us
  have hsb : wi.sbuf.length = (mapAtOf a).M.cStrbuf := hpp.2.2.2.1.2.2.1
  have hsz : (sOf q).pst.buf.size < 2 ^ 64 := hpp.1.2.2.2.1.1
  rw [hMM] at hsb
  have h3 : Supp (Kf (Wof a)) (Free3 (mapAtOf a).M (Wof a) lsp lw) := by
    rw [hMM]
    have h1 := hko.2.limbLen
    have h2 := (ConLecheX86.Hand.Compose.LaterKept.ok_later hko).1
    rw [e4, hMM] at h1
    rw [e5] at h2
    refine free3_out (rooms_of hS hok) (by lia) (Nat.le_of_eq (h2.trans (by unfold ConLecheX86.Hand.Kept.FrLater.CAP; rfl)))
  have h4 : Supp (Kf (Wof a)) (viewFixed (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) a.b.size (sOf q) st hs a lsp.length wi cg) :=
    viewFixed_out (p := placesOf a q) (mapAtOf a).M _ a.b.size (sOf q) st hs a lsp.length wi cg rfl (congrArg List.length e3) (by rw [← e3]; have := hP.hlen; lia) rfl rfl (Nat.le_of_lt hsz)
  have h5 := supp_store_strbuf (S := Wof a) (B := ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (sb := wi.sbase) (bs := wi.sbuf) hf hI (by rw [hsb]; exact ho.buf.1) (by rw [hsb]; exact ho.buf.2)
  rw [freeCells_eq] at hg0
  refine supp_sepConj h5 (supp_sepConj h3 h4) g ?_
  exact (Entails.of_eq (by ac_rfl)) g hg0

/-- **`LoFree` holds** at every parts that read as the release's, for a call whose region is large enough and does not wrap. -/
theorem loFree_of [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} {P : PartsF2 code ro k0 k1} {a : CallArgs} (hR : Reads P a) (hS : SliceOk a.work a.wlen)
    (hok : P.ElOK a) : Doppio.Par.EntryR.LoFree P a := by
  rw [hR.el] at hok
  unfold Doppio.Par.EntryR.LoFree
  have e : Doppio.Par.EntryR.View P a = ∃∗ q, ConLecheX86.F2.Again.Narrow.ViewAt a (ERec2Q a) q := hR.view
  rw [e]
  rintro g ⟨q, hq⟩
  dsimp only at hq
  unfold ConLecheX86.F2.Again.Narrow.ViewAt FrontAtQ at hq
  rw [sepConj_assoc, pure_sepConj] at hq
  obtain ⟨⟨h1, hQ⟩, hq⟩ := hq
  exact frontBody_free hS hok q hQ h1.2.1 h1.2.2.1 g hq

end

end Doppio.Par.ViewCells

#print axioms Doppio.Par.ViewCells.loFree_of
