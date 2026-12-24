import ConLecheX86.F2.Again.AtGoSame
import ConLecheX86.Isa.Carve

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Store
open ConLecheX86.Isa.Loose
open ConLecheX86.Isa.OutKeep (SameOut)
open ConLecheX86.Check.V2.DomKeep (SameKeys)
open ConLecheX86.F2.Flush.Rehash (SameHot SameGen)

namespace ConLecheX86.F2.Again

/-! ## Assertions with one heap -/

theorem single_exactly (h : Heap) : Single (exactly h) := fun _ _ h1 h2 => h1.trans h2.symm

theorem single_sepConj {P Q : SepProp} (hP : Single P) (hQ : Single Q) : Single (P ∗ Q) := by
  rintro _ _ ⟨a1, a2, -, rfl, ha, hb⟩ ⟨b1, b2, -, rfl, hc, hd⟩
  rw [hP _ _ ha hc, hQ _ _ hb hd]

theorem single_bytes (a : BitVec 64) (bs : List (BitVec 8)) : Single (a ↦ₛ bs) := fun _ _ h1 h2 =>
  (pointsToBytes_holds.mp h1).2.trans (pointsToBytes_holds.mp h2).2.symm

theorem single_word64 (a w : BitVec 64) : Single (a ↦₆₄ w) := by
  rw [pointsTo64_eq_pointsToBytes]; exact single_bytes _ _

theorem single_word32 (a : BitVec 64) (w : BitVec 32) : Single (a ↦₃₂ w) := by
  rw [pointsTo32_eq_pointsToBytes]; exact single_bytes _ _

variable {m m' : DataMem} {P F F' : SepProp}

/-- **Two memories that satisfy it share its heap.** -/
theorem single_two (hP : Single P) (h : m ⊨ P ∗ F) (h' : m' ⊨ P ∗ F') : ∃ hp : Heap, P.holds hp ∧ hp.KMatches m ∧ hp.KMatches m' := by
  obtain ⟨_, ⟨h1, h2, -, rfl, ha, -⟩, hm⟩ := h
  obtain ⟨_, ⟨k1, k2, -, rfl, hb, -⟩, hm'⟩ := h'
  exact ⟨h1, ha, Heap.KMatches.union_left hm, by rw [hP _ _ ha hb]; exact Heap.KMatches.union_left hm'⟩

theorem agree_word64 {a w x : BitVec 64} (h : m ⊨ (a ↦₆₄ w) ∗ F) (h' : m' ⊨ (a ↦₆₄ w) ∗ F') (hx : InRegion a 8 x) : m'[x]? = m[x]? := by
  rw [pointsTo64_eq_pointsToBytes] at h h'
  exact agree_bytes h h' hx

theorem agree_word32 {a x : BitVec 64} {w : BitVec 32} (h : m ⊨ (a ↦₃₂ w) ∗ F) (h' : m' ⊨ (a ↦₃₂ w) ∗ F') (hx : InRegion a 4 x) : m'[x]? = m[x]? := by
  rw [pointsTo32_eq_pointsToBytes] at h h'
  exact agree_bytes h h' hx

/-! ## The units below the end of the reading -/

/-- The library's words and the store's are the same assertion. -/
theorem words32_eq (a : BitVec 64) : ∀ vs : List (BitVec 32), X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs
  | [] => rfl
  | v :: vs => congrArg (fun P => (a ↦₃₂ v) ∗ P) (words32_eq (a + 4#64) vs)

/-- Two lists of units that agree below `top` are the same bytes there. -/
theorem agree_units {B x : BitVec 64} {us us' : List (BitVec 32)} {top : Nat} (h : m ⊨ (X86WP.Heap.pointsToWords32 B us) ∗ F) (h' : m' ⊨ (X86WP.Heap.pointsToWords32 B us') ∗ F') (hl : us'.length = us.length)
    (ht : top ≤ us.length) (h32 : us.length ≤ 2 ^ 32) (he : ∀ j, j < top → us'.getD j 0 = us.getD j 0) (hx : InRegion B (4 * top) x) : m'[x]? = m[x]? := by
  have hx' : (x - B).toNat < 4 * top := hx
  generalize hj : (x - B).toNat / 4 = j
  have hjt : j < top := by omega
  have h1 := h
  have h2 := h'
  rw [words32_eq, words32_cell B us j (by omega), sepConj_assoc] at h1
  rw [words32_eq, words32_cell B us' j (by omega), sepConj_assoc, show us'.getD j 0#32 = us.getD j 0#32 from he j hjt] at h2
  refine agree_word32 h1 h2 ?_
  show (x - (B + BitVec.ofNat 64 (4 * j))).toNat < 4
  have e : (x - (B + BitVec.ofNat 64 (4 * j))).toNat = (x - B).toNat - 4 * j := by
    have e0 : ∀ c : BitVec 64, x - (B + c) = x - B - c := fun c => by bv_omega
    rw [e0, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e]; omega

/-! ## The areas -/

/-- One of the areas, and the others. -/
theorem zeroWords_one {S : BitVec 64} : ∀ {l : List (Nat × Nat)} {q : Nat × Nat}, q ∈ l → zeroWords S l ⊢ ((S + BitVec.ofNat 64 q.1) ↦₆₄* List.replicate (q.2 / 8) 0#64) ∗ anyHeap
  | [], _, hq => absurd hq List.not_mem_nil
  | (o, n) :: l, q, hq => by
    show ((S + BitVec.ofNat 64 o) ↦₆₄* List.replicate (n / 8) 0#64) ∗ zeroWords S l ⊢ _
    rcases List.mem_cons.mp hq with rfl | hq
    · exact sepConj_mono_right (entails_anyHeap _)
    · refine entails_trans (sepConj_mono (entails_anyHeap _) (zeroWords_one hq)) ?_
      refine entails_trans (Entails.of_eq (by ac_rfl : _ = ((S + BitVec.ofNat 64 q.1) ↦₆₄* List.replicate (q.2 / 8) 0#64) ∗ (anyHeap ∗ anyHeap))) ?_
      exact sepConj_mono_right (entails_anyHeap _)

/-- An area that is zero in both memories. -/
theorem agree_area {S x : BitVec 64} {l : List (Nat × Nat)} (h8 : ∀ q ∈ l, q.2 % 8 = 0) {q : Nat × Nat} (hq : q ∈ l) (h : m ⊨ ((S + BitVec.ofNat 64 q.1) ↦₆₄* List.replicate (q.2 / 8) 0#64) ∗ F)
    (h' : m' ⊨ zeroWords S l ∗ F') (hx : InRegion (S + BitVec.ofNat 64 q.1) q.2 x) : m'[x]? = m[x]? := by
  have h2 := Satisfies.mono (sepConj_mono_left (zeroWords_one hq)) h'
  rw [sepConj_assoc] at h2
  refine agree_words64 h h2 ?_
  have := h8 q hq
  rw [List.length_replicate, show 8 * (q.2 / 8) = q.2 by omega]; exact hx

/-! ## The state block -/

/-- The four words of the tables' counts. -/
def CountW (S : BitVec 64) (img : StoreImg2) (g : GenImg) : SepProp :=
  ((S + 152#64) ↦₆₄ BitVec.ofNat 64 (img.tapp.limit - img.tapp.count)) ∗ ((S + 216#64) ↦₆₄ BitVec.ofNat 64 (img.tlam.limit - img.tlam.count)) ∗
    ((S + 280#64) ↦₆₄ BitVec.ofNat 64 (img.tpi.limit - img.tpi.count)) ∗ ((S + 344#64) ↦₆₄ BitVec.ofNat 64 g.count)

/-- The other words that the routine and its callees read. -/
def FixW (S B : BitVec 64) (img : StoreImg2) (g : GenImg) (tb p0 s0 ib im : BitVec 64) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
  ((S + 128#64) ↦₆₄ img.tapp.base) ∗ ((S + 136#64) ↦₆₄ BitVec.ofNat 64 ((img.tapp.n - 1) * 4)) ∗ ((S + 144#64) ↦₆₄ BitVec.ofNat 64 img.tapp.near) ∗
  ((S + 160#64) ↦₆₄ BitVec.ofNat 64 img.tapp.limit) ∗
  ((S + 2304#64) ↦₆₄ BitVec.ofNat 64 (img.tapp.n - 1)) ∗ ((S + 2320#64) ↦₆₄ BitVec.ofNat 64 img.tapp.limit) ∗ ((S + 2360#64) ↦₃₂ 0xF000#32) ∗
  ((S + 192#64) ↦₆₄ img.tlam.base) ∗ ((S + 200#64) ↦₆₄ BitVec.ofNat 64 ((img.tlam.n - 1) * 4)) ∗ ((S + 208#64) ↦₆₄ BitVec.ofNat 64 img.tlam.near) ∗
  ((S + 224#64) ↦₆₄ BitVec.ofNat 64 img.tlam.limit) ∗
  ((S + 2328#64) ↦₆₄ BitVec.ofNat 64 (img.tlam.n - 1)) ∗ ((S + 2336#64) ↦₆₄ BitVec.ofNat 64 img.tlam.n) ∗
  ((S + 256#64) ↦₆₄ img.tpi.base) ∗ ((S + 264#64) ↦₆₄ BitVec.ofNat 64 ((img.tpi.n - 1) * 4)) ∗ ((S + 272#64) ↦₆₄ BitVec.ofNat 64 img.tpi.near) ∗
  ((S + 288#64) ↦₆₄ BitVec.ofNat 64 img.tpi.limit) ∗
  ((S + 2344#64) ↦₆₄ BitVec.ofNat 64 (img.tpi.n - 1)) ∗ ((S + 2352#64) ↦₆₄ BitVec.ofNat 64 img.tpi.n) ∗
  ((S + 320#64) ↦₆₄ g.base) ∗ ((S + 328#64) ↦₆₄ BitVec.ofNat 64 ((g.n - 1) * 8)) ∗ ((S + 336#64) ↦₆₄ BitVec.ofNat 64 (61 - g.lg)) ∗
  ((S + 352#64) ↦₆₄ BitVec.ofNat 64 g.limit) ∗ ((S + 3704#64) ↦₆₄ BitVec.ofNat 64 (61 - g.flg)) ∗
  ((S + 2104#64) ↦₆₄ p0) ∗ ((S + 2048#64) ↦₆₄ s0) ∗ ((S + 384#64) ↦₆₄ tb) ∗ ((S + 2144#64) ↦₆₄ B) ∗ ((S + 920#64) ↦₆₄ ib) ∗ ((S + 640#64) ↦₆₄ im)

theorem stateW_split (S B : BitVec 64) (img : StoreImg2) (g : GenImg) (tb p0 s0 ib im : BitVec 64) :
    StateW S B img g tb p0 s0 ib im = CountW S img g ∗ FixW S B img g tb p0 s0 ib im := by
  unfold StateW StoreWords GenWords CountW FixW
  ac_rfl

theorem single_fixW (S B : BitVec 64) (img : StoreImg2) (g : GenImg) (tb p0 s0 ib im : BitVec 64) : Single (FixW S B img g tb p0 s0 ib im) := by
  unfold FixW
  repeat' first
    | exact single_word64 _ _
    | exact single_word32 _ _
    | apply single_sepConj

/-- **The words but for the counts are the same** for images with the same places, sizes and limits. -/
theorem fixW_same {S B : BitVec 64} {img img' : StoreImg2} {g g' : GenImg} {tb p0 s0 ib im : BitVec 64} (ht : img'.top = img.top) (hl : img'.limit = img.limit) (h1 : SameHot img.tapp img'.tapp)
    (h2 : SameHot img.tlam img'.tlam) (h3 : SameHot img.tpi img'.tpi) (h4 : SameGen g g') : FixW S B img' g' tb p0 s0 ib im = FixW S B img g tb p0 s0 ib im := by
  unfold FixW HotImg.n GenImg.n
  rw [ht, hl, h1.base, h1.lg, h1.limit, h1.near, h2.base, h2.lg, h2.limit, h2.near, h3.base, h3.lg, h3.limit, h3.near, h4.base, h4.lg, h4.limit, h4.flg]

/-- The counts own four words. -/
theorem countW_own {S x : BitVec 64} {img : StoreImg2} {g : GenImg} {h : Heap} (hh : (CountW S img g).holds h) (h1 : ¬ InRegion (S + 152#64) 8 x) (h2 : ¬ InRegion (S + 216#64) 8 x)
    (h3 : ¬ InRegion (S + 280#64) 8 x) (h4 : ¬ InRegion (S + 344#64) 8 x) : h.phys x = none := by
  have ho := owns_sepConj (owns_word64 (S + 152#64) (BitVec.ofNat 64 (img.tapp.limit - img.tapp.count))) (owns_sepConj (owns_word64 (S + 216#64) (BitVec.ofNat 64 (img.tlam.limit - img.tlam.count)))
    (owns_sepConj (owns_word64 (S + 280#64) (BitVec.ofNat 64 (img.tpi.limit - img.tpi.count))) (owns_word64 (S + 344#64) (BitVec.ofNat 64 g.count))))
  refine Classical.byContradiction fun hn => ?_
  rcases ((ho h hh).1 x).mpr hn with h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h

/-- **The state block but for the counts**: the bytes of the copy's words. -/
theorem agree_block {S B x : BitVec 64} {ws : List (BitVec 64)} {img img' : StoreImg2} {g g' : GenImg} {tb p0 s0 ib im : BitVec 64} {Rst : SepProp} (hlen : ws.length = 512) (hR : Single Rst)
    (hw : (S ↦₆₄* ws) ⊢ StateW S B img g tb p0 s0 ib im ∗ Rst) (he : FixW S B img' g' tb p0 s0 ib im = FixW S B img g tb p0 s0 ib im) (h : m ⊨ (S ↦₆₄* ws) ∗ F)
    (h' : m' ⊨ (StateW S B img' g' tb p0 s0 ib im ∗ Rst) ∗ F') (hx : InRegion S 4096 x) (h1 : ¬ InRegion (S + 152#64) 8 x) (h2 : ¬ InRegion (S + 216#64) 8 x) (h3 : ¬ InRegion (S + 280#64) 8 x)
    (h4 : ¬ InRegion (S + 344#64) 8 x) : m'[x]? = m[x]? := by
  obtain ⟨_, ⟨a, b, -, rfl, ha, -⟩, hm⟩ := h
  have hown : a.phys x ≠ none := ((owns_words64 _ _ a ha).1 x).mp (by rw [hlen]; exact hx)
  have hs := hw a ha
  rw [stateW_split, sepConj_assoc] at hs
  obtain ⟨c, f, hd, rfl, hc, hf⟩ := hs
  rw [stateW_split, he] at h'
  have h2' : m' ⊨ (FixW S B img g tb p0 s0 ib im ∗ Rst) ∗ (CountW S img' g' ∗ F') := Satisfies.mono (Entails.of_eq (by ac_rfl)) h'
  obtain ⟨_, ⟨k, l, -, rfl, hk, -⟩, hm'⟩ := h2'
  have hkf : k = f := single_sepConj (single_fixW _ _ _ _ _ _ _ _ _) hR _ _ hk hf
  subst hkf
  have hcn := countW_own hc h1 h2 h3 h4
  have hkx : k.phys x ≠ none := by
    intro hn
    exact hown (show (c.phys x).or (k.phys x) = none by rw [hcn, hn]; rfl)
  exact agree_heap (Heap.KMatches.union_right hd (Heap.KMatches.union_left hm)) (Heap.KMatches.union_left hm') hkx

/-! ## The stretches of `keptParts` -/

/-- A stretch of the state block without the counts meets no count. -/
theorem blockPart_apart {S x : BitVec 64} (hS : S.toNat + 4096 ≤ 2 ^ 64) {q : Nat × Nat} (hq : q ∈ blockParts) (hx : InRegion (S + BitVec.ofNat 64 q.1) q.2 x) :
    InRegion S 4096 x ∧ ¬ InRegion (S + 152#64) 8 x ∧ ¬ InRegion (S + 216#64) 8 x ∧ ¬ InRegion (S + 280#64) 8 x ∧ ¬ InRegion (S + 344#64) 8 x := by
  have off : ∀ o n : Nat, o + n ≤ 4096 → (InRegion (S + BitVec.ofNat 64 o) n x ↔ S.toNat + o ≤ x.toNat ∧ x.toNat < S.toNat + o + n) := fun o n h => inRegion_off (by omega) x
  have h0 := off 0 4096 (by decide)
  rw [show S + BitVec.ofNat 64 0 = S from BitVec.add_zero S] at h0
  have h1 := off 152 8 (by decide)
  have h2 := off 216 8 (by decide)
  have h3 := off 280 8 (by decide)
  have h4 := off 344 8 (by decide)
  rw [h0, h1, h2, h3, h4]
  unfold blockParts at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · have h5 := (off 0 152 (by decide)).mp hx; omega
  · have h5 := (off 160 56 (by decide)).mp hx; omega
  · have h5 := (off 224 56 (by decide)).mp hx; omega
  · have h5 := (off 288 56 (by decide)).mp hx; omega
  · have h5 := (off 352 3744 (by decide)).mp hx; omega

/-- Where a byte may not differ: it is untouched, or in the state block without the counts, in a zero area, in the memo, or in the arena below the end of the reading. -/
theorem not_outside1_cases {p : Places} {x : BitVec 64} (h : ¬ Outside1 p x.toNat) :
    Untouched p x ∨ (∃ q ∈ blockParts, InRegion (p.S + BitVec.ofNat 64 q.1) q.2 x) ∨
      (∃ q ∈ restartAreas.filter (fun q => q.1 ≠ bvarOff), InRegion (p.S + BitVec.ofNat 64 q.1) q.2 x) ∨ InRegion p.ib p.n x ∨ InRegion p.B (4 * p.top) x := by
  rw [outside1_iff] at h
  by_cases hr : InRegion p.W p.L x
  · have h' : ∃ q ∈ keptParts p, InRegion q.1 q.2 x := Classical.byContradiction fun hn => h ⟨hr, fun q hq hx => hn ⟨q, hq, hx⟩⟩
    obtain ⟨q, hq, hx⟩ := h'
    unfold keptParts at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      rcases List.mem_append.mp hr with hr | hr
      · exact Or.inr (Or.inl ⟨r, hr, hx⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨r, hr, hx⟩))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inr ⟨_, List.mem_cons_self, hx⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
      · exact Or.inl (Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hx⟩)
      · exact Or.inl (Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hx⟩)
      · exact Or.inl (Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hx⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
  · exact Or.inl (Or.inl hr)

/-! ## The theorems -/

theorem pull_cell (A B C D E : SepProp) : A ∗ (B ∗ (C ∗ (D ∗ E))) = D ∗ (A ∗ B ∗ C ∗ E) := by ac_rfl

theorem pull_rest (A B C D E : SepProp) : A ∗ (B ∗ (C ∗ (D ∗ E))) = E ∗ (A ∗ B ∗ C ∗ D) := by ac_rfl

variable [XHost]

/-- **At `cl_again__go` the memory is the first start's**, but where it may differ. -/
theorem atGo_same : AtGoSame := by
  intro x p m0 mg hF ra s st hargs h hg hk hgo
  obtain ⟨-, -, -, -, -, hm1⟩ := hgo
  generalize st.data.dmem = m1 at hk hm1 ⊢
  obtain ⟨-, -, hlen, -, -, hw, -, hS, -, -, hn64, -, -, -, himg, -, -, htl, hus, -, -, -, -, -, -, -, -, -⟩ := hargs
  have hkeys : SameKeys m0 m1 := fun a => (hk a).trans (h.keys a)
  refine ⟨hkeys, fun a ha => ?_⟩
  obtain ⟨_, ⟨k1, k2, hd, rfl, ⟨img', g', bv, hp⟩, hq⟩, hm⟩ := hm1
  replace hp : (⌜_⌝ ∗ _).holds k1 := hp
  rw [pure_sepConj] at hp
  obtain ⟨⟨-, hgr, -, s1, s2, s3, s4, etop, elim, -⟩, hp⟩ := hp
  have H : m1 ⊨ ((StateW x.S x.B img' g' x.tb x.p0 x.s0 x.ib x.im ∗ x.Rst) ∗ ((x.S + 57737216#64) ↦₆₄* x.ws) ∗ zeroWords x.S (restartAreas.filter fun p => p.1 ≠ bvarOff) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 x.tb bv) ∗ (x.ib ↦₆₄* List.replicate (x.n / 8) 0#64) ∗ StoreArrays x.B img' ∗ (g'.base ↦₆₄* g'.slots)) ∗
      (Flag x.S 0#64 ∗ (memRegion (x.top - 40#64) 40 ∗ ((x.w.ersp ↦₆₄ ra) ∗ exactly hF))) := ⟨_, ⟨k1, k2, hd, rfl, hp, hq⟩, hm⟩
  rcases not_outside1_cases ha with hu | ⟨q, hq', hx⟩ | ⟨q, hq', hx⟩ | hx | hx
  ·
    by_cases hmem : a ∈ mg
    · rw [← h.kept a hu]
      rcases h.frame a hu hmem with hx | hx
      · exact agree_word64 (Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (x.w.ersp ↦₆₄ ra) ∗ (x.mem ∗ exactly hF))) hg)
          (Satisfies.mono (Entails.of_eq (pull_cell _ _ _ _ _)) H) hx
      · obtain ⟨hp1, e1, e2, e3⟩ := single_two (single_exactly hF) (Satisfies.mono (Entails.of_eq (by ac_rfl : _ = exactly hF ∗ (x.mem ∗ (x.w.ersp ↦₆₄ ra)))) hg)
          (Satisfies.mono (Entails.of_eq (pull_rest _ _ _ _ _)) H)
        cases e1
        exact agree_heap e2 e3 hx
    · have h1 : a ∉ m1 := fun h1 => hmem ((hk a).mp h1)
      have h0 : a ∉ m0 := fun h0 => hmem ((h.keys a).mpr h0)
      rw [Std.ExtHashMap.getElem?_eq_none h1, Std.ExtHashMap.getElem?_eq_none h0]
  ·
    rw [h.S] at hx
    obtain ⟨c0, c1, c2, c3, c4⟩ := blockPart_apart (by omega) hq' hx
    exact agree_block hlen h.rst hw (fixW_same etop elim s1 s2 s3 s4) h.block (Satisfies.mono (Entails.of_eq (sepConj_assoc _ _ _)) H) c0 c1 c2 c3 c4
  ·
    rw [h.S] at hx
    have h8 : ∀ q ∈ restartAreas.filter (fun q => q.1 ≠ bvarOff), q.2 % 8 = 0 := by decide
    exact agree_area h8 hq' (h.areas q hq') (Satisfies.mono (Entails.of_eq (by ac_rfl : _ = zeroWords x.S (restartAreas.filter fun p => p.1 ≠ bvarOff) ∗
      (((StateW x.S x.B img' g' x.tb x.p0 x.s0 x.ib x.im ∗ x.Rst) ∗ ((x.S + 57737216#64) ↦₆₄* x.ws) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 x.tb bv) ∗ (x.ib ↦₆₄* List.replicate (x.n / 8) 0#64) ∗ StoreArrays x.B img' ∗ (g'.base ↦₆₄* g'.slots)) ∗
      (Flag x.S 0#64 ∗ (memRegion (x.top - 40#64) 40 ∗ ((x.w.ersp ↦₆₄ ra) ∗ exactly hF)))))) H) hx
  ·
    rw [h.ib, h.n] at hx
    refine agree_words64 h.memo (Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (x.ib ↦₆₄* List.replicate (x.n / 8) 0#64) ∗
      (((StateW x.S x.B img' g' x.tb x.p0 x.s0 x.ib x.im ∗ x.Rst) ∗ ((x.S + 57737216#64) ↦₆₄* x.ws) ∗ zeroWords x.S (restartAreas.filter fun p => p.1 ≠ bvarOff) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 x.tb bv) ∗ StoreArrays x.B img' ∗ (g'.base ↦₆₄* g'.slots)) ∗
      (Flag x.S 0#64 ∗ (memRegion (x.top - 40#64) 40 ∗ ((x.w.ersp ↦₆₄ ra) ∗ exactly hF)))))) H) ?_
    rw [List.length_replicate, show 8 * (x.n / 8) = x.n by omega]; exact hx
  ·
    rw [h.B, h.top] at hx
    unfold StoreArrays at H
    exact agree_units h.units (Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (X86WP.Heap.pointsToWords32 x.B img'.us) ∗
      (((StateW x.S x.B img' g' x.tb x.p0 x.s0 x.ib x.im ∗ x.Rst) ∗ ((x.S + 57737216#64) ↦₆₄* x.ws) ∗ zeroWords x.S (restartAreas.filter fun p => p.1 ≠ bvarOff) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 x.tb bv) ∗ (x.ib ↦₆₄* List.replicate (x.n / 8) 0#64) ∗ ((ConLecheX86.Prove.Store.pointsToWords32 img'.tapp.base img'.tapp.slots) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 img'.tlam.base img'.tlam.slots) ∗ (ConLecheX86.Prove.Store.pointsToWords32 img'.tpi.base img'.tpi.slots)) ∗ (g'.base ↦₆₄* g'.slots)) ∗
      (Flag x.S 0#64 ∗ (memRegion (x.top - 40#64) 40 ∗ ((x.w.ersp ↦₆₄ ra) ∗ exactly hF)))))) H) hgr.len htl hus (fun j hj => hgr.old j (by rw [himg.1.top]; exact hj)) hx

end ConLecheX86.F2.Again
