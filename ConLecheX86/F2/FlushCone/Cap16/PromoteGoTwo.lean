import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTwoModel
import ConLecheX86.F2.FlushCone.Cap16.ScratchCarry
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoEntry2
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoMakers
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.GoTwoArms
open_if_ns ConLecheX86.Prove.Cap16 ConLecheX86.Prove

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable
open ConLecheX86.F2.Prove.Cap16.GoEntry (len_limit arena_join joinAcc StoreRest cells_join)

local macro "hom" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-! ## Small facts -/

theorem node_shape5 {nd : Node} (h : tagOf nd = 5) : ∃ f a, nd = .e (.app f a) := by
  cases nd <;> rename_i v <;> (try cases v) <;> simp_all [tagOf]

/-- A 32-bit unit zero-extended: the value of a `movl` of a handle unit. -/
theorem ofNat32_64 {p : Nat} (hp : p < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 p) = BitVec.ofNat 64 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

theorem node_shape6 {nd : Node} (h : tagOf nd = 6) : ∃ f a, nd = .e (.lam f a) := by
  cases nd <;> rename_i v <;> (try cases v) <;> simp_all [tagOf]

theorem node_shape7 {nd : Node} (h : tagOf nd = 7) : ∃ f a, nd = .e (.forallE f a) := by
  cases nd <;> rename_i v <;> (try cases v) <;> simp_all [tagOf]

theorem node_shape18 {nd : Node} (h : tagOf nd = 18) : ∃ f a, nd = .l (.max f a) := by
  cases nd <;> rename_i v <;> (try cases v) <;> simp_all [tagOf]

theorem node_shape19 {nd : Node} (h : tagOf nd = 19) : ∃ f a, nd = .l (.imax f a) := by
  cases nd <;> rename_i v <;> (try cases v) <;> simp_all [tagOf]

/-- A node lies inside `[2, top)`, in units (`WF2.span`). -/
theorem span_of_node {st : Store} (hwf : st.WF2) {h : Handle} {v : Node} (hn : st.node? h = some v) :
    2 ≤ h ∧ h + v.units ≤ st.top := by
  unfold Store.node? at hn
  obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.mp hn
  exact hwf.span h ent he

/-- A handle whose level decodes is a node. -/
theorem node_of_decodeL {st : Store} {u : Handle} (h : (st.decodeL u).isSome) : (st.node? u).isSome := by
  cases hn : st.nodes[u]? with
  | none => rw [ConLecheX86.Link.decodeL_none hn] at h; simp at h
  | some ent => unfold Store.node?; rw [hn]; rfl

/-- A handle whose expression decodes is a node. -/
theorem node_of_decodeE {st : Store} {u : Handle} (h : (st.decodeE u).isSome) : (st.node? u).isSome := by
  cases hn : st.nodes[u]? with
  | none => rw [ConLecheX86.Link.decodeE_none hn] at h; simp at h
  | some ent => unfold Store.node?; rw [hn]; rfl

theorem opt2_isSome_iff {α β γ : Type} (f : α → β → γ) (a : Option α) (b : Option β) :
    (ConLecheX86.Model.opt2 f a b).isSome ↔ a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp [ConLecheX86.Model.opt2]

theorem opt3_isSome_iff {α β γ δ : Type} (f : α → β → γ → δ) (a : Option α) (b : Option β) (c : Option γ) :
    (ConLecheX86.Model.opt3 f a b c).isSome ↔ a.isSome ∧ b.isSome ∧ c.isSome := by
  cases a <;> cases b <;> cases c <;> simp [ConLecheX86.Model.opt3]

/-- The top 8 bytes of a stack area below `r`, and the area below them. -/
theorem area_top1 (lo r : BitVec 64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]

theorem sub16_8 (r : BitVec 64) : r - 16#64 - 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub8_8 (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub16_8' (r : BitVec 64) : r - 16#64 - 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- A points-to cell of 8 bytes, given up as a region. -/
theorem pts_region {P Q : SepProp} {a v : BitVec 64} (h : P ⊢ (a ↦₆₄ v) ∗ Q) : P ⊢ memRegion a 8 ∗ Q :=
  Entails.trans h (sepConj_mono_left (pointsTo64_memRegion a v))

theorem node_shape8 {nd : Node} (h : tagOf nd = 8) : ∃ f a b, nd = .e (.letE f a b) := by
  cases nd <;> rename_i v <;> (try cases v) <;> simp_all [tagOf]

theorem sub24_8' (r : BitVec 64) : r - 24#64 - 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub32_8' (r : BitVec 64) : r - 32#64 - 8#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem sub32_8 (r : BitVec 64) : r - 32#64 - 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- A promoted handle is a 32-bit word. -/
theorem promoted_lt32 {src st st' : Store} {sb h h' : Handle} (hp : Promoted src st st' sb h h') :
    h' < 2 ^ 32 :=
  Nat.lt_of_lt_of_le hp.live (Nat.le_trans hp.wf.top_le hp.wf.cap_le)

/-- The name-word clause of goC's post, written once: every name node of `st` that `st0` does not have has a
zero declaration word in `img` (place's `nw`, unit `h + 4`). -/
def NwZero (st0 st : Store) (img : StoreImg2) : Prop :=
  ∀ (h : Handle) (v : NodeN), st.node? h = some (.n v) → st0.node? h = none →
    ConLecheX86.F2.Prove.Env.nw img.us h = 0

/-- A 64-bit word whose two units lie below the old top is kept by `Grow2`. -/
theorem u64At_old {img1 img2 : StoreImg2} (hgr : Grow2 img1 img2) {j : Nat} (hj : j + 1 < img1.top) :
    u64At img2.us j = u64At img1.us j := by
  unfold u64At
  rw [hgr.old (j + 1) hj, hgr.old j (by lia)]

/-- The kinds `CacheZero2`'s first half names are not 12 bytes: `2 * words` units, at least 6. -/
theorem units_cz {v : Node}
    (hv : (∃ e, v = .e e ∧ (Node.e e).small = false) ∨ (∃ l, v = .l l) ∨ (∃ n, v = .n n)) :
    6 ≤ v.units := by
  have hw : v.small = false ∧ 3 ≤ v.words := by
    rcases hv with ⟨e, rfl, hs⟩ | ⟨l, rfl⟩ | ⟨n, rfl⟩
    · refine ⟨hs, ?_⟩
      cases e <;> first
        | (simp [Node.small] at hs; done)
        | (simp [Node.words]; done)
        | exact Nat.le_refl 3
        | exact Nat.le_succ 3
        | (unfold Node.words; split <;> lia)
        | (simp only [Node.words]; split <;> lia)
        | (simp [Node.words]; split <;> lia)
        | (simp [Node.words]; lia)
    · refine ⟨rfl, ?_⟩
      cases l <;> first | (simp [Node.words]; done) | exact Nat.le_refl 3
    · refine ⟨rfl, ?_⟩
      cases n <;> first | (simp [Node.words]; done) | exact Nat.le_refl 3 | exact Nat.le_succ 3
  unfold Node.units
  rw [hw.1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  lia

/-- A constant takes 8 units at least (four words). -/
theorem units_const {v : Node} (hv : ∃ n us, v = .e (.const n us)) : 8 ≤ v.units := by
  obtain ⟨_, _, rfl⟩ := hv
  simp [Node.units, Node.small, Node.words]

/-- A name node takes 6 units at least. -/
theorem units_n (v : NodeN) : 6 ≤ (Node.n v).units := units_cz (Or.inr (Or.inr ⟨v, rfl⟩))

/-- An old name node keeps its declaration word: it lies below the old top, where `Grow2.old` keeps the units. -/
theorem nw_old {st1 : Store} {img1 img2 : StoreImg2} (hwf1 : st1.WF2) (hok1 : StoreImgOK2 st1 img1)
    (hgr : Grow2 img1 img2) {h : Handle} {v : NodeN} (hn : st1.node? h = some (.n v))
    (hw : ConLecheX86.F2.Prove.Env.nw img1.us h = 0) : ConLecheX86.F2.Prove.Env.nw img2.us h = 0 := by
  have hsp : h + (Node.n v).units ≤ st1.top := (span_of_node hwf1 hn).2
  have h6 := units_n v
  have hlt : h + 4 + 1 < img1.top := by rw [hok1.top]; hom
  unfold ConLecheX86.F2.Prove.Env.nw at hw ⊢
  rw [u64At_old hgr hlt]
  exact hw

/-- **A maker keeps the name-word clause**: an old name node keeps its word, and a new one is the maker's own
node, whose word the maker's `Fresh02 _ _ _ 2` zeroes. -/
theorem nwZero_intern {st0 st1 st2 : Store} {img1 img2 : StoreImg2} {v' : Node} {h' : Handle}
    (hi : st1.intern2 v' = some (h', st2)) (hwf1 : st1.WF2) (hok1 : StoreImgOK2 st1 img1) (hgr : Grow2 img1 img2)
    (hfresh : ∀ v, v' = .n v → Fresh02 img1 img2 h' 2) (h1 : NwZero st0 st1 img1) : NwZero st0 st2 img2 := by
  intro h v hn2 hn0
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact nw_old hwf1 hok1 hgr hn2 (h1 h v hn2 hn0)
  · rw [ConLecheX86.Link.addNode2_node?] at hn2
    split at hn2
    · rename_i heq
      subst heq
      have hv : v' = .n v := Option.some.inj hn2
      have hf := hfresh v hv (by rw [hok1.top]; exact top_le_place st1.top v')
      unfold ConLecheX86.F2.Prove.Env.nw
      rw [hf]
      first | rfl | decide | simp [ConLecheX86.Prove.Store.fld]
    · exact nw_old hwf1 hok1 hgr hn2 (h1 h v hn2 hn0)

/-- **An old node keeps its cache words**: they lie below the old top, where `Grow2` keeps the units. -/
theorem cz_old {st1 : Store} {img1 img2 : StoreImg2} {P : Nat} (hwf1 : st1.WF2) (hok1 : StoreImgOK2 st1 img1)
    (hgr : Grow2 img1 img2) (h1 : ConLecheX86.F2.Flush.Promote.CacheZero2 st1 img1.us P) :
    ConLecheX86.F2.Flush.Promote.CacheZero2 st1 img2.us P := by
  intro h hP htop
  obtain ⟨c2, c3⟩ := h1 h hP htop
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨v, hn, hv⟩ : ∃ v, st1.node? h = some v ∧
        ((∃ e, v = .e e ∧ (Node.e e).small = false) ∨ (∃ l, v = .l l) ∨ (∃ n, v = .n n)) := by
      rcases hk with ⟨e, he, hs⟩ | ⟨l, hl⟩ | ⟨n, hn⟩
      · exact ⟨_, he, Or.inl ⟨e, rfl, hs⟩⟩
      · exact ⟨_, hl, Or.inr (Or.inl ⟨l, rfl⟩)⟩
      · exact ⟨_, hn, Or.inr (Or.inr ⟨n, rfl⟩)⟩
    have hsp : h + v.units ≤ st1.top := (span_of_node hwf1 hn).2
    have h6 := units_cz hv
    have hlt : h + 4 + 1 < img1.top := by rw [hok1.top]; hom
    rw [u64At_old hgr hlt]
    exact c2 hk
  · obtain ⟨n, us, hn⟩ := hk
    have hsp : h + (Node.e (.const n us)).units ≤ st1.top := (span_of_node hwf1 hn).2
    have h8 : 8 ≤ (Node.e (.const n us)).units := units_const ⟨n, us, rfl⟩
    have hlt : h + 6 + 1 < img1.top := by rw [hok1.top]; hom
    rw [u64At_old hgr hlt]
    exact c3 ⟨n, us, hn⟩

/-- **A maker keeps the cache clause**: an old node keeps its words (`cz_old`), and the maker's own node is
zeroed by the maker's `Fresh02` facts (its `fw` list), or is a 12-byte node, of which nothing is asked. -/
theorem cz_intern {st1 st2 : Store} {img1 img2 : StoreImg2} {v' : Node} {h' : Handle} {P : Nat}
    (hi : st1.intern2 v' = some (h', st2)) (hwf1 : st1.WF2) (hok1 : StoreImgOK2 st1 img1) (hgr : Grow2 img1 img2)
    (hfr2 : ((∃ e, v' = .e e ∧ (Node.e e).small = false) ∨ (∃ l, v' = .l l) ∨ (∃ v, v' = .n v)) →
      Fresh02 img1 img2 h' 2)
    (hfr3 : (∃ n us, v' = .e (.const n us)) → Fresh02 img1 img2 h' 3)
    (h1 : ConLecheX86.F2.Flush.Promote.CacheZero2 st1 img1.us P) :
    ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us P := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, hst⟩
  · exact cz_old hwf1 hok1 hgr h1
  · intro h hPh htop
    have hn2 : st2.node? h = if placeU st1.top v' = h then some v' else st1.node? h := by
      rw [hst]; exact ConLecheX86.Link.addNode2_node? _ _ _
    have hpl : img1.top ≤ placeU st1.top v' := by rw [hok1.top]; exact top_le_place st1.top v'
    by_cases heq : placeU st1.top v' = h
    · rw [if_pos heq] at hn2
      subst heq
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · have hv : (∃ e, v' = .e e ∧ (Node.e e).small = false) ∨ (∃ l, v' = .l l) ∨ (∃ v, v' = .n v) := by
          rcases hk with ⟨e, he, hs⟩ | ⟨l, hl⟩ | ⟨u, hu⟩
          · exact Or.inl ⟨e, Option.some.inj (hn2.symm.trans he), hs⟩
          · exact Or.inr (Or.inl ⟨l, Option.some.inj (hn2.symm.trans hl)⟩)
          · exact Or.inr (Or.inr ⟨u, Option.some.inj (hn2.symm.trans hu)⟩)
        exact hfr2 hv hpl
      · obtain ⟨n, us, he⟩ := hk
        exact hfr3 ⟨n, us, Option.some.inj (hn2.symm.trans he)⟩ hpl
    · rw [if_neg heq] at hn2
      have hlt : ∀ v, st1.node? h = some v → h < st1.top := fun v hv => by
        have h1' : h + v.units ≤ st1.top := (span_of_node hwf1 hv).2
        have h2' : 0 < v.units := Node.units_pos v
        hom
      have c := cz_old hwf1 hok1 hgr h1
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · rw [hn2] at hk
        obtain ⟨v, hv⟩ : ∃ v, st1.node? h = some v := by
          rcases hk with ⟨_, hv, -⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ <;> exact ⟨_, hv⟩
        exact (c h hPh (hlt v hv)).1 hk
      · rw [hn2] at hk
        obtain ⟨n, us, hv⟩ := hk
        exact (c h hPh (hlt _ hv)).2 ⟨n, us, hv⟩

/-- **The cache clause across a kid**: below the first call's top a node of `st2` is `st1`'s (the kid's
`KeepsBelowTop`), whose units `Grow2` keeps; at or above it the second call's clause speaks. -/
theorem cz_kid {st1 st2 : Store} {img1 img2 : StoreImg2} {P : Nat}
    (c1 : ConLecheX86.F2.Flush.Promote.CacheZero2 st1 img1.us P)
    (c2 : ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us st1.top)
    (hwf1 : st1.WF2) (hok1 : StoreImgOK2 st1 img1) (hgr : Grow2 img1 img2)
    (hwf2 : st2.WF2) (hK : ConLecheX86.F2.Prove.Cap16.GoTwo.KeepsBelowTop st1 st2) :
    ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us P := by
  intro h hPh htop
  by_cases hle : st1.top ≤ h
  · exact c2 h hle htop
  · have hlt : h < st1.top := Nat.lt_of_not_le hle
    have c := cz_old hwf1 hok1 hgr c1 h hPh hlt
    have hsame : ∀ v, st2.node? h = some v → st1.node? h = some v := fun v hv => by
      have h1' := (span_of_node hwf2 hv).1
      have e := hK h (by hom) hlt
      unfold Store.node? at hv ⊢
      rw [← e]
      exact hv
    refine ⟨fun hk => c.1 ?_, fun hk => c.2 ?_⟩
    · rcases hk with ⟨e, he, hs⟩ | ⟨l, hl⟩ | ⟨u, hu⟩
      · exact Or.inl ⟨e, hsame _ he, hs⟩
      · exact Or.inr (Or.inl ⟨l, hsame _ hl⟩)
      · exact Or.inr (Or.inr ⟨u, hsame _ hu⟩)
    · obtain ⟨n, us, he⟩ := hk
      exact ⟨n, us, hsame _ he⟩

/-- **The clauses after an arm's last maker**, from the args' facts at the call that fed it (`st1`,
`img1`: the arm's entry store, or a kid's post). -/
theorem done4 {V : Tables2} {x : GoArgs V} {st1 st2 : Store} {img1 img2 : StoreImg2} {v' : Node}
    {h' : Handle}
    (hi : st1.intern2 v' = some (h', st2)) (hwf1 : st1.WF2) (hok1 : StoreImgOK2 st1 img1)
    (hgr : Grow2 img1 img2)
    (hfresh : ((∃ e, v' = .e e ∧ (Node.e e).small = false) ∨ (∃ l, v' = .l l) ∨ (∃ v, v' = .n v)) →
      Fresh02 img1 img2 h' 2)
    (hsok1 : ScratchOK x.src img1.us x.old) (hsag1 : SrcAgree x.src st1 x.sb) (hlim1 : img1.limit ≤ x.sb)
    (hdecl1 : st1.decl = x.st.decl) (hnw1 : NwZero x.st st1 img1)
    (hcz1 : ConLecheX86.F2.Flush.Promote.CacheZero2 st1 img1.us x.st.top)
    (hfr3 : (∃ n us, v' = .e (.const n us)) → Fresh02 img1 img2 h' 3)
    (hpz1 : ConLecheX86.Model.Store.PadsOK2 st1 img1.us)
    (hpk : ConLecheX86.Model.Store.PadsOK2 st1 img1.us → ConLecheX86.Model.Store.PadsOK2 st2 img2.us)
    {sus1 : List (BitVec 32)} {h0 : Nat} (hma1 : Moved.Marks x.src st1 x.img.limit x.sb x.old sus1) (hke1 : Moved.KeepFrom x.img.limit h0 x.sus sus1) :
    ScratchOK x.src img2.us x.old ∧ SrcAgree x.src st2 x.sb ∧ st2.decl = x.st.decl ∧ NwZero x.st st2 img2 ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st2 img2.us ∧
      Moved.Marks x.src st2 x.img.limit x.sb x.old sus1 ∧ Moved.KeepFrom x.img.limit (h0 + 2) x.sus sus1 := by
  have hX : Store.Ext st1 st2 := by
    rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
    · exact Store.Ext.refl _
    · exact ConLecheX86.Link.addNode2_ext hwf1.toWF v'
  exact ⟨Scratch.scratch_carry hsok1 hok1 hsag1 hlim1 hgr, Scratch.srcAgree_ext hsag1 hX,
    (ConLecheX86.F2.Prove.Cap16.GoLeafArms.decl_intern hi).trans hdecl1,
    nwZero_intern hi hwf1 hok1 hgr (fun v hv => hfresh (Or.inr (Or.inr ⟨v, hv⟩))) hnw1,
    cz_intern hi hwf1 hok1 hgr hfresh hfr3 hcz1, hpk hpz1, Moved.marks_intern hwf1.toWF hi hma1, hke1.mono (Nat.le_add_right _ _)⟩

/-- **A 12-byte node asks nothing of `CacheZero2`'s first half** (app, lam, pi: the makers' `fw = []`). -/
theorem cz_none_small {v' : Node} (hs : v'.small = true) {P : Prop} :
    ((∃ e, v' = .e e ∧ (Node.e e).small = false) ∨ (∃ l, v' = .l l) ∨ (∃ v, v' = .n v)) → P := by
  rintro (⟨e, rfl, he⟩ | ⟨l, rfl⟩ | ⟨v, rfl⟩)
  · rw [hs] at he; cases he
  · simp [Node.small] at hs
  · simp [Node.small] at hs

/-- The limit is the store's capacity, which an extension keeps. -/
theorem limit_ext {st st' : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img)
    (hok' : StoreImgOK2 st' img') (hX : Store.Ext st st') : img'.limit = img.limit := by
  rw [hok'.limit, hok.limit, hX.cap]

theorem goDone_intro {V : Tables2} {x : GoArgs V} {t s : MachineData} {st' : Store} {img' : StoreImg2}
    {vi' : V.Img} {sus' : List (BitVec 32)}
    (hφ : Promoted x.src x.st st' x.sb t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      LitResOK st' x.lr ∧ ScratchOK x.src img'.us x.old ∧ SrcAgree x.src st' x.sb ∧
      st'.decl = x.st.decl ∧
      (∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → x.st.node? h = none →
        ConLecheX86.F2.Prove.Env.nw img'.us h = 0) ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st' img'.us ∧
      Moved.Marks x.src st' x.img.limit x.sb x.old sus' ∧ Moved.KeepFrom x.img.limit (t.regs.rdi.toBitVec.toNat + 2) x.sus sus') :
    ({ x with sus := sus' } : GoArgs V).cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' (t.regs.rsp.toBitVec - 8#64) ⊢ GoDone x t s :=
  fun h hp => ⟨st', img', vi', sus', (pure_intro hφ) h hp⟩

/-! ## The two-store facts the arms chain -/

/-- A node of a store is a node of every extension. -/
theorem node?_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle} {v : Node}
    (hn : st.node? h = some v) : st'.node? h = some v := by
  unfold Store.node? at hn ⊢
  obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.mp hn
  rw [hx.nodes h ent he]
  rfl

/-- **The name-word clause across a kid**: the first call's clause from `st0`, the second's from `st1`. -/
theorem nwZero_kid {st0 st1 st2 : Store} {img1 img2 : StoreImg2}
    (c1 : NwZero st0 st1 img1) (c2 : NwZero st1 st2 img2)
    (x12 : Store.Ext st1 st2) (hwf1 : st1.WF2) (hok1 : StoreImgOK2 st1 img1) (hgr : Grow2 img1 img2) :
    NwZero st0 st2 img2 := by
  intro h v hn2 hn0
  cases hn1 : st1.node? h with
  | none => exact c2 h v hn2 hn1
  | some y =>
    have e := node?_ext x12 hn1
    rw [hn2] at e
    obtain rfl : y = .n v := (Option.some.inj e).symm
    exact nw_old hwf1 hok1 hgr hn1 (c1 h v hn1 hn0)

variable [XHost]

/-- The stack area at any lower pointer `r'` given by its number. -/
theorem stackArea_at {lo r r' : BitVec 64} {d : Nat} (h : StackArea lo r) (hd : lo.toNat + d ≤ r.toNat)
    (he : r'.toNat + d = r.toNat) : StackArea lo r' := by
  have e : r' = r - BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq; have := r.isLt; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]; exact h.below hd

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop}
    {C : α → β → γ → SepProp} (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

theorem go_end {V : Tables2} {n : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (goBelow V n).Outcome 0 x R ra t ⟨st, a⟩ := Or.inr ⟨h, hm⟩

set_option maxHeartbeats 4000000 in
theorem r_app {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid")) (hmk : Makers V)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 5) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hlim⟩, hbx, hnd⟩ := hpre
  obtain ⟨⟨hiok, hvok, hwf, hsb32, hlr, hsok, hag, hlimsb, hrdi32, hsbrdi, hrditop, hnode, hfit, hpads, hma0⟩, hn1⟩ :=
    id hargs
  obtain ⟨hsa, hva, hSA, hsc⟩ := id hacc
  have hnd' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 5 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := hnd
  obtain ⟨nd, hnd, htag, hwh⟩ := hnd'
  obtain ⟨f, a, rfl⟩ := node_shape5 htag
  have hsrc2 : x.src.WF2 := hsok.1
  have hsrc : x.src.WF := hsrc2.toWF
  have hv : x.src.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) := ConLecheX86.Link.viewE_of_node hnd
  have hll : x.img.us.length = x.img.limit := len_limit hiok
  have hT := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hslk : x.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hfit.1; simp only [ConLecheX86.Prove.F7.cStackSlack] at this; lia
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hSAs : StackArea x.lo s.regs.rsp.toBitVec := by
    rw [hsp]; exact hSA.below (n := 8) (by lia)
  obtain ⟨hsr2, hsw2⟩ := hSAs.guard (slack := 16) (by lia)
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  have hspan : t.regs.rdi.toBitVec.toNat + 3 ≤ x.src.top := (span_of_node hsrc2 hnd).2
  have hlenc : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have htc := hsrc2.top_le
  have hs2' : t.regs.rdi.toBitVec.toNat + 3 ≤ (x.img.us ++ x.sus).length := by lia
  have hge : x.img.us.length ≤ t.regs.rdi.toBitVec.toNat + 1 := by rw [hll]; lia
  obtain ⟨hfv, hav⟩ : (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f ∧
      (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a :=
    Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsbrdi)
  have hf3' : f < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd f (by simp [Node.kids])
  have ha3' : a < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd a (by simp [Node.kids])
  simp only [Handle] at hf3' ha3'
  have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hdv0 : x.src.decodeE t.regs.rdi.toBitVec.toNat = ConLecheX86.Model.opt2 ConLeche.Expr.app
      (x.src.decodeE f) (x.src.decodeE a) := ConLecheX86.Link.decodeE_of_view hsrc hv
  have hds := ConLecheX86.Link.decodeE_isSome_of_view hsrc hv
  rw [hdv0] at hds
  have hfn : (x.src.node? f).isSome := node_of_decodeE ((opt2_isSome_iff _ _ _).1 hds).1
  have han : (x.src.node? a).isSome := node_of_decodeE ((opt2_isSome_iff _ _ _).1 hds).2
  have hfv' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := by
    rw [hbxN]; exact hfv
  have hav' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
    rw [hbxN]; exact hav
  have hbx3 : s.regs.rbx.toBitVec.toNat + 3 ≤ (x.img.us ++ x.sus).length := by rw [hbxN]; exact hs2'
  have hAW : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hiok hsa hsc
  rw [← h14, ← h15] at hsa
  rw [← h15] at hsc
  rw [← h14] at hva
  have h8v : (8 : BitVec 64).toNat = 8 := rfl
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest]
  rw [← h14, ← h15, ← hsp, area_top1 x.lo s.regs.rsp.toBitVec (by lia)]
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbxN]; exact hrdi32
  xrun hk
  rw [hfv', ofNat32_64 (by lia)]
  xcallHe hkid with x (frame := F)
  case hd => lia
  case hmem =>
    rw [← arena_join hll]
    simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hspN]; lia
  case hdf => xn hdf
  case hargs =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hiok, hvok, hwf, hsb32, hlr, hsok, hag, hlimsb, ?_, ?_, ?_, hpads, hma0⟩, ?_⟩
    · rw [hfN]; lia
    · rw [hfN]; intro _; exact ⟨by lia, hfn⟩
    · refine ⟨hfit.1, ?_⟩
      simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
    · rw [hfN]; lia
  case hacc =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsa, hva, hSAs.below (n := 8) (by lia), hsc⟩
  case hstk =>
    simp only [Reg64s.get64]
    exact (hSAs.below (n := 8) (by lia)).guard (slack := 0) (by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine Moved.wpS_open4 (fun st1 img1 vi1 sus1 hφ => ?_)
    obtain ⟨hp1, hok1, hvok1, hva1, hgr1, hlr1, hsok1, hag1, hdecl1, hnw1, hcz1, hpz1, hma1, hke1⟩ := hφ
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hiok hok1 hp1
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hsrc2 hke1 hfN (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hll1 : img1.us.length = x.img.limit := hlen1.trans hll
    have hav1 : (img1.us ++ sus1).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a :=
      (Moved.getD_keep hll hlen1 hke1' (Nat.le_trans hlimsb hsbrdi) (by rw [hbxN]; exact Nat.le_add_right _ _)).trans hav'
    have hjl : (img1.us ++ sus1).length = (x.img.us ++ x.sus).length := by
      rw [List.length_append, List.length_append, hlen1, hsl1]
    have hbx31 : s.regs.rbx.toBitVec.toNat + 3 ≤ (img1.us ++ sus1).length := by rw [hjl]; exact hbx3
    have hAW1 : RdOK s.regs.r15.toBitVec (4 * (img1.us ++ sus1).length) := by rw [hjl]; exact hAW
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs hgr1.keep
    have hva1' : V.acc s.regs.r14.toBitVec vi1 := hva1
    have p1 : PromotedW x.src x.st st1 x.sb f s'.regs.rax.toBitVec.toNat := by
      have h := hp1
      change PromotedW x.src x.st st1 x.sb (BitVec.ofNat 64 f).toNat s'.regs.rax.toBitVec.toNat at h
      rwa [hfN] at h
    obtain ⟨w1, e1, -⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts hwf p1
    have hl1 : img1.limit = x.img.limit := limit_ext hiok hok1 e1
    have hsc1 : ScratchAcc s.regs.r15.toBitVec img1.limit sus1 := by unfold ScratchAcc; rw [hl1, hsl1]; exact hsc
    rw [cells_join ({ x with sus := sus1 } : GoArgs V) _ _ img1 vi1 _ hll1]
    simp only [StoreRest, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    have hs8N : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, h8v]; lia
    have hs16N : (s.regs.rsp.toBitVec - 8 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
    rw [area_top1 x.lo (s.regs.rsp.toBitVec - 8) (by lia),
      area_top1 x.lo (s.regs.rsp.toBitVec - 8 - 8#64) (by lia)]
    xrun hk
    rw [hav1, ofNat32_64 (by lia)]
    xcallHe hkid with ({ x with st := st1, img := img1, vi := vi1, sus := sus1 } : GoArgs V) (frame := F2)
    case hd => lia
    case hmem =>
      rw [← arena_join (len_limit hok1)]
      simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj, sub16_8]
      xent
    case hal =>
      xnormt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]
      lia
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok1, hvok1, w1, hsb32, hlr1, hsok1, hag1, ?_, ?_, ?_, ?_, hpz1, by rw [hL1]; exact hma1⟩, ?_⟩
      · rw [hl1]; exact hlimsb
      · rw [haN]; lia
      · rw [haN]; intro _; exact ⟨by lia, han⟩
      · refine ⟨hfit.1, ?_⟩
        simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
      · rw [haN]; lia
    case hacc =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa1, hva1', stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia), hsc1⟩
    case hstk =>
      simp only [Reg64s.get64]
      exact (stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)).guard (slack := 0) (by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine Moved.wpS_open4 (fun st2 img2 vi2 sus2 hφ2 => ?_)
      obtain ⟨hp2, hok2, hvok2, hva2, hgr2, hlr2, hsok2, hag2, hdecl2, hnw2, hcz2, hpz2, hma2, hke2⟩ := hφ2
      have hL2 : img2.limit = x.img.limit := (Moved.kid_limit hok1 hok2 hp2).trans hL1
      have hma2 : Moved.Marks x.src st2 img1.limit x.sb x.old sus2 := hma2
      rw [hL1] at hma2
      change Moved.KeepFrom img1.limit _ sus1 sus2 at hke2
      rw [hL1] at hke2
      have hke2' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus2 := hke1'.trans (Moved.keep_kid hsrc2 hke2 haN (by assumption) (by rw [hnd]; rfl) (by assumption))
      have hsl2 : sus2.length = x.sus.length := hma2.len.trans hma0.len.symm
      simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs hgr2.keep
      have hva2' : V.acc s.regs.r14.toBitVec vi2 := hva2
      have p2 : PromotedW x.src st1 st2 x.sb a s2.regs.rax.toBitVec.toNat := by
        have h := hp2
        change PromotedW x.src st1 st2 x.sb (BitVec.ofNat 64 a).toNat s2.regs.rax.toBitVec.toNat at h
        rwa [haN] at h
      obtain ⟨w2, e2, k2⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts w1 p2
      have hl2 : img2.limit = img1.limit := limit_ext hok1 hok2 e2
      have hlim2 : img2.limit ≤ x.sb := by rw [hl2, hl1]; exact hlimsb
      have hnw12 : NwZero x.st st2 img2 := nwZero_kid hnw1 hnw2 e2 w1 hok1 hgr2
      have hcz12 : ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us x.st.top :=
        cz_kid hcz1 hcz2 w1 hok1 hgr2 w2 k2
      have hdecl12 : st2.decl = x.st.decl := hdecl2.trans hdecl1
      have hdv : x.src.decodeE t.regs.rdi.toBitVec.toNat = ConLecheX86.Model.opt2 ConLeche.Expr.app
          (x.src.decodeE f) (x.src.decodeE a) := ConLecheX86.Link.decodeE_of_view hsrc hv
      obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hsrc hv)
      rw [hdv] at he0
      obtain ⟨ef, ea, hef, hea, -⟩ := ConLecheX86.Link.opt2_eq_some.1 he0
      have hf2 : st2.decodeE s'.regs.rax.toBitVec.toNat = some ef :=
        ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeE hag p1 e2 hef
      have ha2 : st2.decodeE s2.regs.rax.toBitVec.toNat = some ea :=
        ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeE (SrcBelow.SrcAgree.ext hag e1) p2 (Store.Ext.refl _) hea
      xrun hk
      xcallHe hmk.app with (⟨st2, img2, vi2⟩ : MkArgs2 V) (frame := F3)
      case hd => lia
      case hmem =>
        simp only [mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        refine pts_region (v := s'.regs.rax.toBitVec) ?_
        xent
      case hal =>
        xnormt
        (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v])
        lia
      case hdf => xnormt; try rfl
      case hargs =>
        simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok2, hvok2, ?_, ?_⟩
        · xnormt; rw [hf2]; rfl
        · xnormt; rw [ha2]; rfl
      case hacc =>
        simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hsa2, hva2', trivial⟩
      case hstk =>
        simp only [Reg64s.get64]
        exact (stackArea_at hSAs (d := 8) (by lia)
          (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)).guard
          (slack := 0) (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)
      case hend =>
        intro ra' a' s'' hends hm'
        obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' :=
          ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 _
        simp only [mkVC2]
        refine wpS_open3 (fun st3 img3 vi3 hφ3 => ?_)
        obtain ⟨hmk3, hok3, hvok3, hva3, hgr3, hfw3, hpk3⟩ := hφ3
        have hmk3' : st2.mkApp2 s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
            some (s3.regs.rax.toBitVec.toNat, st3) := hmk3
        have hva3' : V.acc t.regs.r14.toBitVec vi3 := by
          have h : V.acc s.regs.r14.toBitVec vi3 := hva3
          rw [h14] at h; exact h
        have hP : Promoted x.src x.st st3 x.sb t.regs.rdi.toBitVec.toNat s3.regs.rax.toBitVec.toNat :=
          ConLecheX86.F2.Prove.Cap16.GoTwo.promoted_app hsrc hv hwf hag p1 p2 hmk3'
        have hlr3 : LitResOK st3 x.lr :=
          ConLecheX86.F2.Prove.Cap16.GoLeafArms.litRes_intern (v := .e (.app _ _)) hmk3' hlr2
        have hrax : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
        have hgr : Grow2 x.img img3 := Scratch.grow_trans (Scratch.grow_trans hgr1 hgr2) hgr3
        have h4 := done4 (x := x) (v' := .e (.app _ _)) hmk3' w2 hok2 hgr3 (cz_none_small rfl)
          hsok2 hag2 hlim2 hdecl12 hnw12 hcz12 (fun ⟨_, _, hv⟩ => by cases hv) hpz2 hpk3 hma2 hke2'
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, SepProp.sepConj_emp]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xrun hk
        xcut GoCut.out
        · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrR, hlim⟩, ?_, ?_⟩
          all_goals first
            | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
        · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (goDone_intro ⟨hP, hok3, hvok3, hva3', hgr, hlr3, h4⟩)))) ?_
          have hm2 := Satisfies.mono (pts_region (a := s.regs.rsp.toBitVec - 16#64)
            (v := s'.regs.rax.toBitVec) (by xent)) hm
          simp only [GoArgs.cells, StoreCells2]
          rw [← hl1, ← h14, ← h15, ← hsp, area_top1 x.lo s.regs.rsp.toBitVec (by lia),
            area_top1 x.lo (s.regs.rsp.toBitVec - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
            sub8_8, area_top1 x.lo (s.regs.rsp.toBitVec - 16#64)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub16_8']
          xsep hm2
        all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_lam {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid")) (hmk : Makers V)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 6) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hlim⟩, hbx, hnd⟩ := hpre
  obtain ⟨⟨hiok, hvok, hwf, hsb32, hlr, hsok, hag, hlimsb, hrdi32, hsbrdi, hrditop, hnode, hfit, hpads, hma0⟩, hn1⟩ :=
    id hargs
  obtain ⟨hsa, hva, hSA, hsc⟩ := id hacc
  have hnd' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 6 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := hnd
  obtain ⟨nd, hnd, htag, hwh⟩ := hnd'
  obtain ⟨f, a, rfl⟩ := node_shape6 htag
  have hsrc2 : x.src.WF2 := hsok.1
  have hsrc : x.src.WF := hsrc2.toWF
  have hv : x.src.viewE? t.regs.rdi.toBitVec.toNat = some (.lam f a) := ConLecheX86.Link.viewE_of_node hnd
  have hll : x.img.us.length = x.img.limit := len_limit hiok
  have hT := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hslk : x.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hfit.1; simp only [ConLecheX86.Prove.F7.cStackSlack] at this; lia
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hSAs : StackArea x.lo s.regs.rsp.toBitVec := by
    rw [hsp]; exact hSA.below (n := 8) (by lia)
  obtain ⟨hsr2, hsw2⟩ := hSAs.guard (slack := 16) (by lia)
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  have hspan : t.regs.rdi.toBitVec.toNat + 3 ≤ x.src.top := (span_of_node hsrc2 hnd).2
  have hlenc : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have htc := hsrc2.top_le
  have hs2' : t.regs.rdi.toBitVec.toNat + 3 ≤ (x.img.us ++ x.sus).length := by lia
  have hge : x.img.us.length ≤ t.regs.rdi.toBitVec.toNat + 1 := by rw [hll]; lia
  obtain ⟨hfv, hav⟩ : (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f ∧
      (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a :=
    Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsbrdi)
  have hf3' : f < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd f (by simp [Node.kids])
  have ha3' : a < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd a (by simp [Node.kids])
  simp only [Handle] at hf3' ha3'
  have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hdv0 : x.src.decodeE t.regs.rdi.toBitVec.toNat = ConLecheX86.Model.opt2 ConLeche.Expr.lam
      (x.src.decodeE f) (x.src.decodeE a) := ConLecheX86.Link.decodeE_of_view hsrc hv
  have hds := ConLecheX86.Link.decodeE_isSome_of_view hsrc hv
  rw [hdv0] at hds
  have hfn : (x.src.node? f).isSome := node_of_decodeE ((opt2_isSome_iff _ _ _).1 hds).1
  have han : (x.src.node? a).isSome := node_of_decodeE ((opt2_isSome_iff _ _ _).1 hds).2
  have hfv' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := by
    rw [hbxN]; exact hfv
  have hav' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
    rw [hbxN]; exact hav
  have hbx3 : s.regs.rbx.toBitVec.toNat + 3 ≤ (x.img.us ++ x.sus).length := by rw [hbxN]; exact hs2'
  have hAW : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hiok hsa hsc
  rw [← h14, ← h15] at hsa
  rw [← h15] at hsc
  rw [← h14] at hva
  have h8v : (8 : BitVec 64).toNat = 8 := rfl
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest]
  rw [← h14, ← h15, ← hsp, area_top1 x.lo s.regs.rsp.toBitVec (by lia)]
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbxN]; exact hrdi32
  xrun hk
  rw [hfv', ofNat32_64 (by lia)]
  xcallHe hkid with x (frame := F)
  case hd => lia
  case hmem =>
    rw [← arena_join hll]
    simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hspN]; lia
  case hdf => xn hdf
  case hargs =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hiok, hvok, hwf, hsb32, hlr, hsok, hag, hlimsb, ?_, ?_, ?_, hpads, hma0⟩, ?_⟩
    · rw [hfN]; lia
    · rw [hfN]; intro _; exact ⟨by lia, hfn⟩
    · refine ⟨hfit.1, ?_⟩
      simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
    · rw [hfN]; lia
  case hacc =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsa, hva, hSAs.below (n := 8) (by lia), hsc⟩
  case hstk =>
    simp only [Reg64s.get64]
    exact (hSAs.below (n := 8) (by lia)).guard (slack := 0) (by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine Moved.wpS_open4 (fun st1 img1 vi1 sus1 hφ => ?_)
    obtain ⟨hp1, hok1, hvok1, hva1, hgr1, hlr1, hsok1, hag1, hdecl1, hnw1, hcz1, hpz1, hma1, hke1⟩ := hφ
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hiok hok1 hp1
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hsrc2 hke1 hfN (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hll1 : img1.us.length = x.img.limit := hlen1.trans hll
    have hav1 : (img1.us ++ sus1).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a :=
      (Moved.getD_keep hll hlen1 hke1' (Nat.le_trans hlimsb hsbrdi) (by rw [hbxN]; exact Nat.le_add_right _ _)).trans hav'
    have hjl : (img1.us ++ sus1).length = (x.img.us ++ x.sus).length := by
      rw [List.length_append, List.length_append, hlen1, hsl1]
    have hbx31 : s.regs.rbx.toBitVec.toNat + 3 ≤ (img1.us ++ sus1).length := by rw [hjl]; exact hbx3
    have hAW1 : RdOK s.regs.r15.toBitVec (4 * (img1.us ++ sus1).length) := by rw [hjl]; exact hAW
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs hgr1.keep
    have hva1' : V.acc s.regs.r14.toBitVec vi1 := hva1
    have p1 : PromotedW x.src x.st st1 x.sb f s'.regs.rax.toBitVec.toNat := by
      have h := hp1
      change PromotedW x.src x.st st1 x.sb (BitVec.ofNat 64 f).toNat s'.regs.rax.toBitVec.toNat at h
      rwa [hfN] at h
    obtain ⟨w1, e1, -⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts hwf p1
    have hl1 : img1.limit = x.img.limit := limit_ext hiok hok1 e1
    have hsc1 : ScratchAcc s.regs.r15.toBitVec img1.limit sus1 := by unfold ScratchAcc; rw [hl1, hsl1]; exact hsc
    rw [cells_join ({ x with sus := sus1 } : GoArgs V) _ _ img1 vi1 _ hll1]
    simp only [StoreRest, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    have hs8N : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, h8v]; lia
    have hs16N : (s.regs.rsp.toBitVec - 8 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
    rw [area_top1 x.lo (s.regs.rsp.toBitVec - 8) (by lia),
      area_top1 x.lo (s.regs.rsp.toBitVec - 8 - 8#64) (by lia)]
    xrun hk
    rw [hav1, ofNat32_64 (by lia)]
    xcallHe hkid with ({ x with st := st1, img := img1, vi := vi1, sus := sus1 } : GoArgs V) (frame := F2)
    case hd => lia
    case hmem =>
      rw [← arena_join (len_limit hok1)]
      simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj, sub16_8]
      xent
    case hal =>
      xnormt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]
      lia
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok1, hvok1, w1, hsb32, hlr1, hsok1, hag1, ?_, ?_, ?_, ?_, hpz1, by rw [hL1]; exact hma1⟩, ?_⟩
      · rw [hl1]; exact hlimsb
      · rw [haN]; lia
      · rw [haN]; intro _; exact ⟨by lia, han⟩
      · refine ⟨hfit.1, ?_⟩
        simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
      · rw [haN]; lia
    case hacc =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa1, hva1', stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia), hsc1⟩
    case hstk =>
      simp only [Reg64s.get64]
      exact (stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)).guard (slack := 0) (by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine Moved.wpS_open4 (fun st2 img2 vi2 sus2 hφ2 => ?_)
      obtain ⟨hp2, hok2, hvok2, hva2, hgr2, hlr2, hsok2, hag2, hdecl2, hnw2, hcz2, hpz2, hma2, hke2⟩ := hφ2
      have hL2 : img2.limit = x.img.limit := (Moved.kid_limit hok1 hok2 hp2).trans hL1
      have hma2 : Moved.Marks x.src st2 img1.limit x.sb x.old sus2 := hma2
      rw [hL1] at hma2
      change Moved.KeepFrom img1.limit _ sus1 sus2 at hke2
      rw [hL1] at hke2
      have hke2' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus2 := hke1'.trans (Moved.keep_kid hsrc2 hke2 haN (by assumption) (by rw [hnd]; rfl) (by assumption))
      have hsl2 : sus2.length = x.sus.length := hma2.len.trans hma0.len.symm
      simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs hgr2.keep
      have hva2' : V.acc s.regs.r14.toBitVec vi2 := hva2
      have p2 : PromotedW x.src st1 st2 x.sb a s2.regs.rax.toBitVec.toNat := by
        have h := hp2
        change PromotedW x.src st1 st2 x.sb (BitVec.ofNat 64 a).toNat s2.regs.rax.toBitVec.toNat at h
        rwa [haN] at h
      obtain ⟨w2, e2, k2⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts w1 p2
      have hl2 : img2.limit = img1.limit := limit_ext hok1 hok2 e2
      have hlim2 : img2.limit ≤ x.sb := by rw [hl2, hl1]; exact hlimsb
      have hnw12 : NwZero x.st st2 img2 := nwZero_kid hnw1 hnw2 e2 w1 hok1 hgr2
      have hcz12 : ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us x.st.top :=
        cz_kid hcz1 hcz2 w1 hok1 hgr2 w2 k2
      have hdecl12 : st2.decl = x.st.decl := hdecl2.trans hdecl1
      have hdv : x.src.decodeE t.regs.rdi.toBitVec.toNat = ConLecheX86.Model.opt2 ConLeche.Expr.lam
          (x.src.decodeE f) (x.src.decodeE a) := ConLecheX86.Link.decodeE_of_view hsrc hv
      obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hsrc hv)
      rw [hdv] at he0
      obtain ⟨ef, ea, hef, hea, -⟩ := ConLecheX86.Link.opt2_eq_some.1 he0
      have hf2 : st2.decodeE s'.regs.rax.toBitVec.toNat = some ef :=
        ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeE hag p1 e2 hef
      have ha2 : st2.decodeE s2.regs.rax.toBitVec.toNat = some ea :=
        ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeE (SrcBelow.SrcAgree.ext hag e1) p2 (Store.Ext.refl _) hea
      xrun hk
      xcallHe hmk.lam with (⟨st2, img2, vi2⟩ : MkArgs2 V) (frame := F3)
      case hd => lia
      case hmem =>
        simp only [mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        refine pts_region (v := s'.regs.rax.toBitVec) ?_
        xent
      case hal =>
        xnormt
        (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v])
        lia
      case hdf => xnormt; try rfl
      case hargs =>
        simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok2, hvok2, ?_, ?_⟩
        · xnormt; rw [hf2]; rfl
        · xnormt; rw [ha2]; rfl
      case hacc =>
        simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hsa2, hva2', trivial⟩
      case hstk =>
        simp only [Reg64s.get64]
        exact (stackArea_at hSAs (d := 8) (by lia)
          (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)).guard
          (slack := 0) (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)
      case hend =>
        intro ra' a' s'' hends hm'
        obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' :=
          ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 _
        simp only [mkVC2]
        refine wpS_open3 (fun st3 img3 vi3 hφ3 => ?_)
        obtain ⟨hmk3, hok3, hvok3, hva3, hgr3, hfw3, hpk3⟩ := hφ3
        have hmk3' : st2.mkLam2 s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
            some (s3.regs.rax.toBitVec.toNat, st3) := hmk3
        have hva3' : V.acc t.regs.r14.toBitVec vi3 := by
          have h : V.acc s.regs.r14.toBitVec vi3 := hva3
          rw [h14] at h; exact h
        have hP : Promoted x.src x.st st3 x.sb t.regs.rdi.toBitVec.toNat s3.regs.rax.toBitVec.toNat :=
          ConLecheX86.F2.Prove.Cap16.GoTwo.promoted_lam hsrc hv hwf hag p1 p2 hmk3'
        have hlr3 : LitResOK st3 x.lr :=
          ConLecheX86.F2.Prove.Cap16.GoLeafArms.litRes_intern (v := .e (.lam _ _)) hmk3' hlr2
        have hrax : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
        have hgr : Grow2 x.img img3 := Scratch.grow_trans (Scratch.grow_trans hgr1 hgr2) hgr3
        have h4 := done4 (x := x) (v' := .e (.lam _ _)) hmk3' w2 hok2 hgr3 (cz_none_small rfl)
          hsok2 hag2 hlim2 hdecl12 hnw12 hcz12 (fun ⟨_, _, hv⟩ => by cases hv) hpz2 hpk3 hma2 hke2'
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, SepProp.sepConj_emp]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xrun hk
        xcut GoCut.out
        · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrR, hlim⟩, ?_, ?_⟩
          all_goals first
            | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
        · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (goDone_intro ⟨hP, hok3, hvok3, hva3', hgr, hlr3, h4⟩)))) ?_
          have hm2 := Satisfies.mono (pts_region (a := s.regs.rsp.toBitVec - 16#64)
            (v := s'.regs.rax.toBitVec) (by xent)) hm
          simp only [GoArgs.cells, StoreCells2]
          rw [← hl1, ← h14, ← h15, ← hsp, area_top1 x.lo s.regs.rsp.toBitVec (by lia),
            area_top1 x.lo (s.regs.rsp.toBitVec - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
            sub8_8, area_top1 x.lo (s.regs.rsp.toBitVec - 16#64)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub16_8']
          xsep hm2
        all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_pi {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid")) (hmk : Makers V)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 7) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hlim⟩, hbx, hnd⟩ := hpre
  obtain ⟨⟨hiok, hvok, hwf, hsb32, hlr, hsok, hag, hlimsb, hrdi32, hsbrdi, hrditop, hnode, hfit, hpads, hma0⟩, hn1⟩ :=
    id hargs
  obtain ⟨hsa, hva, hSA, hsc⟩ := id hacc
  have hnd' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 7 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := hnd
  obtain ⟨nd, hnd, htag, hwh⟩ := hnd'
  obtain ⟨f, a, rfl⟩ := node_shape7 htag
  have hsrc2 : x.src.WF2 := hsok.1
  have hsrc : x.src.WF := hsrc2.toWF
  have hv : x.src.viewE? t.regs.rdi.toBitVec.toNat = some (.forallE f a) := ConLecheX86.Link.viewE_of_node hnd
  have hll : x.img.us.length = x.img.limit := len_limit hiok
  have hT := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hslk : x.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hfit.1; simp only [ConLecheX86.Prove.F7.cStackSlack] at this; lia
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hSAs : StackArea x.lo s.regs.rsp.toBitVec := by
    rw [hsp]; exact hSA.below (n := 8) (by lia)
  obtain ⟨hsr2, hsw2⟩ := hSAs.guard (slack := 16) (by lia)
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  have hspan : t.regs.rdi.toBitVec.toNat + 3 ≤ x.src.top := (span_of_node hsrc2 hnd).2
  have hlenc : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have htc := hsrc2.top_le
  have hs2' : t.regs.rdi.toBitVec.toNat + 3 ≤ (x.img.us ++ x.sus).length := by lia
  have hge : x.img.us.length ≤ t.regs.rdi.toBitVec.toNat + 1 := by rw [hll]; lia
  obtain ⟨hfv, hav⟩ : (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f ∧
      (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a :=
    Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsbrdi)
  have hf3' : f < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd f (by simp [Node.kids])
  have ha3' : a < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd a (by simp [Node.kids])
  simp only [Handle] at hf3' ha3'
  have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hdv0 : x.src.decodeE t.regs.rdi.toBitVec.toNat = ConLecheX86.Model.opt2 ConLeche.Expr.forallE
      (x.src.decodeE f) (x.src.decodeE a) := ConLecheX86.Link.decodeE_of_view hsrc hv
  have hds := ConLecheX86.Link.decodeE_isSome_of_view hsrc hv
  rw [hdv0] at hds
  have hfn : (x.src.node? f).isSome := node_of_decodeE ((opt2_isSome_iff _ _ _).1 hds).1
  have han : (x.src.node? a).isSome := node_of_decodeE ((opt2_isSome_iff _ _ _).1 hds).2
  have hfv' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := by
    rw [hbxN]; exact hfv
  have hav' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
    rw [hbxN]; exact hav
  have hbx3 : s.regs.rbx.toBitVec.toNat + 3 ≤ (x.img.us ++ x.sus).length := by rw [hbxN]; exact hs2'
  have hAW : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hiok hsa hsc
  rw [← h14, ← h15] at hsa
  rw [← h15] at hsc
  rw [← h14] at hva
  have h8v : (8 : BitVec 64).toNat = 8 := rfl
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest]
  rw [← h14, ← h15, ← hsp, area_top1 x.lo s.regs.rsp.toBitVec (by lia)]
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbxN]; exact hrdi32
  xrun hk
  rw [hfv', ofNat32_64 (by lia)]
  xcallHe hkid with x (frame := F)
  case hd => lia
  case hmem =>
    rw [← arena_join hll]
    simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hspN]; lia
  case hdf => xn hdf
  case hargs =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hiok, hvok, hwf, hsb32, hlr, hsok, hag, hlimsb, ?_, ?_, ?_, hpads, hma0⟩, ?_⟩
    · rw [hfN]; lia
    · rw [hfN]; intro _; exact ⟨by lia, hfn⟩
    · refine ⟨hfit.1, ?_⟩
      simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
    · rw [hfN]; lia
  case hacc =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsa, hva, hSAs.below (n := 8) (by lia), hsc⟩
  case hstk =>
    simp only [Reg64s.get64]
    exact (hSAs.below (n := 8) (by lia)).guard (slack := 0) (by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine Moved.wpS_open4 (fun st1 img1 vi1 sus1 hφ => ?_)
    obtain ⟨hp1, hok1, hvok1, hva1, hgr1, hlr1, hsok1, hag1, hdecl1, hnw1, hcz1, hpz1, hma1, hke1⟩ := hφ
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hiok hok1 hp1
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hsrc2 hke1 hfN (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hll1 : img1.us.length = x.img.limit := hlen1.trans hll
    have hav1 : (img1.us ++ sus1).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a :=
      (Moved.getD_keep hll hlen1 hke1' (Nat.le_trans hlimsb hsbrdi) (by rw [hbxN]; exact Nat.le_add_right _ _)).trans hav'
    have hjl : (img1.us ++ sus1).length = (x.img.us ++ x.sus).length := by
      rw [List.length_append, List.length_append, hlen1, hsl1]
    have hbx31 : s.regs.rbx.toBitVec.toNat + 3 ≤ (img1.us ++ sus1).length := by rw [hjl]; exact hbx3
    have hAW1 : RdOK s.regs.r15.toBitVec (4 * (img1.us ++ sus1).length) := by rw [hjl]; exact hAW
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs hgr1.keep
    have hva1' : V.acc s.regs.r14.toBitVec vi1 := hva1
    have p1 : PromotedW x.src x.st st1 x.sb f s'.regs.rax.toBitVec.toNat := by
      have h := hp1
      change PromotedW x.src x.st st1 x.sb (BitVec.ofNat 64 f).toNat s'.regs.rax.toBitVec.toNat at h
      rwa [hfN] at h
    obtain ⟨w1, e1, -⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts hwf p1
    have hl1 : img1.limit = x.img.limit := limit_ext hiok hok1 e1
    have hsc1 : ScratchAcc s.regs.r15.toBitVec img1.limit sus1 := by unfold ScratchAcc; rw [hl1, hsl1]; exact hsc
    rw [cells_join ({ x with sus := sus1 } : GoArgs V) _ _ img1 vi1 _ hll1]
    simp only [StoreRest, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    have hs8N : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, h8v]; lia
    have hs16N : (s.regs.rsp.toBitVec - 8 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
    rw [area_top1 x.lo (s.regs.rsp.toBitVec - 8) (by lia),
      area_top1 x.lo (s.regs.rsp.toBitVec - 8 - 8#64) (by lia)]
    xrun hk
    rw [hav1, ofNat32_64 (by lia)]
    xcallHe hkid with ({ x with st := st1, img := img1, vi := vi1, sus := sus1 } : GoArgs V) (frame := F2)
    case hd => lia
    case hmem =>
      rw [← arena_join (len_limit hok1)]
      simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj, sub16_8]
      xent
    case hal =>
      xnormt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]
      lia
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok1, hvok1, w1, hsb32, hlr1, hsok1, hag1, ?_, ?_, ?_, ?_, hpz1, by rw [hL1]; exact hma1⟩, ?_⟩
      · rw [hl1]; exact hlimsb
      · rw [haN]; lia
      · rw [haN]; intro _; exact ⟨by lia, han⟩
      · refine ⟨hfit.1, ?_⟩
        simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
      · rw [haN]; lia
    case hacc =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa1, hva1', stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia), hsc1⟩
    case hstk =>
      simp only [Reg64s.get64]
      exact (stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)).guard (slack := 0) (by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine Moved.wpS_open4 (fun st2 img2 vi2 sus2 hφ2 => ?_)
      obtain ⟨hp2, hok2, hvok2, hva2, hgr2, hlr2, hsok2, hag2, hdecl2, hnw2, hcz2, hpz2, hma2, hke2⟩ := hφ2
      have hL2 : img2.limit = x.img.limit := (Moved.kid_limit hok1 hok2 hp2).trans hL1
      have hma2 : Moved.Marks x.src st2 img1.limit x.sb x.old sus2 := hma2
      rw [hL1] at hma2
      change Moved.KeepFrom img1.limit _ sus1 sus2 at hke2
      rw [hL1] at hke2
      have hke2' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus2 := hke1'.trans (Moved.keep_kid hsrc2 hke2 haN (by assumption) (by rw [hnd]; rfl) (by assumption))
      have hsl2 : sus2.length = x.sus.length := hma2.len.trans hma0.len.symm
      simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs hgr2.keep
      have hva2' : V.acc s.regs.r14.toBitVec vi2 := hva2
      have p2 : PromotedW x.src st1 st2 x.sb a s2.regs.rax.toBitVec.toNat := by
        have h := hp2
        change PromotedW x.src st1 st2 x.sb (BitVec.ofNat 64 a).toNat s2.regs.rax.toBitVec.toNat at h
        rwa [haN] at h
      obtain ⟨w2, e2, k2⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts w1 p2
      have hl2 : img2.limit = img1.limit := limit_ext hok1 hok2 e2
      have hlim2 : img2.limit ≤ x.sb := by rw [hl2, hl1]; exact hlimsb
      have hnw12 : NwZero x.st st2 img2 := nwZero_kid hnw1 hnw2 e2 w1 hok1 hgr2
      have hcz12 : ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us x.st.top :=
        cz_kid hcz1 hcz2 w1 hok1 hgr2 w2 k2
      have hdecl12 : st2.decl = x.st.decl := hdecl2.trans hdecl1
      have hdv : x.src.decodeE t.regs.rdi.toBitVec.toNat = ConLecheX86.Model.opt2 ConLeche.Expr.forallE
          (x.src.decodeE f) (x.src.decodeE a) := ConLecheX86.Link.decodeE_of_view hsrc hv
      obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hsrc hv)
      rw [hdv] at he0
      obtain ⟨ef, ea, hef, hea, -⟩ := ConLecheX86.Link.opt2_eq_some.1 he0
      have hf2 : st2.decodeE s'.regs.rax.toBitVec.toNat = some ef :=
        ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeE hag p1 e2 hef
      have ha2 : st2.decodeE s2.regs.rax.toBitVec.toNat = some ea :=
        ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeE (SrcBelow.SrcAgree.ext hag e1) p2 (Store.Ext.refl _) hea
      xrun hk
      xcallHe hmk.pi with (⟨st2, img2, vi2⟩ : MkArgs2 V) (frame := F3)
      case hd => lia
      case hmem =>
        simp only [mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        refine pts_region (v := s'.regs.rax.toBitVec) ?_
        xent
      case hal =>
        xnormt
        (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v])
        lia
      case hdf => xnormt; try rfl
      case hargs =>
        simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok2, hvok2, ?_, ?_⟩
        · xnormt; rw [hf2]; rfl
        · xnormt; rw [ha2]; rfl
      case hacc =>
        simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hsa2, hva2', trivial⟩
      case hstk =>
        simp only [Reg64s.get64]
        exact (stackArea_at hSAs (d := 8) (by lia)
          (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)).guard
          (slack := 0) (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)
      case hend =>
        intro ra' a' s'' hends hm'
        obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' :=
          ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 _
        simp only [mkVC2]
        refine wpS_open3 (fun st3 img3 vi3 hφ3 => ?_)
        obtain ⟨hmk3, hok3, hvok3, hva3, hgr3, hfw3, hpk3⟩ := hφ3
        have hmk3' : st2.mkForallE2 s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
            some (s3.regs.rax.toBitVec.toNat, st3) := hmk3
        have hva3' : V.acc t.regs.r14.toBitVec vi3 := by
          have h : V.acc s.regs.r14.toBitVec vi3 := hva3
          rw [h14] at h; exact h
        have hP : Promoted x.src x.st st3 x.sb t.regs.rdi.toBitVec.toNat s3.regs.rax.toBitVec.toNat :=
          ConLecheX86.F2.Prove.Cap16.GoTwo.promoted_pi hsrc hv hwf hag p1 p2 hmk3'
        have hlr3 : LitResOK st3 x.lr :=
          ConLecheX86.F2.Prove.Cap16.GoLeafArms.litRes_intern (v := .e (.forallE _ _)) hmk3' hlr2
        have hrax : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
        have hgr : Grow2 x.img img3 := Scratch.grow_trans (Scratch.grow_trans hgr1 hgr2) hgr3
        have h4 := done4 (x := x) (v' := .e (.forallE _ _)) hmk3' w2 hok2 hgr3 (cz_none_small rfl)
          hsok2 hag2 hlim2 hdecl12 hnw12 hcz12 (fun ⟨_, _, hv⟩ => by cases hv) hpz2 hpk3 hma2 hke2'
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, SepProp.sepConj_emp]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xrun hk
        xcut GoCut.out
        · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrR, hlim⟩, ?_, ?_⟩
          all_goals first
            | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
        · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (goDone_intro ⟨hP, hok3, hvok3, hva3', hgr, hlr3, h4⟩)))) ?_
          have hm2 := Satisfies.mono (pts_region (a := s.regs.rsp.toBitVec - 16#64)
            (v := s'.regs.rax.toBitVec) (by xent)) hm
          simp only [GoArgs.cells, StoreCells2]
          rw [← hl1, ← h14, ← h15, ← hsp, area_top1 x.lo s.regs.rsp.toBitVec (by lia),
            area_top1 x.lo (s.regs.rsp.toBitVec - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
            sub8_8, area_top1 x.lo (s.regs.rsp.toBitVec - 16#64)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub16_8']
          xsep hm2
        all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_lmax {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid")) (hmk : Makers V)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 18) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hlim⟩, hbx, hnd⟩ := hpre
  obtain ⟨⟨hiok, hvok, hwf, hsb32, hlr, hsok, hag, hlimsb, hrdi32, hsbrdi, hrditop, hnode, hfit, hpads, hma0⟩, hn1⟩ :=
    id hargs
  obtain ⟨hsa, hva, hSA, hsc⟩ := id hacc
  have hnd' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 18 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := hnd
  obtain ⟨nd, hnd, htag, hwh⟩ := hnd'
  obtain ⟨f, a, rfl⟩ := node_shape18 htag
  have hsrc2 : x.src.WF2 := hsok.1
  have hsrc : x.src.WF := hsrc2.toWF
  have hv : x.src.viewL? t.regs.rdi.toBitVec.toNat = some (.max f a) := ConLecheX86.Link.viewL_of_node hnd
  have hll : x.img.us.length = x.img.limit := len_limit hiok
  have hT := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hslk : x.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hfit.1; simp only [ConLecheX86.Prove.F7.cStackSlack] at this; lia
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hSAs : StackArea x.lo s.regs.rsp.toBitVec := by
    rw [hsp]; exact hSA.below (n := 8) (by lia)
  obtain ⟨hsr2, hsw2⟩ := hSAs.guard (slack := 16) (by lia)
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  have hspan : t.regs.rdi.toBitVec.toNat + 6 ≤ x.src.top := (span_of_node hsrc2 hnd).2
  have hlenc : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have htc := hsrc2.top_le
  have hs2' : t.regs.rdi.toBitVec.toNat + 6 ≤ (x.img.us ++ x.sus).length := by lia
  have hge : x.img.us.length ≤ t.regs.rdi.toBitVec.toNat + 2 := by rw [hll]; lia
  have hf3' : f < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd f (by simp [Node.kids])
  have ha3' : a < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd a (by simp [Node.kids])
  simp only [Handle] at hf3' ha3'
  have hw1 : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack f a := Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsbrdi)
  obtain ⟨hfv, hav⟩ : (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 f ∧
      (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2 + 1) 0#32 = BitVec.ofNat 32 a :=
    u64At_pack hw1 (by lia) (by lia)
  have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hdv0 := ConLecheX86.F2.Prove.Cap16.GoTwo.decodeL_of_view2 hsrc hv
  have hds := ConLecheX86.Link.decodeL_isSome_of_view hsrc hv
  rw [hdv0] at hds
  have hfn : (x.src.node? f).isSome := node_of_decodeL ((opt2_isSome_iff _ _ _).1 hds).1
  have han : (x.src.node? a).isSome := node_of_decodeL ((opt2_isSome_iff _ _ _).1 hds).2
  have hfv' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 f := by
    rw [hbxN]; exact hfv
  have hav' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 a := by
    rw [hbxN]; exact hav
  have hbx3 : s.regs.rbx.toBitVec.toNat + 6 ≤ (x.img.us ++ x.sus).length := by rw [hbxN]; exact hs2'
  have hAW : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hiok hsa hsc
  rw [← h14, ← h15] at hsa
  rw [← h15] at hsc
  rw [← h14] at hva
  have h8v : (8 : BitVec 64).toNat = 8 := rfl
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest]
  rw [← h14, ← h15, ← hsp, area_top1 x.lo s.regs.rsp.toBitVec (by lia)]
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbxN]; exact hrdi32
  xrun hk
  rw [hfv', ofNat32_64 (by lia)]
  xcallHe hkid with x (frame := F)
  case hd => lia
  case hmem =>
    rw [← arena_join hll]
    simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hspN]; lia
  case hdf => xn hdf
  case hargs =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hiok, hvok, hwf, hsb32, hlr, hsok, hag, hlimsb, ?_, ?_, ?_, hpads, hma0⟩, ?_⟩
    · rw [hfN]; lia
    · rw [hfN]; intro _; exact ⟨by lia, hfn⟩
    · refine ⟨hfit.1, ?_⟩
      simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
    · rw [hfN]; lia
  case hacc =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsa, hva, hSAs.below (n := 8) (by lia), hsc⟩
  case hstk =>
    simp only [Reg64s.get64]
    exact (hSAs.below (n := 8) (by lia)).guard (slack := 0) (by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine Moved.wpS_open4 (fun st1 img1 vi1 sus1 hφ => ?_)
    obtain ⟨hp1, hok1, hvok1, hva1, hgr1, hlr1, hsok1, hag1, hdecl1, hnw1, hcz1, hpz1, hma1, hke1⟩ := hφ
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hiok hok1 hp1
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hsrc2 hke1 hfN (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hll1 : img1.us.length = x.img.limit := hlen1.trans hll
    have hav1 : (img1.us ++ sus1).getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 a :=
      (Moved.getD_keep hll hlen1 hke1' (Nat.le_trans hlimsb hsbrdi) (by rw [hbxN]; exact Nat.le_add_right _ _)).trans hav'
    have hjl : (img1.us ++ sus1).length = (x.img.us ++ x.sus).length := by
      rw [List.length_append, List.length_append, hlen1, hsl1]
    have hbx31 : s.regs.rbx.toBitVec.toNat + 6 ≤ (img1.us ++ sus1).length := by rw [hjl]; exact hbx3
    have hAW1 : RdOK s.regs.r15.toBitVec (4 * (img1.us ++ sus1).length) := by rw [hjl]; exact hAW
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs hgr1.keep
    have hva1' : V.acc s.regs.r14.toBitVec vi1 := hva1
    have p1 : PromotedW x.src x.st st1 x.sb f s'.regs.rax.toBitVec.toNat := by
      have h := hp1
      change PromotedW x.src x.st st1 x.sb (BitVec.ofNat 64 f).toNat s'.regs.rax.toBitVec.toNat at h
      rwa [hfN] at h
    obtain ⟨w1, e1, -⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts hwf p1
    have hl1 : img1.limit = x.img.limit := limit_ext hiok hok1 e1
    have hsc1 : ScratchAcc s.regs.r15.toBitVec img1.limit sus1 := by unfold ScratchAcc; rw [hl1, hsl1]; exact hsc
    rw [cells_join ({ x with sus := sus1 } : GoArgs V) _ _ img1 vi1 _ hll1]
    simp only [StoreRest, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    have hs8N : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, h8v]; lia
    have hs16N : (s.regs.rsp.toBitVec - 8 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
    rw [area_top1 x.lo (s.regs.rsp.toBitVec - 8) (by lia),
      area_top1 x.lo (s.regs.rsp.toBitVec - 8 - 8#64) (by lia)]
    xrun hk
    rw [hav1, ofNat32_64 (by lia)]
    xcallHe hkid with ({ x with st := st1, img := img1, vi := vi1, sus := sus1 } : GoArgs V) (frame := F2)
    case hd => lia
    case hmem =>
      rw [← arena_join (len_limit hok1)]
      simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj, sub16_8]
      xent
    case hal =>
      xnormt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]
      lia
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok1, hvok1, w1, hsb32, hlr1, hsok1, hag1, ?_, ?_, ?_, ?_, hpz1, by rw [hL1]; exact hma1⟩, ?_⟩
      · rw [hl1]; exact hlimsb
      · rw [haN]; lia
      · rw [haN]; intro _; exact ⟨by lia, han⟩
      · refine ⟨hfit.1, ?_⟩
        simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
      · rw [haN]; lia
    case hacc =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa1, hva1', stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia), hsc1⟩
    case hstk =>
      simp only [Reg64s.get64]
      exact (stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)).guard (slack := 0) (by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine Moved.wpS_open4 (fun st2 img2 vi2 sus2 hφ2 => ?_)
      obtain ⟨hp2, hok2, hvok2, hva2, hgr2, hlr2, hsok2, hag2, hdecl2, hnw2, hcz2, hpz2, hma2, hke2⟩ := hφ2
      have hL2 : img2.limit = x.img.limit := (Moved.kid_limit hok1 hok2 hp2).trans hL1
      have hma2 : Moved.Marks x.src st2 img1.limit x.sb x.old sus2 := hma2
      rw [hL1] at hma2
      change Moved.KeepFrom img1.limit _ sus1 sus2 at hke2
      rw [hL1] at hke2
      have hke2' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus2 := hke1'.trans (Moved.keep_kid hsrc2 hke2 haN (by assumption) (by rw [hnd]; rfl) (by assumption))
      have hsl2 : sus2.length = x.sus.length := hma2.len.trans hma0.len.symm
      simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs hgr2.keep
      have hva2' : V.acc s.regs.r14.toBitVec vi2 := hva2
      have p2 : PromotedW x.src st1 st2 x.sb a s2.regs.rax.toBitVec.toNat := by
        have h := hp2
        change PromotedW x.src st1 st2 x.sb (BitVec.ofNat 64 a).toNat s2.regs.rax.toBitVec.toNat at h
        rwa [haN] at h
      obtain ⟨w2, e2, k2⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts w1 p2
      have hl2 : img2.limit = img1.limit := limit_ext hok1 hok2 e2
      have hlim2 : img2.limit ≤ x.sb := by rw [hl2, hl1]; exact hlimsb
      have hnw12 : NwZero x.st st2 img2 := nwZero_kid hnw1 hnw2 e2 w1 hok1 hgr2
      have hcz12 : ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us x.st.top :=
        cz_kid hcz1 hcz2 w1 hok1 hgr2 w2 k2
      have hdecl12 : st2.decl = x.st.decl := hdecl2.trans hdecl1
      have hdv : x.src.decodeL t.regs.rdi.toBitVec.toNat = ConLecheX86.Model.opt2 ConLeche.Level.max
          (x.src.decodeL f) (x.src.decodeL a) := ConLecheX86.F2.Prove.Cap16.GoTwo.decodeL_of_view2 hsrc hv
      obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeL_isSome_of_view hsrc hv)
      rw [hdv] at he0
      obtain ⟨ef, ea, hef, hea, -⟩ := ConLecheX86.Link.opt2_eq_some.1 he0
      have hf2 : st2.decodeL s'.regs.rax.toBitVec.toNat = some ef :=
        ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeL hag p1 e2 hef
      have ha2 : st2.decodeL s2.regs.rax.toBitVec.toNat = some ea :=
        ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeL (SrcBelow.SrcAgree.ext hag e1) p2 (Store.Ext.refl _) hea
      xrun hk
      xcallHe hmk.lmax with (⟨st2, img2, vi2⟩ : MkArgs2 V) (frame := F3)
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkLMaxVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        refine pts_region (v := s'.regs.rax.toBitVec) ?_
        xent
      case hal =>
        xnormt
        (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v])
        lia
      case hdf => xnormt; try rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkLMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok2, hvok2, ?_, ?_⟩
        · xnormt; rw [hf2]; rfl
        · xnormt; rw [ha2]; rfl
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkLMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hsa2, hva2', trivial⟩
      case hstk =>
        simp only [Reg64s.get64]
        exact (stackArea_at hSAs (d := 8) (by lia)
          (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)).guard
          (slack := 0) (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)
      case hend =>
        intro ra' a' s'' hends hm'
        obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' :=
          ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.Store.mkLMaxVC, mkVC2]
        refine wpS_open3 (fun st3 img3 vi3 hφ3 => ?_)
        obtain ⟨hmk3, hok3, hvok3, hva3, hgr3, hfw3, hpk3⟩ := hφ3
        have hmk3' : st2.mkLMax2 s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
            some (s3.regs.rax.toBitVec.toNat, st3) := hmk3
        have hva3' : V.acc t.regs.r14.toBitVec vi3 := by
          have h : V.acc s.regs.r14.toBitVec vi3 := hva3
          rw [h14] at h; exact h
        have hP : Promoted x.src x.st st3 x.sb t.regs.rdi.toBitVec.toNat s3.regs.rax.toBitVec.toNat :=
          ConLecheX86.F2.Prove.Cap16.GoTwo.promoted_lmax hsrc hv hwf hag p1 p2 hmk3'
        have hlr3 : LitResOK st3 x.lr :=
          ConLecheX86.F2.Prove.Cap16.GoLeafArms.litRes_intern (v := .l (.max _ _)) hmk3' hlr2
        have hrax : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
        have hgr : Grow2 x.img img3 := Scratch.grow_trans (Scratch.grow_trans hgr1 hgr2) hgr3
        have h4 := done4 (x := x) (v' := .l (.max _ _)) hmk3' w2 hok2 hgr3
          (fun _ => hfw3 2 (List.mem_singleton.mpr rfl))
          hsok2 hag2 hlim2 hdecl12 hnw12 hcz12 (fun ⟨_, _, hv⟩ => by cases hv) hpz2 hpk3 hma2 hke2'
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, SepProp.sepConj_emp]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xrun hk
        xcut GoCut.out
        · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrR, hlim⟩, ?_, ?_⟩
          all_goals first
            | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
        · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (goDone_intro ⟨hP, hok3, hvok3, hva3', hgr, hlr3, h4⟩)))) ?_
          have hm2 := Satisfies.mono (pts_region (a := s.regs.rsp.toBitVec - 16#64)
            (v := s'.regs.rax.toBitVec) (by xent)) hm
          simp only [GoArgs.cells, StoreCells2]
          rw [← hl1, ← h14, ← h15, ← hsp, area_top1 x.lo s.regs.rsp.toBitVec (by lia),
            area_top1 x.lo (s.regs.rsp.toBitVec - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
            sub8_8, area_top1 x.lo (s.regs.rsp.toBitVec - 16#64)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub16_8']
          xsep hm2
        all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_limax {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid")) (hmk : Makers V)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 19) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hlim⟩, hbx, hnd⟩ := hpre
  obtain ⟨⟨hiok, hvok, hwf, hsb32, hlr, hsok, hag, hlimsb, hrdi32, hsbrdi, hrditop, hnode, hfit, hpads, hma0⟩, hn1⟩ :=
    id hargs
  obtain ⟨hsa, hva, hSA, hsc⟩ := id hacc
  have hnd' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 19 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := hnd
  obtain ⟨nd, hnd, htag, hwh⟩ := hnd'
  obtain ⟨f, a, rfl⟩ := node_shape19 htag
  have hsrc2 : x.src.WF2 := hsok.1
  have hsrc : x.src.WF := hsrc2.toWF
  have hv : x.src.viewL? t.regs.rdi.toBitVec.toNat = some (.imax f a) := ConLecheX86.Link.viewL_of_node hnd
  have hll : x.img.us.length = x.img.limit := len_limit hiok
  have hT := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hslk : x.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hfit.1; simp only [ConLecheX86.Prove.F7.cStackSlack] at this; lia
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hSAs : StackArea x.lo s.regs.rsp.toBitVec := by
    rw [hsp]; exact hSA.below (n := 8) (by lia)
  obtain ⟨hsr2, hsw2⟩ := hSAs.guard (slack := 16) (by lia)
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  have hspan : t.regs.rdi.toBitVec.toNat + 6 ≤ x.src.top := (span_of_node hsrc2 hnd).2
  have hlenc : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have htc := hsrc2.top_le
  have hs2' : t.regs.rdi.toBitVec.toNat + 6 ≤ (x.img.us ++ x.sus).length := by lia
  have hge : x.img.us.length ≤ t.regs.rdi.toBitVec.toNat + 2 := by rw [hll]; lia
  have hf3' : f < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd f (by simp [Node.kids])
  have ha3' : a < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd a (by simp [Node.kids])
  simp only [Handle] at hf3' ha3'
  have hw1 : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack f a := Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsbrdi)
  obtain ⟨hfv, hav⟩ : (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 f ∧
      (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2 + 1) 0#32 = BitVec.ofNat 32 a :=
    u64At_pack hw1 (by lia) (by lia)
  have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hdv0 := ConLecheX86.F2.Prove.Cap16.GoTwo.decodeL_of_view2 hsrc hv
  have hds := ConLecheX86.Link.decodeL_isSome_of_view hsrc hv
  rw [hdv0] at hds
  have hfn : (x.src.node? f).isSome := node_of_decodeL ((opt2_isSome_iff _ _ _).1 hds).1
  have han : (x.src.node? a).isSome := node_of_decodeL ((opt2_isSome_iff _ _ _).1 hds).2
  have hfv' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 f := by
    rw [hbxN]; exact hfv
  have hav' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 a := by
    rw [hbxN]; exact hav
  have hbx3 : s.regs.rbx.toBitVec.toNat + 6 ≤ (x.img.us ++ x.sus).length := by rw [hbxN]; exact hs2'
  have hAW : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hiok hsa hsc
  rw [← h14, ← h15] at hsa
  rw [← h15] at hsc
  rw [← h14] at hva
  have h8v : (8 : BitVec 64).toNat = 8 := rfl
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest]
  rw [← h14, ← h15, ← hsp, area_top1 x.lo s.regs.rsp.toBitVec (by lia)]
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbxN]; exact hrdi32
  xrun hk
  rw [hfv', ofNat32_64 (by lia)]
  xcallHe hkid with x (frame := F)
  case hd => lia
  case hmem =>
    rw [← arena_join hll]
    simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hspN]; lia
  case hdf => xn hdf
  case hargs =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hiok, hvok, hwf, hsb32, hlr, hsok, hag, hlimsb, ?_, ?_, ?_, hpads, hma0⟩, ?_⟩
    · rw [hfN]; lia
    · rw [hfN]; intro _; exact ⟨by lia, hfn⟩
    · refine ⟨hfit.1, ?_⟩
      simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
    · rw [hfN]; lia
  case hacc =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsa, hva, hSAs.below (n := 8) (by lia), hsc⟩
  case hstk =>
    simp only [Reg64s.get64]
    exact (hSAs.below (n := 8) (by lia)).guard (slack := 0) (by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine Moved.wpS_open4 (fun st1 img1 vi1 sus1 hφ => ?_)
    obtain ⟨hp1, hok1, hvok1, hva1, hgr1, hlr1, hsok1, hag1, hdecl1, hnw1, hcz1, hpz1, hma1, hke1⟩ := hφ
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hiok hok1 hp1
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hsrc2 hke1 hfN (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hll1 : img1.us.length = x.img.limit := hlen1.trans hll
    have hav1 : (img1.us ++ sus1).getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 a :=
      (Moved.getD_keep hll hlen1 hke1' (Nat.le_trans hlimsb hsbrdi) (by rw [hbxN]; exact Nat.le_add_right _ _)).trans hav'
    have hjl : (img1.us ++ sus1).length = (x.img.us ++ x.sus).length := by
      rw [List.length_append, List.length_append, hlen1, hsl1]
    have hbx31 : s.regs.rbx.toBitVec.toNat + 6 ≤ (img1.us ++ sus1).length := by rw [hjl]; exact hbx3
    have hAW1 : RdOK s.regs.r15.toBitVec (4 * (img1.us ++ sus1).length) := by rw [hjl]; exact hAW
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom hsa hlen1 hgr1.tabs hgr1.keep
    have hva1' : V.acc s.regs.r14.toBitVec vi1 := hva1
    have p1 : PromotedW x.src x.st st1 x.sb f s'.regs.rax.toBitVec.toNat := by
      have h := hp1
      change PromotedW x.src x.st st1 x.sb (BitVec.ofNat 64 f).toNat s'.regs.rax.toBitVec.toNat at h
      rwa [hfN] at h
    obtain ⟨w1, e1, -⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts hwf p1
    have hl1 : img1.limit = x.img.limit := limit_ext hiok hok1 e1
    have hsc1 : ScratchAcc s.regs.r15.toBitVec img1.limit sus1 := by unfold ScratchAcc; rw [hl1, hsl1]; exact hsc
    rw [cells_join ({ x with sus := sus1 } : GoArgs V) _ _ img1 vi1 _ hll1]
    simp only [StoreRest, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    have hs8N : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, h8v]; lia
    have hs16N : (s.regs.rsp.toBitVec - 8 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
    rw [area_top1 x.lo (s.regs.rsp.toBitVec - 8) (by lia),
      area_top1 x.lo (s.regs.rsp.toBitVec - 8 - 8#64) (by lia)]
    xrun hk
    rw [hav1, ofNat32_64 (by lia)]
    xcallHe hkid with ({ x with st := st1, img := img1, vi := vi1, sus := sus1 } : GoArgs V) (frame := F2)
    case hd => lia
    case hmem =>
      rw [← arena_join (len_limit hok1)]
      simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj, sub16_8]
      xent
    case hal =>
      xnormt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]
      lia
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok1, hvok1, w1, hsb32, hlr1, hsok1, hag1, ?_, ?_, ?_, ?_, hpz1, by rw [hL1]; exact hma1⟩, ?_⟩
      · rw [hl1]; exact hlimsb
      · rw [haN]; lia
      · rw [haN]; intro _; exact ⟨by lia, han⟩
      · refine ⟨hfit.1, ?_⟩
        simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
      · rw [haN]; lia
    case hacc =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa1, hva1', stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia), hsc1⟩
    case hstk =>
      simp only [Reg64s.get64]
      exact (stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)).guard (slack := 0) (by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine Moved.wpS_open4 (fun st2 img2 vi2 sus2 hφ2 => ?_)
      obtain ⟨hp2, hok2, hvok2, hva2, hgr2, hlr2, hsok2, hag2, hdecl2, hnw2, hcz2, hpz2, hma2, hke2⟩ := hφ2
      have hL2 : img2.limit = x.img.limit := (Moved.kid_limit hok1 hok2 hp2).trans hL1
      have hma2 : Moved.Marks x.src st2 img1.limit x.sb x.old sus2 := hma2
      rw [hL1] at hma2
      change Moved.KeepFrom img1.limit _ sus1 sus2 at hke2
      rw [hL1] at hke2
      have hke2' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus2 := hke1'.trans (Moved.keep_kid hsrc2 hke2 haN (by assumption) (by rw [hnd]; rfl) (by assumption))
      have hsl2 : sus2.length = x.sus.length := hma2.len.trans hma0.len.symm
      simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
        StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs hgr2.keep
      have hva2' : V.acc s.regs.r14.toBitVec vi2 := hva2
      have p2 : PromotedW x.src st1 st2 x.sb a s2.regs.rax.toBitVec.toNat := by
        have h := hp2
        change PromotedW x.src st1 st2 x.sb (BitVec.ofNat 64 a).toNat s2.regs.rax.toBitVec.toNat at h
        rwa [haN] at h
      obtain ⟨w2, e2, k2⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts w1 p2
      have hl2 : img2.limit = img1.limit := limit_ext hok1 hok2 e2
      have hlim2 : img2.limit ≤ x.sb := by rw [hl2, hl1]; exact hlimsb
      have hnw12 : NwZero x.st st2 img2 := nwZero_kid hnw1 hnw2 e2 w1 hok1 hgr2
      have hcz12 : ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us x.st.top :=
        cz_kid hcz1 hcz2 w1 hok1 hgr2 w2 k2
      have hdecl12 : st2.decl = x.st.decl := hdecl2.trans hdecl1
      have hdv : x.src.decodeL t.regs.rdi.toBitVec.toNat = ConLecheX86.Model.opt2 ConLeche.Level.imax
          (x.src.decodeL f) (x.src.decodeL a) := ConLecheX86.F2.Prove.Cap16.GoTwo.decodeL_of_view2 hsrc hv
      obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeL_isSome_of_view hsrc hv)
      rw [hdv] at he0
      obtain ⟨ef, ea, hef, hea, -⟩ := ConLecheX86.Link.opt2_eq_some.1 he0
      have hf2 : st2.decodeL s'.regs.rax.toBitVec.toNat = some ef :=
        ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeL hag p1 e2 hef
      have ha2 : st2.decodeL s2.regs.rax.toBitVec.toNat = some ea :=
        ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeL (SrcBelow.SrcAgree.ext hag e1) p2 (Store.Ext.refl _) hea
      xrun hk
      xcallHe hmk.limax with (⟨st2, img2, vi2⟩ : MkArgs2 V) (frame := F3)
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkLIMaxVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        refine pts_region (v := s'.regs.rax.toBitVec) ?_
        xent
      case hal =>
        xnormt
        (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v])
        lia
      case hdf => xnormt; try rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkLIMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hok2, hvok2, ?_, ?_⟩
        · xnormt; rw [hf2]; rfl
        · xnormt; rw [ha2]; rfl
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkLIMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hsa2, hva2', trivial⟩
      case hstk =>
        simp only [Reg64s.get64]
        exact (stackArea_at hSAs (d := 8) (by lia)
          (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)).guard
          (slack := 0) (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)
      case hend =>
        intro ra' a' s'' hends hm'
        obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
        have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' :=
          ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.Store.mkLIMaxVC, mkVC2]
        refine wpS_open3 (fun st3 img3 vi3 hφ3 => ?_)
        obtain ⟨hmk3, hok3, hvok3, hva3, hgr3, hfw3, hpk3⟩ := hφ3
        have hmk3' : st2.mkLIMax2 s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
            some (s3.regs.rax.toBitVec.toNat, st3) := hmk3
        have hva3' : V.acc t.regs.r14.toBitVec vi3 := by
          have h : V.acc s.regs.r14.toBitVec vi3 := hva3
          rw [h14] at h; exact h
        have hP : Promoted x.src x.st st3 x.sb t.regs.rdi.toBitVec.toNat s3.regs.rax.toBitVec.toNat :=
          ConLecheX86.F2.Prove.Cap16.GoTwo.promoted_limax hsrc hv hwf hag p1 p2 hmk3'
        have hlr3 : LitResOK st3 x.lr :=
          ConLecheX86.F2.Prove.Cap16.GoLeafArms.litRes_intern (v := .l (.imax _ _)) hmk3' hlr2
        have hrax : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
        have hgr : Grow2 x.img img3 := Scratch.grow_trans (Scratch.grow_trans hgr1 hgr2) hgr3
        have h4 := done4 (x := x) (v' := .l (.imax _ _)) hmk3' w2 hok2 hgr3
          (fun _ => hfw3 2 (List.mem_singleton.mpr rfl))
          hsok2 hag2 hlim2 hdecl12 hnw12 hcz12 (fun ⟨_, _, hv⟩ => by cases hv) hpz2 hpk3 hma2 hke2'
        simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, SepProp.sepConj_emp]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xrun hk
        xcut GoCut.out
        · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrR, hlim⟩, ?_, ?_⟩
          all_goals first
            | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
        · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (goDone_intro ⟨hP, hok3, hvok3, hva3', hgr, hlr3, h4⟩)))) ?_
          have hm2 := Satisfies.mono (pts_region (a := s.regs.rsp.toBitVec - 16#64)
            (v := s'.regs.rax.toBitVec) (by xent)) hm
          simp only [GoArgs.cells, StoreCells2]
          rw [← hl1, ← h14, ← h15, ← hsp, area_top1 x.lo s.regs.rsp.toBitVec (by lia),
            area_top1 x.lo (s.regs.rsp.toBitVec - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
            sub8_8, area_top1 x.lo (s.regs.rsp.toBitVec - 16#64)
              (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub16_8']
          xsep hm2
        all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 4000000 in
theorem r_let {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n nw : Nat) (L : LoopCuts V)
    (hkid : (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid")) (hmk : Makers V)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (n + 1) nw L x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) (.arm 8) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hlim⟩, hbx, hnd⟩ := hpre
  obtain ⟨⟨hiok, hvok, hwf, hsb32, hlr, hsok, hag, hlimsb, hrdi32, hsbrdi, hrditop, hnode, hfit, hpads, hma0⟩, hn1⟩ :=
    id hargs
  obtain ⟨hsa, hva, hSA, hsc⟩ := id hacc
  have hnd' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 8 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd := hnd
  obtain ⟨nd, hnd, htag, hwh⟩ := hnd'
  obtain ⟨f, a, b, rfl⟩ := node_shape8 htag
  have hsrc2 : x.src.WF2 := hsok.1
  have hsrc : x.src.WF := hsrc2.toWF
  have hv : x.src.viewE? t.regs.rdi.toBitVec.toNat = some (.letE f a b) := ConLecheX86.Link.viewE_of_node hnd
  have hll : x.img.us.length = x.img.limit := len_limit hiok
  have hT := t.regs.rsp.toBitVec.isLt
  have hlolo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hSA.1
  have hslk : x.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hfit.1; simp only [ConLecheX86.Prove.F7.cStackSlack] at this; lia
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hSAs : StackArea x.lo s.regs.rsp.toBitVec := by
    rw [hsp]; exact hSA.below (n := 8) (by lia)
  obtain ⟨hsr2, hsw2⟩ := hSAs.guard (slack := 32) (by lia)
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx]
  have hspan : t.regs.rdi.toBitVec.toNat + 8 ≤ x.src.top := (span_of_node hsrc2 hnd).2
  have hlenc : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have htc := hsrc2.top_le
  have hs2' : t.regs.rdi.toBitVec.toNat + 8 ≤ (x.img.us ++ x.sus).length := by lia
  have hge : x.img.us.length ≤ t.regs.rdi.toBitVec.toNat + 2 := by rw [hll]; lia
  have hf3' : f < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd f (by simp [Node.kids])
  have ha3' : a < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd a (by simp [Node.kids])
  have hb3' : b < t.regs.rdi.toBitVec.toNat := hsrc.kids_lt hnd b (by simp [Node.kids])
  simp only [Handle] at hf3' ha3' hb3'
  obtain ⟨hw1, hw3⟩ : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2) = pack f a ∧
      u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 6) = pack b 0 := Moved.fields_of_src hsok hnd hwh hll (Nat.le_trans hlimsb hsbrdi)
  obtain ⟨hfv, hav⟩ : (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 f ∧
      (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2 + 1) 0#32 = BitVec.ofNat 32 a :=
    u64At_pack hw1 (by lia) (by lia)
  have hbv : (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 6) 0#32 = BitVec.ofNat 32 b :=
    (u64At_pack hw3 (by lia) (by lia)).1
  have hfN : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have haN : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hbN : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hfv' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 f := by
    rw [hbxN]; exact hfv
  have hav' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 a := by
    rw [hbxN]; exact hav
  have hbv' : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 6) 0#32 = BitVec.ofNat 32 b := by
    rw [hbxN]; exact hbv
  have hbx3 : s.regs.rbx.toBitVec.toNat + 8 ≤ (x.img.us ++ x.sus).length := by rw [hbxN]; exact hs2'
  have hdv0 : x.src.decodeE t.regs.rdi.toBitVec.toNat = ConLecheX86.Model.opt3 ConLeche.Expr.letE
      (x.src.decodeE f) (x.src.decodeE a) (x.src.decodeE b) := ConLecheX86.Link.decodeE_of_view hsrc hv
  have hds := ConLecheX86.Link.decodeE_isSome_of_view hsrc hv
  rw [hdv0] at hds
  have hfn : (x.src.node? f).isSome := node_of_decodeE ((opt3_isSome_iff _ _ _ _).1 hds).1
  have han : (x.src.node? a).isSome := node_of_decodeE ((opt3_isSome_iff _ _ _ _).1 hds).2.1
  have hbn : (x.src.node? b).isSome := node_of_decodeE ((opt3_isSome_iff _ _ _ _).1 hds).2.2
  have hAW : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hiok hsa hsc
  rw [← h14, ← h15] at hsa
  rw [← h15] at hsc
  rw [← h14] at hva
  have h8v : (8 : BitVec 64).toNat = 8 := rfl
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest]
  rw [← h14, ← h15, ← hsp, area_top1 x.lo s.regs.rsp.toBitVec (by lia)]
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbxN]; exact hrdi32
  xrun hk
  rw [hfv', ofNat32_64 (by lia)]
  xcallHe hkid with x (frame := F)
  case hd => lia
  case hmem =>
    rw [← arena_join hll]
    simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; rw [hspN]; lia
  case hdf => xn hdf
  case hargs =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hiok, hvok, hwf, hsb32, hlr, hsok, hag, hlimsb, ?_, ?_, ?_, hpads, hma0⟩, ?_⟩
    · rw [hfN]; lia
    · rw [hfN]; intro _; exact ⟨by lia, hfn⟩
    · refine ⟨hfit.1, ?_⟩
      simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
    · rw [hfN]; lia
  case hacc =>
    simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsa, hva, hSAs.below (n := 8) (by lia), hsc⟩
  case hstk =>
    simp only [Reg64s.get64]
    exact (hSAs.below (n := 8) (by lia)).guard (slack := 0) (by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    refine Runs.done (Or.inl (go_end hg ?_))
    repeat (replace hm' := any_absorb hm')
    exact hm'
  case hret =>
    intro s' hres
    refine Moved.wpS_open4 (fun st1 img1 vi1 sus1 hφ => ?_)
    obtain ⟨hp1, hok1, hvok1, hva1, hgr1, hlr1, hsok1, hag1, hdecl1, hnw1, hcz1, hpz1, hma1, hke1⟩ := hφ
    have hL1 : img1.limit = x.img.limit := Moved.kid_limit hiok hok1 hp1
    have hke1' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus1 := Moved.keep_kid hsrc2 hke1 hfN (by assumption) (by rw [hnd]; rfl) (by assumption)
    have hsl1 : sus1.length = x.sus.length := hma1.len.trans hma0.len.symm
    have hlen1 : img1.us.length = x.img.us.length := hgr1.len
    have hll1 : img1.us.length = x.img.limit := hlen1.trans hll
    have hav1 : (img1.us ++ sus1).getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 a :=
      (Moved.getD_keep hll hlen1 hke1' (Nat.le_trans hlimsb hsbrdi) (by rw [hbxN]; exact Nat.le_add_right _ _)).trans hav'
    have hjl : (img1.us ++ sus1).length = (x.img.us ++ x.sus).length := by
      rw [List.length_append, List.length_append, hlen1, hsl1]
    have hbx31 : s.regs.rbx.toBitVec.toNat + 8 ≤ (img1.us ++ sus1).length := by rw [hjl]; exact hbx3
    have hbv1 : (img1.us ++ sus1).getD (s.regs.rbx.toBitVec.toNat + 6) 0#32 = BitVec.ofNat 32 b :=
      (Moved.getD_keep hll hlen1 hke1' (Nat.le_trans hlimsb hsbrdi) (by rw [hbxN]; exact Nat.le_add_right _ _)).trans hbv'
    have hAW1 : RdOK s.regs.r15.toBitVec (4 * (img1.us ++ sus1).length) := by rw [hjl]; exact hAW
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 := StoreAcc2.of_geom hsa hlen1 hgr1.tabs hgr1.keep
    have hva1' : V.acc s.regs.r14.toBitVec vi1 := hva1
    have p1 : PromotedW x.src x.st st1 x.sb f s'.regs.rax.toBitVec.toNat := by
      have h := hp1
      change PromotedW x.src x.st st1 x.sb (BitVec.ofNat 64 f).toNat s'.regs.rax.toBitVec.toNat at h
      rwa [hfN] at h
    obtain ⟨w1, e1, -⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts hwf p1
    have hl1 : img1.limit = x.img.limit := limit_ext hiok hok1 e1
    have hsc1 : ScratchAcc s.regs.r15.toBitVec img1.limit sus1 := by unfold ScratchAcc; rw [hl1, hsl1]; exact hsc
    rw [cells_join ({ x with sus := sus1 } : GoArgs V) _ _ img1 vi1 _ hll1]
    simp only [StoreRest, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    have hs8N : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, h8v]; lia
    have hs16N : (s.regs.rsp.toBitVec - 8 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
    rw [area_top1 x.lo (s.regs.rsp.toBitVec - 8) (by lia),
      area_top1 x.lo (s.regs.rsp.toBitVec - 8 - 8#64) (by lia)]
    xrun hk
    rw [hav1, ofNat32_64 (by lia)]
    xcallHe hkid with ({ x with st := st1, img := img1, vi := vi1, sus := sus1 } : GoArgs V) (frame := F2)
    case hd => lia
    case hmem =>
      rw [← arena_join (len_limit hok1)]
      simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj, sub16_8]
      xent
    case hal =>
      xnormt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]
      lia
    case hdf => xnormt; try rfl
    case hargs =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok1, hvok1, w1, hsb32, hlr1, hsok1, hag1, ?_, ?_, ?_, ?_, hpz1, by rw [hL1]; exact hma1⟩, ?_⟩
      · rw [hl1]; exact hlimsb
      · rw [haN]; lia
      · rw [haN]; intro _; exact ⟨by lia, han⟩
      · refine ⟨hfit.1, ?_⟩
        simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
      · rw [haN]; lia
    case hacc =>
      simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa1, hva1', stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia), hsc1⟩
    case hstk =>
      simp only [Reg64s.get64]
      exact (stackArea_at hSAs (d := 24) (by lia)
        (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)).guard (slack := 0) (by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
        ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      refine Runs.done (Or.inl (go_end hg ?_))
      repeat (replace hm' := any_absorb hm')
      exact hm'
    case hret =>
      intro s2 hres2
      refine Moved.wpS_open4 (fun st2 img2 vi2 sus2 hφ2 => ?_)
      obtain ⟨hp2, hok2, hvok2, hva2, hgr2, hlr2, hsok2, hag2, hdecl2, hnw2, hcz2, hpz2, hma2, hke2⟩ := hφ2
      have hL2 : img2.limit = x.img.limit := (Moved.kid_limit hok1 hok2 hp2).trans hL1
      have hma2 : Moved.Marks x.src st2 img1.limit x.sb x.old sus2 := hma2
      rw [hL1] at hma2
      change Moved.KeepFrom img1.limit _ sus1 sus2 at hke2
      rw [hL1] at hke2
      have hke2' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus2 := hke1'.trans (Moved.keep_kid hsrc2 hke2 haN (by assumption) (by rw [hnd]; rfl) (by assumption))
      have hsl2 : sus2.length = x.sus.length := hma2.len.trans hma0.len.symm
      have hlen2 : img2.us.length = img1.us.length := hgr2.len
      have hll2 : img2.us.length = img1.limit := hlen2.trans (len_limit hok1)
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [cells_join ({ x with st := st1, img := img1, vi := vi1, sus := sus2 } : GoArgs V) _ _ img2 vi2 _ hll2]
      simp only [StoreRest]
      rw [memRegion_zero, SepProp.emp_sepConj]
      have hs24N : (s.regs.rsp.toBitVec - 16#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
      have hs32N : (s.regs.rsp.toBitVec - 16#64 - 8 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 32 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
      rw [area_top1 x.lo (s.regs.rsp.toBitVec - 16#64 - 8) (by lia),
        area_top1 x.lo (s.regs.rsp.toBitVec - 16#64 - 8 - 8#64) (by lia)]
      have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 := StoreAcc2.of_geom hsa1 hlen2 hgr2.tabs hgr2.keep
      have hva2' : V.acc s.regs.r14.toBitVec vi2 := hva2
      have hbv2 : (img2.us ++ sus2).getD (s.regs.rbx.toBitVec.toNat + 6) 0#32 = BitVec.ofNat 32 b :=
        (Moved.getD_keep hll (hlen2.trans hlen1) hke2' (Nat.le_trans hlimsb hsbrdi) (by rw [hbxN]; exact Nat.le_add_right _ _)).trans hbv'
      have hjl2 : (img2.us ++ sus2).length = (img1.us ++ sus1).length := by
        rw [List.length_append, List.length_append, hlen2, hsl2, hsl1]
      have hbx32' : s.regs.rbx.toBitVec.toNat + 8 ≤ (img2.us ++ sus2).length := by rw [hjl2]; exact hbx31
      have hAW2 : RdOK s.regs.r15.toBitVec (4 * (img2.us ++ sus2).length) := by rw [hjl2]; exact hAW1
      have p2 : PromotedW x.src st1 st2 x.sb a s2.regs.rax.toBitVec.toNat := by
        have h := hp2
        change PromotedW x.src st1 st2 x.sb (BitVec.ofNat 64 a).toNat s2.regs.rax.toBitVec.toNat at h
        rwa [haN] at h
      obtain ⟨w2, e2, k2⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts w1 p2
      have hl2 : img2.limit = img1.limit := limit_ext hok1 hok2 e2
      have hlim2 : img2.limit ≤ x.sb := by rw [hl2, hl1]; exact hlimsb
      have hsc2 : ScratchAcc s.regs.r15.toBitVec img2.limit sus2 := by unfold ScratchAcc; rw [hl2, hl1, hsl2]; exact hsc
      have hnw12 : NwZero x.st st2 img2 := nwZero_kid hnw1 hnw2 e2 w1 hok1 hgr2
      have hcz12 : ConLecheX86.F2.Flush.Promote.CacheZero2 st2 img2.us x.st.top := cz_kid hcz1 hcz2 w1 hok1 hgr2 w2 k2
      have hdecl12 : st2.decl = x.st.decl := hdecl2.trans hdecl1
      xrun hk
      rw [hbv2, ofNat32_64 (by lia)]
      xcallHe hkid with ({ x with st := st2, img := img2, vi := vi2, sus := sus2 } : GoArgs V) (frame := F3)
      case hd => lia
      case hmem =>
        rw [← arena_join (len_limit hok2)]
        simp only [kidBelow, kidC, goC, GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj,
          sub32_8]
        xent
      case hal =>
        xnormt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]
        lia
      case hdf => xnormt; try rfl
      case hargs =>
        simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨hok2, hvok2, w2, hsb32, hlr2, hsok2, hag2, hlim2, ?_, ?_, ?_, hpz2, by rw [hL2]; exact hma2⟩, ?_⟩
        · rw [hbN]; lia
        · rw [hbN]; intro _; exact ⟨by lia, hbn⟩
        · refine ⟨hfit.1, ?_⟩
          simp only [needKid, Nat.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia
        · rw [hbN]; lia
      case hacc =>
        simp only [kidBelow, kidC, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hsa2, hva2', stackArea_at hSAs (d := 40) (by lia)
          (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia), hsc2⟩
      case hstk =>
        simp only [Reg64s.get64]
        exact (stackArea_at hSAs (d := 40) (by lia)
          (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)).guard (slack := 0) (by
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]; lia)
      case hend =>
        intro ra' a' s'' hends hm'
        have hg := ConLecheX86.Prove.Exit.GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
          ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
        refine Runs.done (Or.inl (go_end hg ?_))
        repeat (replace hm' := any_absorb hm')
        exact hm'
      case hret =>
        intro s3 hres3
        refine Moved.wpS_open4 (fun st3 img3 vi3 sus3 hφ3 => ?_)
        obtain ⟨hp3, hok3, hvok3, hva3, hgr3, hlr3, hsok3, hag3, hdecl3, hnw3, hcz3, hpz3, hma3, hke3⟩ := hφ3
        have hL3 : img3.limit = x.img.limit := (Moved.kid_limit hok2 hok3 hp3).trans hL2
        have hma3 : Moved.Marks x.src st3 img2.limit x.sb x.old sus3 := hma3
        rw [hL2] at hma3
        change Moved.KeepFrom img2.limit _ sus2 sus3 at hke3
        rw [hL2] at hke3
        have hke3' : Moved.KeepFrom x.img.limit t.regs.rdi.toBitVec.toNat x.sus sus3 := hke2'.trans (Moved.keep_kid hsrc2 hke3 hbN (by assumption) (by rw [hnd]; rfl) (by assumption))
        have hsl3 : sus3.length = x.sus.length := hma3.len.trans hma0.len.symm
        simp only [GoArgs.cells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        have hlen3 : img3.us.length = img2.us.length := hgr3.len
        have hsa3 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img3 :=
          StoreAcc2.of_geom hsa2 hlen3 hgr3.tabs hgr3.keep
        have hva3' : V.acc s.regs.r14.toBitVec vi3 := hva3
        have p3 : PromotedW x.src st2 st3 x.sb b s3.regs.rax.toBitVec.toNat := by
          have h := hp3
          change PromotedW x.src st2 st3 x.sb (BitVec.ofNat 64 b).toNat s3.regs.rax.toBitVec.toNat at h
          rwa [hbN] at h
        obtain ⟨w3, e3, k3⟩ := ConLecheX86.F2.Prove.Cap16.GoTwo.kid_facts w2 p3
        have hl3 : img3.limit = img2.limit := limit_ext hok2 hok3 e3
        have hlim3 : img3.limit ≤ x.sb := by rw [hl3]; exact hlim2
        have hnw123 : NwZero x.st st3 img3 := nwZero_kid hnw12 hnw3 e3 w2 hok2 hgr3
        have hcz123 : ConLecheX86.F2.Flush.Promote.CacheZero2 st3 img3.us x.st.top := cz_kid hcz12 hcz3 w2 hok2 hgr3 w3 k3
        have hdecl123 : st3.decl = x.st.decl := hdecl3.trans hdecl12
        have hdv : x.src.decodeE t.regs.rdi.toBitVec.toNat = ConLecheX86.Model.opt3 ConLeche.Expr.letE
            (x.src.decodeE f) (x.src.decodeE a) (x.src.decodeE b) := ConLecheX86.Link.decodeE_of_view hsrc hv
        obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hsrc hv)
        rw [hdv] at he0
        obtain ⟨ef, ea, eb, hef, hea, heb, -⟩ := ConLecheX86.Link.opt3_eq_some.1 he0
        have hf3d : st3.decodeE s'.regs.rax.toBitVec.toNat = some ef :=
          ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeE hag p1 (e2.trans e3) hef
        have ha3d : st3.decodeE s2.regs.rax.toBitVec.toNat = some ea :=
          ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeE (SrcBelow.SrcAgree.ext hag e1) p2 e3 hea
        have hb3d : st3.decodeE s3.regs.rax.toBitVec.toNat = some eb :=
          ConLecheX86.F2.Prove.Cap16.GoTwo.kid_decodeE (SrcBelow.SrcAgree.ext (SrcBelow.SrcAgree.ext hag e1) e2) p3
            (Store.Ext.refl _) heb
        xrun hk
        xcallHe hmk.letE with (⟨st3, img3, vi3⟩ : MkArgs2 V) (frame := F4)
        case hd => lia
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero, SepProp.emp_sepConj]
          refine pts_region (v := s'.regs.rax.toBitVec) ?_
          xent
        case hal =>
          xnormt
          (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v])
          lia
        case hdf => xnormt; try rfl
        case hargs =>
          simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hok3, hvok3, ?_, ?_, ?_⟩
          · xnormt; rw [hf3d]; rfl
          · xnormt; rw [ha3d]; rfl
          · xnormt; rw [hb3d]; rfl
        case hacc =>
          simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hsa3, hva3', trivial⟩
        case hstk =>
          simp only [Reg64s.get64]
          exact (stackArea_at hSAs (d := 8) (by lia)
            (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)).guard
            (slack := 0) (by (try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h8v]); lia)
        case hend =>
          intro ra' a' s'' hends hm'
          obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
          have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s'' :=
            ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
              ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
          refine Runs.done (Or.inl (go_end hg ?_))
          repeat (replace hm' := any_absorb hm')
          exact hm'
        case hret =>
          intro s4 _
          simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2]
          refine wpS_open3 (fun st4 img4 vi4 hφ4 => ?_)
          obtain ⟨hmk4, hok4, hvok4, hva4, hgr4, hfw4, hpk4⟩ := hφ4
          have hmk4' : st3.mkLetE2 s'.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat
              s3.regs.rax.toBitVec.toNat = some (s4.regs.rax.toBitVec.toNat, st4) := hmk4
          have hva4' : V.acc t.regs.r14.toBitVec vi4 := by
            have h : V.acc s.regs.r14.toBitVec vi4 := hva4
            rw [h14] at h; exact h
          have hP : Promoted x.src x.st st4 x.sb t.regs.rdi.toBitVec.toNat s4.regs.rax.toBitVec.toNat :=
            ConLecheX86.F2.Prove.Cap16.GoTwo.promoted_let hsrc hv hwf hag p1 p2 p3 hmk4'
          have hlr4 : LitResOK st4 x.lr :=
            ConLecheX86.F2.Prove.Cap16.GoLeafArms.litRes_intern (v := .e (.letE _ _ _)) hmk4' hlr3
          have hrax : s4.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
          have hgr : Grow2 x.img img4 := Scratch.grow_trans (Scratch.grow_trans (Scratch.grow_trans hgr1 hgr2) hgr3) hgr4
          have h4 := done4 (x := x) (v' := .e (.letE _ _ _)) hmk4' w3 hok3 hgr4
            (fun _ => by first | exact hfw4 2 (List.mem_singleton.mpr rfl) | exact hfw4 2 (by simp) | exact hfw4)
            hsok3 hag3 hlim3 hdecl123 hnw123 hcz123 (fun ⟨_, _, hv⟩ => by cases hv) hpz3 hpk4 hma3 hke3'
          simp only [StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, SepProp.sepConj_emp]
          rw [memRegion_zero, SepProp.emp_sepConj]
          xrun hk
          xcut GoCut.out
          · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrR, hlim⟩, ?_, ?_⟩
            all_goals first
              | assumption | rfl | exact hkept | (xnormt; first | assumption | rfl | exact hkept) | lia
          · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
              (goDone_intro ⟨hP, hok4, hvok4, hva4', hgr, hlr4, h4⟩)))) ?_
            have hm2 := Satisfies.mono (pts_region (a := s.regs.rsp.toBitVec - 16#64)
              (v := s'.regs.rax.toBitVec) (by xent)) hm
            have hm3 := Satisfies.mono (pts_region (a := s.regs.rsp.toBitVec - 24#64)
              (v := s2.regs.rax.toBitVec) (by xent)) hm2
            have hm4 := Satisfies.mono (pts_region (a := s.regs.rsp.toBitVec - 32#64)
              (v := s2.regs.rax.toBitVec) (by xent)) hm3
            simp only [GoArgs.cells, StoreCells2]
            rw [← hl1, ← hl2, ← h14, ← h15, ← hsp, area_top1 x.lo s.regs.rsp.toBitVec (by lia),
              area_top1 x.lo (s.regs.rsp.toBitVec - 8#64)
                (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
              sub8_8, area_top1 x.lo (s.regs.rsp.toBitVec - 16#64)
                (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub16_8',
              area_top1 x.lo (s.regs.rsp.toBitVec - 24#64)
                (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub24_8',
              area_top1 x.lo (s.regs.rsp.toBitVec - 32#64)
                (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), sub32_8']
            xsep hm4
          all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

abbrev GoRegion (V : Tables2) (Ls : Nat → LoopCuts V) (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (c : GoCut) : Prop :=
  (cuts V (n + 1) (2 ^ 32) (Ls (n + 1)) x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) c

/-- The Meets of `cap_promote_kid` for the handles below `n`. -/
abbrev KidB (V : Tables2) (n : Nat) : Prop :=
  (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid")

abbrev Two (V : Tables2) (Ls : Nat → LoopCuts V) : Prop :=
  ∀ n, KidB V n → ∀ x R ra t,
    GoRegion V Ls n x R ra t (.arm 5) ∧ GoRegion V Ls n x R ra t (.arm 6) ∧ GoRegion V Ls n x R ra t (.arm 7) ∧
    GoRegion V Ls n x R ra t (.arm 8) ∧ GoRegion V Ls n x R ra t (.arm 18) ∧ GoRegion V Ls n x R ra t (.arm 19)

/-- **go-two in the form `Two V`**. -/
theorem two_built (V : Tables2) {k : Nat} (hk : XInfixAt code k) (hmk : Makers V) (Ls : Nat → LoopCuts V) :
    Two V Ls :=
  fun n hkid x R ra t =>
    ⟨r_app hk V n _ _ hkid hmk x R ra t, r_lam hk V n _ _ hkid hmk x R ra t,
     r_pi hk V n _ _ hkid hmk x R ra t, r_let hk V n _ _ hkid hmk x R ra t,
     r_lmax hk V n _ _ hkid hmk x R ra t, r_limax hk V n _ _ hkid hmk x R ra t⟩

end ConLecheX86.F2.Prove.Cap16.GoTwoArms
