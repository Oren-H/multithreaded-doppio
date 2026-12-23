import ConLecheX86.F2.Prove.F7.Infer.GuardOpened
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel KeptLbv)

namespace ConLecheX86.F2.Prove.F7.Infer.Guard
open_if_ns ConLecheX86.Prove.F7.Infer.Guard ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open ConLecheX86.Prove.F7.Infer

namespace Fast

open ConLecheX86.F2.Prove.F5.Read

/-! ## Small lemmas -/

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- Two owned regions overlap nowhere: a byte of the first is not in the second. -/
theorem region_disj {a lo : BitVec 64} {i N : Nat} {X : SepProp} {h : Heap}
    (hh : (memRegion a i ∗ (memRegion lo N ∗ X)).holds h) (hi : 0 < i) (hin : InRegion lo N a) : False := by
  obtain ⟨h1, h23, hd, -, ⟨f, hf⟩, ⟨h2, h3, -, rfl, ⟨g, hg⟩, -⟩⟩ := hh
  have hf' : h1 = regionHeap a i f := hf
  have hg' : h2 = regionHeap lo N g := hg
  have ha : InRegion a i a := by unfold InRegion; simp only [BitVec.sub_self, BitVec.toNat_zero]; exact hi
  have := hd.1 a
  rw [hf', hg'] at this
  simp only [Heap.CellDisjoint, regionHeap, Heap.union, ha, hin, ite_true, Option.some_or] at this
  rcases this with h | h | ⟨b, h, -⟩ <;> cases h

/-- The bytes `gZ` are below `2^38` for `nP, i < 2^32`. -/
theorem gZ_lt {nP i : Nat} (hn : nP < 2 ^ 32) (hi : i < 2 ^ 32) : gZ nP i < 2 ^ 38 := by
  unfold gZ; omega

/-- **The buffer does not wrap**: the return cell at `t.rsp` and the stack area `[lo, bp)` are apart, so
`bp = t.rsp - 88 - gZ` as numbers. -/
theorem nowrap {m : DataMem} {r lo bp v : BitVec 64} {Z : Nat} {X : SepProp}
    (hm : m ⊨ (r ↦₆₄ v) ∗ (memRegion lo (bp.toNat - lo.toNat) ∗ X)) (hlo : lo.toNat ≤ r.toNat)
    (hbp : bp = r - 88#64 - BitVec.ofNat 64 Z) (hZ : Z < 2 ^ 38) : bp.toNat + 88 + Z = r.toNat := by
  have hr := r.isLt
  have hbn : bp.toNat = (r.toNat + (2 ^ 64 - 88) + (2 ^ 64 - Z)) % 2 ^ 64 := by
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rcases Nat.lt_or_ge r.toNat (88 + Z) with hlt | hge
  · exfalso
    have hbig : bp.toNat = r.toNat + 2 ^ 64 - 88 - Z := by omega
    obtain ⟨h, hh, -⟩ := hm
    have hh' : (memRegion r 8 ∗ (memRegion lo (bp.toNat - lo.toNat) ∗ X)).holds h :=
      (sepConj_mono_left (pointsTo64_memRegion r v)) h hh
    refine region_disj hh' (by decide) ?_
    unfold InRegion
    simp only [BitVec.toNat_sub]
    omega
  · omega

/-- The spare bytes at `48(%rbp)` split at the residual's word `56(%rbp)`. -/
theorem split48 (b : BitVec 64) (i : Nat) (hi : i < 2 ^ 32) :
    memRegion (b + 48#64) (32 + 16 * i) =
      memRegion (b + 48#64) 8 ∗ (memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) (16 + 16 * i)) := by
  rw [show 32 + 16 * i = 8 + (8 + (16 + 16 * i)) by omega, memRegion_split _ 8 _ (by omega),
    memRegion_split _ 8 _ (by omega)]
  have e1 : b + 48#64 + BitVec.ofNat 64 8 = b + 56#64 := by bv_omega
  have e2 : b + 56#64 + BitVec.ofNat 64 8 = b + 64#64 := by bv_omega
  rw [e1, e2]

theorem bv_of_toNat {v : BitVec 64} {n : Nat} (h : v.toNat = n) : v = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h]
  exact (Nat.mod_eq_of_lt v.isLt).symm

/-- `n` u32 cells are `4 n` bytes. -/
theorem words32_region : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, hk => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 _ (by simp at hk; omega)]
    refine sepConj_mono (hent_leaf (hpick_region_of_pts32 (F := emp) (by
      rw [sepConj_emp]; exact SepProp.entails_refl _))) ?_
    exact words32_region vs (a + 4#64) (by simp at hk; omega)

/-- The store's and the view's cells besides the arena. -/
def KRest (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗
    V.keptCells S B x.kept

theorem KCells_eq (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRest V S B x := by
  simp only [KCells, StoreCells2, KRest, sepConj_assoc]

/-- `KRest` with LBV's table carved out of the kept cells. -/
def KRestLbv [XHost] (V : KView) (L2 : Lim2) (KR : KeptKRel L2 V) (L : KeptLbv L2 V KR) (S B : BitVec 64) (x : KImg V) :
    SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗
    (ConLecheX86.Prove.Kept.XCells S (KR.xi x.kept) ∗ ConLecheX86.Prove.Kept.PairCells S (KR.pi x.kept) ∗
      ConLecheX86.Prove.Kept.LGCells S (KR.li x.kept) ∗ T1MCells S (KR.t1m x.kept) ∗ T2MCells S (KR.t2m x.kept) ∗
      L.krest S B x.kept)

/-- The table comes out of `KRest`: two equations of the view's own cells, so no word is owned twice. -/
theorem KRest_split [XHost] (V : KView) (L2 : Lim2) (KR : KeptKRel L2 V) (L : KeptLbv L2 V KR) (S B : BitVec 64) (x : KImg V) :
    KRest V S B x = ((L.lbvI x.kept).cells S ∗ KRestLbv V L2 KR L S B x) := by
  simp only [KRest, KRestLbv, KR.cells, L.cells]
  simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]

/-- The table goes back in: at the image whose kept tables hold the new words (`L.back`'s `k'`), the four other
groups and the frame `krest` are the same, and LBV's image is the same base with those words. -/
theorem KRest_join [XHost] (V : KView) (L2 : Lim2) (KR : KeptKRel L2 V) (L : KeptLbv L2 V KR) (S B : BitVec 64) (x x' : KImg V)
    (ws' : List (BitVec 64)) (himg : x'.img = x.img) (htv : x'.tv = x.tv) (henv : x'.env = x.env)
    (hhs : x'.hs = x.hs) (hlbv : L.lbvI x'.kept = ⟨(L.lbvI x.kept).base, ws'⟩)
    (hxi : KR.xi x'.kept = KR.xi x.kept) (hpi : KR.pi x'.kept = KR.pi x.kept)
    (hli : KR.li x'.kept = KR.li x.kept) (ht1 : KR.t1m x'.kept = KR.t1m x.kept)
    (ht2 : KR.t2m x'.kept = KR.t2m x.kept) (hkrest : ∀ S B, L.krest S B x'.kept = L.krest S B x.kept) :
    KRest V S B x' = (LbvImg.cells ⟨(L.lbvI x.kept).base, ws'⟩ S ∗ KRestLbv V L2 KR L S B x) := by
  simp only [KRest, KRestLbv, himg, htv, henv, hhs, KR.cells, L.cells, hlbv, hxi, hpi, hli, ht1, ht2, hkrest]
  simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]

theorem kept_at [XHost] (V : KView) (L2 : Lim2) (KR : KeptKRel L2 V) (L : KeptLbv L2 V KR) {fe : EnvV} {x : KImg V} {σ : RState}
    {S B : BitVec 64} {yx : KImg V} (hrep : KRep V fe x σ) (hacc : KAcc V S B x) (hgeo : KGeom V yx x)
    (ws : List (BitVec 64)) (hlen : ws.length = lbvWords)
    (hok : LbvImg.OK ⟨(L.lbvI x.kept).base, ws⟩ σ.store) :
    ∃ k : V.Kept, KRep V fe { x with kept := k } σ ∧ KGeom V yx { x with kept := k } ∧
      KAcc V S B { x with kept := k } ∧
      ∀ S' B', KRest V S' B' { x with kept := k } =
        (LbvImg.cells ⟨(L.lbvI x.kept).base, ws⟩ S' ∗ KRestLbv V L2 KR L S' B' x) := by
  obtain ⟨k, hkOK, hkGeom, hkXi, hkPi, hkLi, hkT1, hkT2, hkLbv, hkKrest⟩ := L.back ws hrep.2.2.2.2 hlen hok
  exact ⟨k, ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hkOK⟩,
    ⟨hgeo.1, hgeo.2.1, hgeo.2.2.1, hgeo.2.2.2.1, V.keptGeom_trans hgeo.2.2.2.2 hkGeom⟩,
    ⟨hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1, V.keptGeom_acc hkGeom hacc.2.2.2.2⟩,
    fun S' B' =>
      KRest_join V L2 KR L S' B' x { x with kept := k } ws rfl rfl rfl rfl hkLbv hkXi hkPi hkLi hkT1 hkT2 hkKrest⟩

/-- **The weak form is a universal quantifier on the memory side**: a `wpS` whose memory may hold the table with
ANY admissible words is the `wpS` for each such list. This is what lets the proof name the words it has
(`li := ⟨base, ws⟩`) although the loop head does not, and it is sound because `wpS _ _ _ _ M` is literally
"for every memory with `M`", so an existential in `M` becomes a `∀` in front. The same
one-liner stands in four F11 files; this is this cone's copy. -/
theorem wpS_sepExists [XHost] {α : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : α → SepProp}
    (h : ∀ x, wpS p Q E s (P x).Satisfies) : wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

/-- A pure fact in front of the memory assertion is a hypothesis of the proof. -/
theorem wpS_pureL [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- The witness side: a memory holding the table with the words it HAS holds it with some admissible words. -/
theorem mem_any [XHost] {α : Type} {φ : α → Prop} {P : α → SepProp} {m : DataMem} (x : α) (hφ : φ x)
    (h : m ⊨ P x) : m ⊨ ∃∗ y, ⌜φ y⌝ ∗ P y :=
  SepProp.Satisfies.mono
    (SepProp.entails_trans (SepProp.pure_intro hφ) (sepExists_intro (P := fun y => ⌜φ y⌝ ∗ P y) x)) h

/-- A memory that satisfies `∃∗ x, P x` satisfies `P x` for some `x`. -/
theorem satisfies_sepExists [XHost] {α : Sort _} {P : α → SepProp} {m : DataMem} (h : m ⊨ ∃∗ x, P x) :
    ∃ x, m ⊨ P x := by
  obtain ⟨hp, ⟨x, hx⟩, hk⟩ := h
  exact ⟨x, hp, hx, hk⟩

/-- A memory that satisfies `⌜φ⌝ ∗ P` witnesses `φ` and satisfies `P`. -/
theorem satisfies_pureL [XHost] {φ : Prop} {P : SepProp} {m : DataMem} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨hh, hQ, hk⟩ := h
  simp only [pure_sepConj] at hQ
  exact ⟨hQ.1, hh, hQ.2, hk⟩

/-- **The weak table inside a frame is the table at SOME admissible words, with the frame**: the existential and
its two pure facts move out past everything the caller holds beside the table. This is `post_eq` one step
further on, and it is what turns the memory a lending leaves behind into a memory with definite words. -/
theorem any_out [XHost] (F : SepProp) (base : BitVec 64) (st : Store) (S : BitVec 64) :
    LAny base st S ∗ F =
      ∃∗ ws' : List (BitVec 64), ⌜ws'.length = lbvWords ∧ LbvImg.OK ⟨base, ws'⟩ st⌝ ∗
        (LbvImg.cells ⟨base, ws'⟩ S ∗ F) := by
  unfold LAny
  simp only [sepExists_sepConj_left, sepConj_assoc]

/-- The one step every branch after a lending takes: name the words the callee left, with their two facts. The
table stands FIRST here and everything else is the frame `F`, because that is the shape a caller can always
reach with one `xent` (the stepping tactics leave the memory in whatever order the code produced). -/
theorem any_split [XHost] {F : SepProp} {base S : BitVec 64} {st : Store} {m : DataMem}
    (hm : m ⊨ LAny base st S ∗ F) :
    ∃ ws' : List (BitVec 64), ws'.length = lbvWords ∧ LbvImg.OK ⟨base, ws'⟩ st ∧
      m ⊨ LbvImg.cells ⟨base, ws'⟩ S ∗ F := by
  rw [any_out] at hm
  obtain ⟨ws', hm1⟩ := satisfies_sepExists hm
  obtain ⟨⟨hl, ho⟩, hm2⟩ := satisfies_pureL hm1
  exact ⟨ws', hl, ho, hm2⟩

theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨-, -, h2, hle, h32⟩ := live_facts2 hok hv
  have hu : 3 ≤ (Node.e e).units := by
    unfold Node.units; split
    · omega
    · have := two_le_words (Node.e e); omega
  have := hok.wf2.cap_le
  have := hok.arena.len
  refine ⟨by omega, by omega, by omega, by omega, h32⟩

/-- The zero-extended low byte of a live node's header unit is its tag. -/
theorem tag_val {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  exact tagXu ht (by cases e <;> simp [tagOf])

theorem tag_ne7 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (h7 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 7#32) = false) :
    ∀ a b, v ≠ .forallE a b := by
  rw [tag_val har hv] at h7
  intro a b he; subst he; simp [tagOf] at h7

theorem tag_eq7 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (h7 : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = 7#32) :
    ∃ dom body, v = .forallE dom body := by
  rw [tag_val har hv] at h7
  cases v <;> simp [tagOf] at h7 ⊢

/-- A `∀` node's units 1 and 2 are its domain and body. -/
theorem pi_word {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h dom body : Nat}
    (hv : st.viewE? h = some (.forallE dom body)) :
    us.getD (h + 1) 0 = BitVec.ofNat 32 dom ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 body := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have hf := (har.node h ent hn).2
  rw [he] at hf
  exact hf

theorem live_of_decode {st : Store} {h : Handle} {E : ConLeche.Expr} (hd : st.decodeE h = some E) :
    LiveE st h := by
  unfold LiveE
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; exact absurd hd (by simp)
  | some _ => rfl

/-- A `∀` node's domain decodes, and its domain and body are live. -/
theorem pi_live {st : Store} (hwf : st.WF) {h dom body : Handle} (hv : st.viewE? h = some (.forallE dom body)) :
    (st.decodeE dom).isSome ∧ LiveE st dom ∧ LiveE st body := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hd := ConLecheX86.Link.decodeE_of_view hwf hv
  rw [hE] at hd
  obtain ⟨a, b, ha, hb, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hd.symm
  exact ⟨by rw [ha]; rfl, live_of_decode ha, live_of_decode hb⟩

/-- The buffer's tail at `80(%rbp)` split into the row's 16 bytes and the rest. -/
theorem split64 (b : BitVec 64) (i : Nat) (hi : i < 2 ^ 32) :
    memRegion (b + 64#64) (16 + 16 * i) =
      memRegion (b + 64#64) 8 ∗ (memRegion (b + 72#64) 4 ∗ (memRegion (b + 76#64) 4 ∗
        memRegion (b + 80#64) (16 * i))) := by
  rw [show 16 + 16 * i = 8 + (4 + (4 + 16 * i)) by omega, memRegion_split _ 8 _ (by omega),
    memRegion_split _ 4 _ (by omega), memRegion_split _ 4 _ (by omega)]
  have e1 : b + 64#64 + BitVec.ofNat 64 8 = b + 72#64 := by bv_omega
  have e2 : b + 72#64 + BitVec.ofNat 64 4 = b + 76#64 := by bv_omega
  have e3 : b + 76#64 + BitVec.ofNat 64 4 = b + 80#64 := by bv_omega
  rw [e1, e2, e3]

theorem rax_true {r : BitVec 64} (h : r.toNat = true.toNat) (h0 : BitVec.setWidth 32 r = 0#32) : False := by
  have := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, h, Bool.toNat_true, BitVec.toNat_ofNat] at this
  omega

theorem rax_false {r : BitVec 64} (h : r.toNat = false.toNat) (h0 : (BitVec.setWidth 32 r == 0#32) = false) :
    False := by
  have : r = 0#64 := BitVec.eq_of_toNat_eq (by simp only [h, Bool.toNat_false, BitVec.toNat_ofNat])
  subst this
  simp at h0

/-- The bytes at `48(%rbp)` and `56(%rbp)` as one region. -/
theorem split48b (b : BitVec 64) : memRegion (b + 48#64) 16 = memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 8 := by
  rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by omega)]
  rw [show b + 48#64 + BitVec.ofNat 64 8 = b + 56#64 by rw [BitVec.add_assoc]; rfl]

/-- The buffer's tail after one row: the rest of the rows' area, the free variables' array, its padding. -/
theorem tail80 (b a : BitVec 64) (nP i : Nat) (ha : a = b + BitVec.ofNat 64 (80 + 16 * i))
    (hnw : b.toNat + 88 + gZ nP i < 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 (64 + 16 * 1)) (gZ nP i - 64 - 16 * 1) =
      memRegion (b + 80#64) (16 * i) ∗ (memRegion a (4 * nP) ∗
        memRegion (a + BitVec.ofNat 64 (4 * nP)) ((4 * nP + 15) / 16 * 16 - 4 * nP)) := by
  subst ha
  have hz : gZ nP i - 64 - 16 * 1 = 16 * i + (4 * nP + ((4 * nP + 15) / 16 * 16 - 4 * nP)) := by
    unfold gZ; omega
  rw [hz, show b + BitVec.ofNat 64 (64 + 16 * 1) = b + 80#64 from rfl,
    memRegion_split _ (16 * i) _ (by unfold gZ at hnw; omega),
    memRegion_split _ (4 * nP) _ (by unfold gZ at hnw; omega)]
  rw [show b + 80#64 + BitVec.ofNat 64 (16 * i) = b + BitVec.ofNat 64 (80 + 16 * i) by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]]

theorem sub_toNat {a : BitVec 64} {w : Nat} (h : w ≤ a.toNat) : (a - BitVec.ofNat 64 w).toNat = a.toNat - w := by
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem area_in [XHost] {lo r q : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ q.toNat)
    (h2 : q.toNat ≤ r.toNat) : StackArea lo q := by
  obtain ⟨_, hr, hw⟩ := h
  refine ⟨h1, by omega, hw.within ?_⟩
  have := q.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]; omega

theorem lbv_call [XHost] {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P P2 F : SepProp} {σ : RState} {img : StoreImg2}
    {lim lo : BitVec 64} {d w e : Nat} {li : LbvImg}
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "has_loose_bvar_in").toBitVec)
    (hlbi : hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hmem : P ⊢ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗
        memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ (li.cells s.regs.r14.toBitVec ∗ F))
    (hback : ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗
        memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat)) ∗
        (LAny li.base σ.store s.regs.r14.toBitVec ∗ F) ⊢ P2)
    (hlen : li.ws.length = lbvWords) (hbase : li.base.toNat + 8 * lbvWords ≤ 2 ^ 64)
    (hlok : li.OK σ.store) (hlacc : li.acc s.regs.r14.toBitVec)
    (hsp : lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hok : StoreImgOK2 σ.store img) (hll : lo.toNat + 64 ≤ lim.toNat)
    (hdi : s.regs.rdi.toBitVec.toNat = d) (hsi : s.regs.rsi.toBitVec.toNat = w)
    (hdx : s.regs.rdx.toBitVec.toNat = e) (hdec : (σ.store.decodeE e).isSome)
    (hr15 : RdOK s.regs.r15.toBitVec (4 * img.us.length)) (hr14 : RdOK (s.regs.r14.toBitVec + 56#64) 8)
    (harea : StackArea lo s.regs.rsp.toBitVec)
    (hret : ∀ (s' : MachineData) (b : Bool), hasLooseBVarInH d w e σ = .ok (b, σ) →
      s'.regs.rax.toBitVec.toNat = b.toNat → wpS rest Q E (afterCall s s') (SepProp.Satisfies P2))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := sub_toNat (by omega)
  have hA : StackArea lo (s.regs.rsp.toBitVec - 8#64) := area_in harea (by omega) (by omega)
  have hfw2 : ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗
        memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ (li.cells s.regs.r14.toBitVec ∗ F) ⊢
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (LbvCells (⟨⟨σ.store, img, lim, lo⟩, li⟩ : LbvArgs) (callEntry s 0).noMem ∗ F) := by
    simp only [LbvCells, RdCells]
    rw [callEntry_r15, callEntry_r14, ConLecheX86.Prove.F7.callEntry_rsp, hsub, memRegion_split_below (n := 8) (by omega)]
    xent
  refine wpS_callR' (x := (⟨⟨σ.store, img, lim, lo⟩, li⟩ : LbvArgs)) (F := F) (D := 8) htgt hlbi (by omega)
    (by decide) (SepProp.entails_trans hmem hfw2) hal hdf
    ⟨hok, hll, hlen, hbase, hlok, by rw [← hdx] at hdec; exact hdec⟩ ?_ hend
    ⟨?_, ?_, ?_, ?_⟩ (hA.guard (by omega))
  · intro s' hres
    obtain ⟨b, hb, hax⟩ := hres
    have hfw1 : memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
        (hasLooseBVarInC.post (⟨⟨σ.store, img, lim, lo⟩, li⟩ : LbvArgs) (callEntry s 0).noMem
          (afterCall s s').noMem ∗ F) ⊢
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗
          memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat)) ∗
        (LAny li.base σ.store s.regs.r14.toBitVec ∗ F) := by
      simp only [hasLooseBVarInC, lbvReadC, RdCells]
      rw [callEntry_r15, callEntry_r14, ConLecheX86.Prove.F7.callEntry_rsp, hsub,
        memRegion_split_below (n := 8) (by omega), post_eq]
      xent
    refine wpS_conseq (fun _ hm => SepProp.Satisfies.mono (SepProp.entails_trans hfw1 hback) hm) ?_
    refine hret s' b ?_ hax
    rw [← hdi, ← hsi, ← hdx]
    exact hlbi_run hb
  · show RdOK (callEntry s 0).noMem.regs.r15.toBitVec _
    rw [callEntry_r15]; exact hr15
  · show RdOK ((callEntry s 0).noMem.regs.r14.toBitVec + 56#64) 8
    rw [callEntry_r14]; exact hr14
  · show StackArea lo (callEntry s 0).noMem.regs.rsp.toBitVec
    rw [ConLecheX86.Prove.F7.callEntry_rsp]; exact hA
  ·
    show LbvImg.acc li (callEntry s 0).noMem.regs.r14.toBitVec
    rw [callEntry_r14]; exact hlacc

end Fast

/-! ## The cut table -/

section Machine
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The cuts of this half. -/
inductive FCut (W : KView) where
  /-- `infer_guard__gopened` -/
  | opened (o : GOpen W)
  /-- the loop head `infer_guard__gfast`: the counter `j`, the current binder `e` -/
  | fast (o : GOpen W) (j : Nat) (e : Handle)

/-- **The registers and the facts at `infer_guard__gfast`**. -/
def FastPre (n : Nat) (y : KArgs (KView.withEnv W) GA) (t : MachineData) (o : GOpen W) (j : Nat) (e : Handle)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = o.bp W t y.a.i ∧ s.regs.rbp.toBitVec = o.bp W t y.a.i ∧
    s.regs.r13.toBitVec = o.ac W t y.a.i ∧ s.regs.rbx.toBitVec.toNat = e ∧ s.regs.r12 = t.regs.r12 ∧
    s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
    y.lim.toNat ≤ (o.bp W t y.a.i).toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧ y.a.i < 2 ^ 32 ∧
    o.nP = y.a.tb.numParams ∧ o.nP < 2 ^ 32 ∧ o.acc.length = o.nP ∧
    (o.bp W t y.a.i).toNat + 88 + gZ o.nP y.a.i = t.regs.rsp.toBitVec.toNat ∧ j ≤ y.a.i ∧
    LiveE o.σ.store e ∧
    checkProjGuardHF2 (K y.fe n y.e) y.fe (y.a.tb.entryH y.a.i) y.a.us y.σ =
      (fastK o.nP y.a.i o.acc o.r (y.a.i - j) j e >>= rowsK (K y.fe n y.e) o.gs) o.σ ∧
    LiveE o.σ.store o.r ∧ (∀ v ∈ o.acc, LiveE o.σ.store v) ∧ o.g < 2 ^ 32 ∧
    o.σ.store.decodeL o.g = some o.gs ∧ Level.zeronessOf o.gs ≠ .never ∧
    KRep (KView.withEnv W) y.fe o.x o.σ ∧ KGeom (KView.withEnv W) y.x o.x ∧ y.σ.store.Ext o.σ.store ∧
    o.φ ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store o.σ.store y.x.img o.x.img ∧ KAcc (KView.withEnv W) y.S y.B y.x

/-- **The memory at `infer_guard__gfast` with the table's words named**: as at `infer_guard__gslow` (`SlowMem`),
the counter `8(%rbp) = j`, and the view's kept cells carved so that LBV's lent table stands on its own at the
words `ws` (`Fast.KRest_split`). -/
def FastMemC (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR)
    (y : KArgs (KView.withEnv W) GA) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W) (j : Nat)
    (ws : List (BitVec 64)) : SepProp :=
  Body.BFrame ra t ∗
    ((((o.bp W t y.a.i) ↦₆₄ BitVec.ofNat 64 (gZ o.nP y.a.i)) ∗ ((o.bp W t y.a.i + 8#64) ↦₆₄ BitVec.ofNat 64 j) ∗
        ((o.bp W t y.a.i + 16#64) ↦₆₄ 0#64) ∗ ((o.bp W t y.a.i + 24#64) ↦₆₄ BitVec.ofNat 64 y.a.i) ∗
        ((o.bp W t y.a.i + 32#64) ↦₆₄ BitVec.ofNat 64 o.nP) ∗
        ((o.bp W t y.a.i + 40#64) ↦₆₄ BitVec.ofNat 64 o.g) ∗ memRegion (o.bp W t y.a.i + 48#64) 8 ∗
        ((o.bp W t y.a.i + 56#64) ↦₆₄ BitVec.ofNat 64 o.r) ∗
        memRegion (o.bp W t y.a.i + 64#64) (16 + 16 * y.a.i) ∗
        X86WP.Heap.pointsToWords32 (o.ac W t y.a.i) (o.acc.reverse.map (BitVec.ofNat 32)) ∗
        memRegion (o.ac W t y.a.i + BitVec.ofNat 64 (4 * o.nP)) ((4 * o.nP + 15) / 16 * 16 - 4 * o.nP)) ∗
      ((((X86WP.Heap.pointsToWords32 y.B o.x.img.us) ∗ ConLecheX86.Prove.F5.Read.LbvImg.cells
            ⟨(L.lbvI o.x.kept).base, ws⟩ y.S ∗ Fast.KRestLbv (KView.withEnv W) L2 KR L y.S y.B o.x) ∗
          KnotWords y.S y.lim o.φ y.e ∗
        memRegion y.lo ((o.bp W t y.a.i).toNat - y.lo.toNat)) ∗ R))

def FastMem (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR)
    (y : KArgs (KView.withEnv W) GA) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W) (j : Nat) :
    SepProp :=
  ∃∗ ws : List (BitVec 64),
    ⌜ws.length = ConLecheX86.Prove.F5.Read.lbvWords ∧
      ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨(L.lbvI o.x.kept).base, ws⟩ o.σ.store⌝ ∗
        FastMemC W L2 KR L y R ra t o j ws

def fcuts (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR) (n : Nat)
    (y : KArgs (KView.withEnv W) GA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (FCut W) where
  lab | .opened .. => "infer_guard__gopened" | .fast .. => "infer_guard__gfast"
  pre
    | .opened o => OpenedPre W K n y t o
    | .fast o j e => FastPre W K n y t o j e
  mem
    | .opened o => fun _ => SepProp.Satisfies (OpenedMem W y R ra t o)
    | .fast o j _ => fun _ => SepProp.Satisfies (FastMem W L2 KR L y R ra t o j)
  meas
    | .opened _ => fun _ => y.a.i + 2
    | .fast _ j _ => fun _ => y.a.i + 1 - j

set_option maxHeartbeats 4000000 in
theorem r_opened (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR) {k : Nat}
    (hk : XInfixAt InferGuard.code k) (n : Nat) (y : KArgs (KView.withEnv W) GA)
    (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W) :
    (fcuts W K L2 KR L n y R ra t).Region ((guardC2 W K n).Outcome 0 y R ra t) (.opened o) := by
  xenter hk
  obtain ⟨hsp, hbp, h13, hbx, h12, hdf, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32, hnP,
    hnP32, hlen, hM, hlr, hlacc, hg32, hgd, hgz, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := hpre
  have hnw : (o.bp W t y.a.i).toNat + 88 + gZ o.nP y.a.i = t.regs.rsp.toBitVec.toNat :=
    Fast.nowrap (r := t.regs.rsp.toBitVec) (lo := y.lo) (v := ra.toBitVec)
      (SepProp.Satisfies.mono (by simp only [OpenedMem, Body.BFrame]; xent) hmem) harea.1 rfl
      (Fast.gZ_lt hnP32 hi32)
  have hwb : WrOK s.regs.rbp.toBitVec ((4 * o.nP + 15) / 16 * 16 + 16 * y.a.i + 80) := harea.2.2.within (by
    rw [hbp]; simp only [BitVec.toNat_sub]; unfold cStackSlack at hlo; unfold gZ at hnw; omega)
  have hrb : RdOK s.regs.rbp.toBitVec ((4 * o.nP + 15) / 16 * 16 + 16 * y.a.i + 80) := RdOK.of_wr hwb
  refine Fast.wpS_ent (P' := Body.BFrame ra t ∗
    (((s.regs.rbp.toBitVec ↦₆₄ BitVec.ofNat 64 (gZ o.nP y.a.i)) ∗ memRegion (s.regs.rbp.toBitVec + 8#64) 8 ∗
        ((s.regs.rbp.toBitVec + 16#64) ↦₆₄ 0#64) ∗ ((s.regs.rbp.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 y.a.i) ∗
        ((s.regs.rbp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 o.nP) ∗
        ((s.regs.rbp.toBitVec + 40#64) ↦₆₄ BitVec.ofNat 64 o.g) ∗ memRegion (s.regs.rbp.toBitVec + 48#64) 8 ∗
        memRegion (s.regs.rbp.toBitVec + 56#64) 8 ∗ memRegion (s.regs.rbp.toBitVec + 64#64) (16 + 16 * y.a.i) ∗
        X86WP.Heap.pointsToWords32 (o.ac W t y.a.i) (o.acc.reverse.map (BitVec.ofNat 32)) ∗
        memRegion (o.ac W t y.a.i + BitVec.ofNat 64 (4 * o.nP)) ((4 * o.nP + 15) / 16 * 16 - 4 * o.nP)) ∗
      ((KCells (KView.withEnv W) y.S y.B o.x ∗ KnotWords y.S y.lim o.φ y.e ∗
        memRegion y.lo ((o.bp W t y.a.i).toNat - y.lo.toNat)) ∗ R))) ?_ ?_
  · simp only [OpenedMem]
    rw [Fast.split48 _ _ hi32, hbp]
    xent
  xrun hk
  xcut (.fast o 0 o.r)
  · refine ⟨hsp, hbp, h13, hbx, h12, hdf, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32, hnP,
      hnP32, hlen, hnw, Nat.zero_le _, hlr, ?_, hlr, hlacc, hg32, hgd, hgz, hrep, hgeo, hext, hφ, hext_pk, hacc⟩
    rw [hM, afterOpen_fast, Nat.sub_zero]
  ·
    simp only [FastMem]
    refine Fast.mem_any (L.lbvI o.x.kept).ws ⟨(L.ok hrep.2.2.2.2).1, (L.ok hrep.2.2.2.2).2.2⟩ ?_
    simp only [FastMemC]
    rw [hbp, Fast.bv_of_toNat hbx] at hm
    rw [Fast.KCells_eq, Fast.KRest_split (KR := KR) (L := L)] at hm
    xsep hm
  · omega

set_option maxHeartbeats 8000000 in
theorem r_fast (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR) {k : Nat}
    (hk : XInfixAt InferGuard.code k) (n : Nat) {ni : Nat} (hni : ni + 512 ≤ cStackSlack)
    (hlbi : hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hil : (instListI (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst_list"))
    (y : KArgs (KView.withEnv W) GA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hslow : SlowGoal W K n y R ra t) (hrows : RowsGoal W K n y R ra t) (o : GOpen W) (j : Nat) (e : Handle) :
    (fcuts W K L2 KR L n y R ra t).Region ((guardC2 W K n).Outcome 0 y R ra t) (.fast o j e) := by
  xenter hk
  simp only [FastMem]
  refine Fast.wpS_sepExists (fun ws => Fast.wpS_pureL (fun hws => ?_))
  obtain ⟨hwlen, hwok⟩ := hws
  obtain ⟨hsp, hbp, h13, hbx, h12, hdf, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32, hnP,
    hnP32, hlen, hnw, hji, hle, hM, hlr, hlacc, hg32, hgd, hgz, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := hpre
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  obtain ⟨-, he3, -, -, he32⟩ := Fast.live_facts hok hle
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hle
  have hwb : WrOK s.regs.rbp.toBitVec ((4 * o.nP + 15) / 16 * 16 + 16 * y.a.i + 80) := harea.2.2.within (by
    rw [hbp]; simp only [BitVec.toNat_sub]; unfold cStackSlack at hlo; unfold gZ at hnw; omega)
  have hrb : RdOK s.regs.rbp.toBitVec ((4 * o.nP + 15) / 16 * 16 + 16 * y.a.i + 80) := RdOK.of_wr hwb
  have hacc' : KAcc (KView.withEnv W) y.S y.B o.x := hacc.of_geom hgeo
  have hlbase : (L.lbvI o.x.kept).base.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64 :=
    (L.ok hrep.2.2.2.2).2.1
  have hlaccS : ConLecheX86.Prove.F5.Read.LbvImg.acc ⟨(L.lbvI o.x.kept).base, ws⟩ s.regs.r14.toBitVec := by
    rw [h14']; exact L.acc hacc'.2.2.2.2
  have hwB : WrOK s.regs.r15.toBitVec (4 * o.x.img.us.length) := h15' ▸ hacc'.1.2.1
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbx]; exact he32
  obtain ⟨kw, hrep', hgeo', haccw, hjoinw⟩ :=
    Fast.kept_at (KView.withEnv W) L2 KR L hrep hacc' hgeo ws hwlen hwok
  have hjoin := hjoinw y.S y.B
  have hbpk : ∀ k : (KView.withEnv W).Kept,
      GOpen.bp W t y.a.i { o with x := { o.x with kept := k } } = o.bp W t y.a.i := fun _ => rfl
  have hack : ∀ k : (KView.withEnv W).Kept,
      GOpen.ac W t y.a.i { o with x := { o.x with kept := k } } = o.ac W t y.a.i := fun _ => rfl
  have hsb : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := hsp.trans hbp.symm
  have hsp8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hsp]; unfold cStackSlack at hlo; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    rw [hsp]; unfold gZ at hnw; omega
  have harea0 : StackArea y.lo s.regs.rsp.toBitVec :=
    Fast.area_in harea (by rw [hsp]; unfold cStackSlack at hlo; omega) (by rw [hsp]; omega)
  have hr15 : RdOK s.regs.r15.toBitVec (4 * o.x.img.us.length) := RdOK.of_wr hwB
  have hr14 : RdOK (s.regs.r14.toBitVec + 56#64) 8 := by
    rw [h14']
    refine RdOK.of_wr (hacc'.1.1.within ?_)
    rw [show y.S + 56#64 - y.S = 56#64 by bv_omega]; decide
  have hll : y.lo.toNat + 64 ≤ y.lim.toNat := by unfold cStackSlack at hlo; omega
  refine Fast.wpS_ent (P' := Body.BFrame ra t ∗
    (((s.regs.rbp.toBitVec ↦₆₄ BitVec.ofNat 64 (gZ o.nP y.a.i)) ∗
        ((s.regs.rbp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 j) ∗
        ((s.regs.rbp.toBitVec + 16#64) ↦₆₄ 0#64) ∗ ((s.regs.rbp.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 y.a.i) ∗
        ((s.regs.rbp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 o.nP) ∗
        ((s.regs.rbp.toBitVec + 40#64) ↦₆₄ BitVec.ofNat 64 o.g) ∗ memRegion (s.regs.rbp.toBitVec + 48#64) 8 ∗
        ((s.regs.rbp.toBitVec + 56#64) ↦₆₄ BitVec.ofNat 64 o.r) ∗
        memRegion (s.regs.rbp.toBitVec + 64#64) 8 ∗ memRegion (s.regs.rbp.toBitVec + 72#64) 4 ∗
        memRegion (s.regs.rbp.toBitVec + 76#64) 4 ∗ memRegion (s.regs.rbp.toBitVec + 80#64) (16 * y.a.i) ∗
        X86WP.Heap.pointsToWords32 s.regs.r13.toBitVec (o.acc.reverse.map (BitVec.ofNat 32)) ∗
        memRegion (s.regs.r13.toBitVec + BitVec.ofNat 64 (4 * o.nP)) ((4 * o.nP + 15) / 16 * 16 - 4 * o.nP)) ∗
      (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec o.x.img.us) ∗ Fast.KRestLbv (KView.withEnv W) L2 KR L y.S y.B o.x ∗
        ConLecheX86.Prove.F5.Read.LbvImg.cells ⟨(L.lbvI o.x.kept).base, ws⟩ s.regs.r14.toBitVec ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ y.lim) ∗ ConLecheX86.Prove.F7.FuelCell y.S o.φ ∗ TowerCell y.S y.e ∗
        memRegion y.lo (s.regs.rbp.toBitVec.toNat - y.lo.toNat)) ∗ R))) ?_ ?_
  · simp only [FastMemC, KnotWords, LimitCell]
    rw [Fast.split64 _ _ hi32, h14', h15', hbp, h13]
    xent
  xrun hk stops ["infer_guard__gslow", "infer_guard__gcheck"]
  case ht =>
    rename_i h7
    rw [hbx] at h7
    have hnp := Fast.tag_ne7 hok.arena hv h7
    refine X86WP.Loop.exit_runs (fun m hm =>
      X86WP.Loop.runs_trans (hslow { o with x := { o.x with kept := kw } } _ ?_ m ?_)
      (fun st hst => Runs.done (Or.inl hst)))
    · exact ⟨hsp, hbp, h13, h12, hdf, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32, hnP,
        hnP32, hlen, hM.trans (run_bind_congr (fastK_notpi hv hnp)), hlr, hlacc, hg32, hgd, hgz, hrep', hgeo',
        hext, hφ, hext_pk, hacc⟩
    · simp only [SlowMem, KnotWords, LimitCell, Fast.KCells_eq, hjoin]
      rw [hbpk kw, hack kw, Fast.split64 _ _ hi32]
      rw [hbp, h13, h14', h15'] at hm
      xsep hm
  next h7 hne _ =>
    rw [hbx] at h7
    obtain ⟨dom, body, rfl⟩ := Fast.tag_eq7 hok.arena hv h7
    have hne' : j ≠ y.a.i := by intro h; subst h; simp at hne
    have hjlt : j < y.a.i := by omega
    have hpw := Fast.pi_word hok.arena hv
    obtain ⟨hdd, hld, hlb⟩ := Fast.pi_live hok.wf hv
    obtain ⟨-, -, -, -, hd32⟩ := Fast.live_facts hok hld
    obtain ⟨-, -, -, -, hb32⟩ := Fast.live_facts hok hlb
    have hdom : (BitVec.setWidth 64 (o.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = dom := by
      rw [hbx]; exact unit_val hpw.1 hd32
    refine Fast.lbv_call (σ := o.σ) (img := o.x.img) (lim := y.lim) (lo := y.lo)
      (li := ⟨(L.lbvI o.x.kept).base, ws⟩) (d := 0) (w := j) (e := dom)
      X86WP.tgt_label hlbi (by dsimp only; rw [hsb]; xent) (SepProp.entails_refl _)
      hwlen hlbase hwok hlaccS hsp8 hal0 hdf hok hll
      rfl ?_ hdom hdd hr15 hr14 harea0 ?_ ?_
    · show (BitVec.ofNat 64 j).toNat = j
      rw [BitVec.toNat_ofNat]; omega
    · intro s' b hb hax
      xrun hk stops ["infer_guard__gslow", "infer_guard__gcheck"]
      next h0 =>
        cases b
        · exact (Fast.rax_false hax h0).elim
        refine X86WP.Loop.exit_runs (fun m hm => ?_)
        obtain ⟨ws1, hws1l, hws1o, hm⟩ := Fast.any_split (SepProp.Satisfies.mono
            (Q := ConLecheX86.Prove.F5.Read.LAny (L.lbvI o.x.kept).base o.σ.store
              s.regs.r14.toBitVec ∗ _) (by xent) hm)
        obtain ⟨kw1, hrep1, hgeo1, -, hjoin1⟩ :=
          Fast.kept_at (KView.withEnv W) L2 KR L hrep hacc' hgeo ws1 hws1l hws1o
        refine X86WP.Loop.runs_trans (hslow { o with x := { o.x with kept := kw1 } } _ ?_ m ?_)
          (fun st hst => Runs.done (Or.inl hst))
        · refine ⟨hsp, hbp, h13, h12, rfl, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32, hnP,
            hnP32, hlen, ?_, hlr, hlacc, hg32, hgd, hgz, hrep1, hgeo1, hext, hφ, hext_pk, hacc⟩
          rw [hM, show y.a.i - j = (y.a.i - j - 1) + 1 by omega]
          exact run_bind_congr (fastK_succ_true hv hb)
        · simp only [SlowMem, KnotWords, LimitCell, Fast.KCells_eq, hjoin1 y.S y.B]
          rw [hbpk kw1, hack kw1, Fast.split64 _ _ hi32]
          rw [hsb, hbp, h13, h14', h15'] at hm
          xsep hm
      next h0 =>
        cases b
        · xcut (.fast o (j + 1) body)
          · refine ⟨hsp, hbp, h13, ?_, h12, rfl, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32,
              hnP, hnP32, hlen, hnw, by omega, hlb, ?_, hlr, hlacc, hg32, hgd, hgz, hrep, hgeo, hext, hφ, hext_pk, hacc⟩
            · show (BitVec.setWidth 64 (o.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = body
              rw [hbx]; exact unit_val hpw.2 hb32
            · rw [hM, show y.a.i - j = (y.a.i - (j + 1)) + 1 by omega]
              exact run_bind_congr (fastK_succ_false hv hb)
          ·
            obtain ⟨ws1, hws1l, hws1o, hm⟩ := Fast.any_split (SepProp.Satisfies.mono
            (Q := ConLecheX86.Prove.F5.Read.LAny (L.lbvI o.x.kept).base o.σ.store
              s.regs.r14.toBitVec ∗ _) (by xent) hm)
            simp only [FastMem]
            refine Fast.mem_any ws1 ⟨hws1l, hws1o⟩ ?_
            simp only [FastMemC, KnotWords, LimitCell]
            rw [Fast.split64 _ _ hi32]
            rw [BitVec.ofNat_add_ofNat, hsb, hbp, h13, h14', h15'] at hm
            xsep hm
          · omega
        · exact (Fast.rax_true hax h0).elim
    · intro ra' a' s' hg hm'
      refine Runs.done (Or.inl ?_)
      rw [guardC2_outcome]
      exact rmC.out_end_of (KView.withEnv W) (st := s') hg h14 h15 hkept (Fast.end_any hm' (by xent))
  next h7 hji' _ =>
    rw [hbx] at h7
    obtain ⟨dom, body, rfl⟩ := Fast.tag_eq7 hok.arena hv h7
    have hje : j = y.a.i := by
      have := congrArg BitVec.toNat hji'; simp only [BitVec.toNat_ofNat] at this; omega
    subst hje
    have hpw := Fast.pi_word hok.arena hv
    obtain ⟨hdd, hld, hlb⟩ := Fast.pi_live hok.wf hv
    obtain ⟨-, -, -, -, hd32⟩ := Fast.live_facts hok hld
    obtain ⟨-, -, -, -, hb32⟩ := Fast.live_facts hok hlb
    have hde : (o.σ.store.decodeE e).isSome := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
    have hex : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = e := by
      simp only [BitVec.toNat_setWidth]; omega
    refine Fast.lbv_call (σ := o.σ) (img := o.x.img) (lim := y.lim) (lo := y.lo)
      (li := ⟨(L.lbvI o.x.kept).base, ws⟩) (d := 0) (w := y.a.i) (e := e)
      X86WP.tgt_label hlbi (by dsimp only; rw [hsb]; xent) (SepProp.entails_refl _)
      hwlen hlbase hwok hlaccS hsp8 hal0 hdf hok hll
      rfl ?_ hex hde hr15 hr14 harea0 ?_ ?_
    · show (BitVec.ofNat 64 y.a.i).toNat = y.a.i
      rw [BitVec.toNat_ofNat]; omega
    · intro s' b hb hax
      xrun hk stops ["infer_guard__gslow", "infer_guard__gcheck"]
      next h0 =>
        cases b
        · exact (Fast.rax_false hax h0).elim
        refine X86WP.Loop.exit_runs (fun m hm => ?_)
        obtain ⟨ws2, hws2l, hws2o, hm⟩ := Fast.any_split (SepProp.Satisfies.mono
            (Q := ConLecheX86.Prove.F5.Read.LAny (L.lbvI o.x.kept).base o.σ.store
              s.regs.r14.toBitVec ∗ _) (by xent) hm)
        obtain ⟨kw2, hrep2, hgeo2, -, hjoin2⟩ :=
          Fast.kept_at (KView.withEnv W) L2 KR L hrep hacc' hgeo ws2 hws2l hws2o
        refine X86WP.Loop.runs_trans (hslow { o with x := { o.x with kept := kw2 } } _ ?_ m ?_)
          (fun st hst => Runs.done (Or.inl hst))
        · refine ⟨hsp, hbp, h13, h12, rfl, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32, hnP,
            hnP32, hlen, ?_, hlr, hlacc, hg32, hgd, hgz, hrep2, hgeo2, hext, hφ, hext_pk, hacc⟩
          rw [hM, Nat.sub_self]
          exact run_bind_congr (fastK_zero_true hv hb)
        · simp only [SlowMem, KnotWords, LimitCell, Fast.KCells_eq, hjoin2 y.S y.B]
          rw [hbpk kw2, hack kw2, Fast.split64 _ _ hi32]
          rw [hsb, hbp, h13, h14', h15'] at hm
          xsep hm
      next h0 =>
        cases b
        rotate_left
        · exact (Fast.rax_true hax h0).elim
        refine Fast.wpS_ent (P' := ConLecheX86.Prove.F5.Read.LAny (L.lbvI o.x.kept).base o.σ.store
          s.regs.r14.toBitVec ∗ _) (by xent) ?_
        rw [Fast.any_out]
        refine Fast.wpS_sepExists (fun ws2 => Fast.wpS_pureL (fun hw2 => ?_))
        obtain ⟨hws2l, hws2o⟩ := hw2
        obtain ⟨kw2, hrep2, hgeo2, hacc2, hjoin2⟩ :=
          Fast.kept_at (KView.withEnv W) L2 KR L hrep hacc' hgeo ws2 hws2l hws2o
        have hr13n : s.regs.r13.toBitVec.toNat = (o.bp W t y.a.i).toNat + 80 + 16 * y.a.i := by
          have := t.regs.rsp.toBitVec.isLt
          rw [h13]; unfold GOpen.ac; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          unfold gZ at hnw; omega
        have htopn : (s.regs.r13.toBitVec + BitVec.ofNat 64 o.nP * 4#64).toNat =
            s.regs.r13.toBitVec.toNat + 4 * o.nP := by
          have := t.regs.rsp.toBitVec.isLt
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
          unfold gZ at hnw; omega
        have htop : s.regs.r13.toBitVec + BitVec.ofNat 64 o.nP * 4#64 - BitVec.ofNat 64 (4 * o.acc.length) =
            s.regs.r13.toBitVec := by
          rw [hlen]; bv_omega
        have hrbn : (s.regs.r13.toBitVec - s.regs.rbp.toBitVec).toNat = 80 + 16 * y.a.i := by
          have := t.regs.rsp.toBitVec.isLt
          rw [h13, hbp]; unfold GOpen.ac; unfold gZ at hnw; bv_omega
        have hdom : (BitVec.setWidth 64 (o.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = dom := by
          rw [hbx]; exact unit_val hpw.1 hd32
        xcallK2 hil with (⟨y.S, y.B, y.fe, { o.x with kept := kw2 }, o.σ, o.φ, y.e, y.lo, y.lim,
          (⟨dom, s.regs.r13.toBitVec + BitVec.ofNat 64 o.nP * 4#64, o.acc, y.a.i⟩ : IL)⟩ :
            KArgs (KView.withEnv W) IL) (frame := F1)
        case hmem =>
          simp only [KAt, KnotWords, LimitCell, Fast.KCells_eq, hjoin2 y.S y.B, GuardSig.IL.cells]
          rw [htop, hsb, h14', h15']
          xent
        case h14 => exact h14'
        case h15 => exact h15'
        case hregs =>
          refine ⟨hdom, rfl, ?_, ?_, hld, hlacc, ?_⟩
          · show (BitVec.ofNat 64 o.nP).toNat = o.acc.length
            rw [BitVec.toNat_ofNat, hlen]; omega
          · show (BitVec.ofNat 64 y.a.i).toNat = y.a.i
            rw [BitVec.toNat_ofNat]; omega
          · show 4 * o.acc.length ≤ (s.regs.r13.toBitVec + BitVec.ofNat 64 o.nP * 4#64).toNat
            rw [htopn, hlen]; omega
        case hrep => exact hrep2
        case hn => show o.φ ≤ fuelTop; omega
        case htop => show o.φ ≤ fuelTop; omega
        case hlo => exact hlo
        case hneed =>
          show y.lo.toNat + ni + 8 ≤ s.regs.rsp.toBitVec.toNat
          rw [hsp]; unfold cStackSlack at hlo hni; omega
        case hacc => exact hacc2
        case hxacc =>
          show RdOK (s.regs.r13.toBitVec + BitVec.ofNat 64 o.nP * 4#64 - BitVec.ofNat 64 (4 * o.acc.length))
            (4 * o.acc.length)
          rw [htop]
          exact hrb.within (by rw [hrbn, hlen]; omega)
        case harea =>
          show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
          exact Fast.area_in harea0 (by rw [Fast.sub_toNat (by omega)]; omega)
            (by rw [Fast.sub_toNat (by omega)]; omega)
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s2 hg hm'
          refine Runs.done (Or.inl ?_)
          rw [guardC2_outcome]
          exact rmC.out_end_of (KView.withEnv W) (st := s2) hg h14 h15 hkept (Fast.end_any hm' (by xent))
        case hret =>
          intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
          simp only [KAt]
          xrun hk stops ["infer_guard__gslow", "infer_guard__gcheck"]
          have hm1' : instListHF2 dom o.acc y.a.i o.σ = .ok (v1, σ1) := hm1
          have hv1 : s1.regs.rax.toBitVec.toNat = v1 := hres1.1
          have hl1 : LiveE σ1.store v1 := hres1.2
          obtain ⟨-, -, -, -, hv132⟩ := Fast.live_facts hrep1.1 hl1
          have hrow : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 v1 := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hv1]
          have hsum : BitVec.ofNat 64 y.a.i + BitVec.ofNat 64 o.nP = BitVec.ofNat 64 (o.nP + y.a.i) := by
            rw [BitVec.ofNat_add_ofNat, Nat.add_comm]
          have h1 : (instListHF2 dom o.acc y.a.i >>= fun t => pure (some [(o.nP + y.a.i, t)])) o.σ =
              .ok (some [(o.nP + y.a.i, v1)], σ1) := (run_bind_ok hm1').trans rfl
          refine X86WP.Loop.exit_runs (fun m hm => X86WP.Loop.runs_trans
            (hrows { o with σ := σ1, x := x1, φ := φ1 } [(o.nP + y.a.i, v1)] _ ?_ m ?_)
            (fun st hst => Runs.done (Or.inl hst)))
          · refine ⟨hsp, hbp, h12, rfl, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32, hnP,
              hnP32, by simp, ?_, ?_, hg32, ConLecheX86.Link.decodeL_ext hext1 hgd, hgz, hrep1, hgeo2.trans hgeo1,
              hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc⟩
            · rw [hM, Nat.sub_self, run_bind_congr (fastK_zero_false hv hb), run_bind_ok h1]
              rfl
            · intro p hp
              simp only [List.mem_singleton] at hp
              subst hp
              exact ⟨hl1, by omega⟩
          · have hbo : GOpen.bp W t y.a.i { o with σ := σ1, x := x1, φ := φ1 } = GOpen.bp W t y.a.i o := rfl
            have hnw' : (GOpen.bp W t y.a.i o).toNat + 88 + gZ o.nP y.a.i < 2 ^ 64 := by
              have := t.regs.rsp.toBitVec.isLt; omega
            simp only [RowsMem, RowCells, List.length_singleton]
            rw [hbo, Fast.split48b, Fast.tail80 _ (GOpen.ac W t y.a.i o) _ _ rfl hnw',
              show GOpen.bp W t y.a.i o + 64#64 + 8#64 = GOpen.bp W t y.a.i o + 72#64 by rw [BitVec.add_assoc]; rfl,
              show GOpen.bp W t y.a.i o + 64#64 + 12#64 = GOpen.bp W t y.a.i o + 76#64 by
                rw [BitVec.add_assoc]; rfl]
            simp only [GuardSig.IL.cells] at hm
            rw [htop, hrow, hsum, hbp, hsp, h13] at hm
            have hw := Fast.words32_region (o.acc.reverse.map (BitVec.ofNat 32)) (GOpen.ac W t y.a.i o)
              (by simp only [List.length_map, List.length_reverse, hlen]; omega)
            rw [List.length_map, List.length_reverse, hlen] at hw
            have hm2 := SepProp.Satisfies.mono
              (Q := X86WP.Heap.pointsToWords32 (GOpen.ac W t y.a.i o) (o.acc.reverse.map (BitVec.ofNat 32)) ∗ _)
              (by xent) hm
            have hm3 := SepProp.Satisfies.mono (sepConj_mono hw (SepProp.entails_refl _)) hm2
            xsep hm3
    · intro ra' a' s' hg hm'
      refine Runs.done (Or.inl ?_)
      rw [guardC2_outcome]
      exact rmC.out_end_of (KView.withEnv W) (st := s') hg h14 h15 hkept (Fast.end_any hm' (by xent))

/-- **PART FAST**: from `infer_guard__gopened`, every run reaches `infer_guard`'s outcome, given the two inner cuts
`infer_guard__gslow` (`SlowGoal`) and `infer_guard__gcheck` (`RowsGoal`). -/
theorem fast_runs (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR) {k : Nat}
    (hk : XInfixAt InferGuard.code k) (n : Nat) {ni : Nat} (hni : ni + 512 ≤ cStackSlack)
    (hlbi : hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hil : (instListI (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst_list"))
    (y : KArgs (KView.withEnv W) GA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hslow : SlowGoal W K n y R ra t) (hrows : RowsGoal W K n y R ra t) : OpenedGoal W K n y R ra t := by
  intro o s hpre m hmem
  exact (fcuts W K L2 KR L n y R ra t).runs_label (fun i => match i with
      | .opened o => r_opened W K L2 KR L hk n y R ra t o
      | .fast o j e => r_fast W K L2 KR L hk n hni hlbi hil y R ra t hslow hrows o j e)
    (.opened o) rfl (s := { s with dmem := m }) hpre hmem

end Machine

end ConLecheX86.F2.Prove.F7.Infer.Guard
