import ConLecheX86.F2.Prove.F7.Infer.GuardOpened
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F5.Read
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel KeptLbv)

namespace ConLecheX86.F2.Prove.F7.Infer.Guard
open_if_ns ConLecheX86.Prove.F7.Infer.Guard ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open ConLecheX86.Prove.F7.Infer

section Slow

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
/-- A grown state's store, in the kit's form. -/
theorem Grown.extC {s : Store} {σ : RState} (h : Grown s σ) : ExtC s σ.store := ⟨h.nodes, h.top, h.cap, rfl⟩

omit [XHost] in
/-- A live expression node is not handle 0 and lies below `2^32` (its three words inside the arena). -/
theorem live_factsG {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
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

omit [XHost] in
theorem shl4G (L : Nat) : BitVec.ofNat 64 L <<< 4 = BitVec.ofNat 64 (16 * L) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [XHost] in
/-- The rows with one more at the end. -/
theorem RowCells_snoc (p : BitVec 64) (rs : List H) (h : H) :
    RowCells p (rs ++ [h]) = RowCells p rs ∗ (memRegion (p + BitVec.ofNat 64 (16 * rs.length)) 8 ∗
      ((p + BitVec.ofNat 64 (16 * rs.length) + 8#64) ↦₃₂ BitVec.ofNat 32 h) ∗
      memRegion (p + BitVec.ofNat 64 (16 * rs.length) + 12#64) 4) := by
  induction rs generalizing p with
  | nil =>
    simp only [List.nil_append, RowCells, List.length_nil, Nat.mul_zero, SepProp.emp_sepConj, SepProp.sepConj_emp]
    rw [show p + BitVec.ofNat 64 0 = p by simp]
  | cons h' rs ih =>
    simp only [List.cons_append, RowCells, ih, List.length_cons, SepProp.sepConj_assoc]
    have e : p + 16#64 + BitVec.ofNat 64 (16 * rs.length) = p + BitVec.ofNat 64 (16 * (rs.length + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [e]

omit [XHost] in
theorem row_carve (b : BitVec 64) (L Z : Nat) (hZ : 16 ≤ Z) (hZ2 : Z ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 (64 + 16 * L)) Z =
      memRegion (b + BitVec.ofNat 64 L <<< 4 + 64#64) 8 ∗ (memRegion (b + BitVec.ofNat 64 L <<< 4 + 72#64) 4 ∗
        (memRegion (b + BitVec.ofNat 64 L <<< 4 + 76#64) 4 ∗
          memRegion (b + BitVec.ofNat 64 (64 + 16 * (L + 1))) (Z - 16))) := by
  obtain ⟨V, rfl⟩ : ∃ V, Z = 8 + (4 + (4 + V)) := ⟨Z - 16, by omega⟩
  rw [memRegion_split _ 8 _ (by omega), memRegion_split _ 4 _ (by omega), memRegion_split _ 4 _ (by omega), shl4G,
    show 8 + (4 + (4 + V)) - 16 = V by omega]
  have e1 : b + BitVec.ofNat 64 (64 + 16 * L) = b + BitVec.ofNat 64 (16 * L) + 64#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : b + BitVec.ofNat 64 (64 + 16 * L) + BitVec.ofNat 64 8 = b + BitVec.ofNat 64 (16 * L) + 72#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e3 : b + BitVec.ofNat 64 (64 + 16 * L) + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 =
      b + BitVec.ofNat 64 (16 * L) + 76#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e4 : b + BitVec.ofNat 64 (64 + 16 * L) + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 =
      b + BitVec.ofNat 64 (64 + 16 * (L + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e4, e3, e2, e1]

omit [XHost] in
theorem row_close (b : BitVec 64) (rs : List H) (h : H) :
    RowCells (b + 64#64) rs ∗ (memRegion (b + BitVec.ofNat 64 rs.length <<< 4 + 64#64) 8 ∗
      (((b + BitVec.ofNat 64 rs.length <<< 4 + 72#64) ↦₃₂ BitVec.ofNat 32 h) ∗
        memRegion (b + BitVec.ofNat 64 rs.length <<< 4 + 76#64) 4)) = RowCells (b + 64#64) (rs ++ [h]) := by
  rw [RowCells_snoc, shl4G]
  have e1 : b + 64#64 + BitVec.ofNat 64 (16 * rs.length) = b + BitVec.ofNat 64 (16 * rs.length) + 64#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : b + 64#64 + BitVec.ofNat 64 (16 * rs.length) + 8#64 = b + BitVec.ofNat 64 (16 * rs.length) + 72#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e3 : b + 64#64 + BitVec.ofNat 64 (16 * rs.length) + 12#64 = b + BitVec.ofNat 64 (16 * rs.length) + 76#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e2, e3, e1]

omit [XHost] in
theorem tag_valGs {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  exact tagXu ht (by cases e <;> simp [tagOf])

omit [XHost] in
theorem tag_eq7G {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (h7 : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = 7#32) :
    ∃ dom body, v = .forallE dom body := by
  rw [tag_valGs har hv] at h7
  cases v <;> simp [tagOf] at h7 ⊢

omit [XHost] in
/-- A `∀` node's units 1 and 2 are its domain and body. -/
theorem pi_wordG {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h dom body : Nat}
    (hv : st.viewE? h = some (.forallE dom body)) :
    us.getD (h + 1) 0 = BitVec.ofNat 32 dom ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 body := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have hf := (har.node h ent hn).2
  rw [he] at hf
  exact hf

omit [XHost] in
theorem live_of_decodeG {st : Store} {h : Handle} {E : ConLeche.Expr} (hd : st.decodeE h = some E) :
    LiveE st h := by
  unfold LiveE
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; exact absurd hd (by simp)
  | some _ => rfl

omit [XHost] in
/-- A `∀` node's domain and body are live. -/
theorem pi_liveG {st : Store} (hwf : st.WF) {h dom body : Handle} (hv : st.viewE? h = some (.forallE dom body)) :
    LiveE st dom ∧ LiveE st body := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hd := ConLecheX86.Link.decodeE_of_view hwf hv
  rw [hE] at hd
  obtain ⟨a, b, ha, hb, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hd.symm
  exact ⟨live_of_decodeG ha, live_of_decodeG hb⟩

omit [XHost] in
theorem end_anyG {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem area_inG {lo r q : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ q.toNat) (h2 : q.toNat ≤ r.toNat) :
    StackArea lo q := by
  obtain ⟨_, hr, hw⟩ := h
  refine ⟨h1, by omega, hw.within ?_⟩
  have := q.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]; omega

omit [XHost] in
/-- The stack area below `r` with the return slot of a call carved from its top. -/
theorem area_split8G {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have hsub : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 8) h, hsub]

omit [XHost] in
theorem bytesW_W32_surjG (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

omit [XHost] in
theorem memRegion_fourG (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surjG bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

omit [XHost] in
/-- `n` u32 cells are `4 n` bytes. -/
theorem words32_regionG : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by rw [List.length_nil, Nat.mul_zero, memRegion_zero]; exact Entails.refl _
  | v :: vs, a, hk => by
    rw [List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp at hk; omega), memRegion_fourG]
    exact sepConj_mono (Entails.sepExists_intro (P := fun v => a ↦₃₂ v) v)
      (words32_regionG vs _ (by simp at hk; omega))

omit [XHost] in
/-- One part of an assertion weakened, the rest kept as the frame `X` (found by `xent`). -/
theorem sat_weakenG {m : DataMem} {P A B X : SepProp} (hm : m ⊨ P) (hP : P ⊢ A ∗ X) (hAB : A ⊢ B) :
    m ⊨ B ∗ X :=
  SepProp.Satisfies.mono (SepProp.entails_trans hP (sepConj_mono_left hAB)) hm

omit [XHost] in
/-- Two regions that share the byte `a` cannot be apart. -/
theorem region_clashG {a b : BitVec 64} {k n : Nat} {P X : SepProp} {m : DataMem} (hm : m ⊨ P)
    (he : P ⊢ memRegion a k ∗ (memRegion b n ∗ X)) (hk : 0 < k) (hin : (a - b).toNat < n) : False := by
  obtain ⟨h, hh, -⟩ := hm
  obtain ⟨h1, h2, hd, -, ⟨f, hf⟩, h21, h22, -, rfl, ⟨g, hg⟩, -⟩ := he h hh
  have hf' : h1 = regionHeap a k f := hf
  have hg' : h21 = regionHeap b n g := hg
  have := hd.1 a
  subst hf' hg'
  simp only [Heap.CellDisjoint, regionHeap, Heap.union, InRegion, BitVec.sub_self, BitVec.toNat_zero, hk, hin,
    ite_true, Option.or] at this
  rcases this with h | h | ⟨_, h, _⟩ <;> simp at h

omit [XHost] in
/-- The rows' bytes, the free variables' array and its padding are the free part of the buffer with no row. -/
theorem buf_joinG (b : BitVec 64) (i nP : Nat) (hi : i < 2 ^ 32) (hn : nP < 2 ^ 32) :
    memRegion (b + BitVec.ofNat 64 (64 + 16 * ([] : List H).length))
        (gZ nP i - 64 - 16 * ([] : List H).length) =
      memRegion (b + 64#64) (16 + 16 * i) ∗ (memRegion (b + BitVec.ofNat 64 (80 + 16 * i)) (4 * nP) ∗
        memRegion (b + BitVec.ofNat 64 (80 + 16 * i) + BitVec.ofNat 64 (4 * nP))
          ((4 * nP + 15) / 16 * 16 - 4 * nP)) := by
  have e : gZ nP i - 64 - 16 * ([] : List H).length =
      (16 + 16 * i) + (4 * nP + ((4 * nP + 15) / 16 * 16 - 4 * nP)) := by
    simp only [List.length_nil]; unfold gZ; omega
  rw [e, memRegion_split _ (16 + 16 * i) _ (by omega), memRegion_split _ (4 * nP) _ (by omega)]
  have e1 : b + BitVec.ofNat 64 (64 + 16 * ([] : List H).length) = b + 64#64 := by simp
  have e2 : b + 64#64 + BitVec.ofNat 64 (16 + 16 * i) = b + BitVec.ofNat 64 (80 + 16 * i) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e1, e2]

/-- The store's and the view's cells besides the arena. -/
def KRestG (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

omit [XHost] in
theorem KCells_eqG (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRestG V S B x := by
  simp only [KCells, StoreCells2, KRestG, sepConj_assoc]

theorem wpS_entG {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- `KRestG` with LBV's table carved out of the kept cells. -/
def KRestLbvG (V : KView) (L2 : Lim2) (KR : KeptKRel L2 V) (L : KeptLbv L2 V KR) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    (ConLecheX86.Prove.Kept.XCells S (KR.xi x.kept) ∗ ConLecheX86.Prove.Kept.PairCells S (KR.pi x.kept) ∗
      ConLecheX86.F2.Prove.Kept.PairHome.HCells S (KR.hi x.kept) ∗ ConLecheX86.Prove.Kept.LGCells S (KR.li x.kept) ∗ T1MCells S (KR.t1m x.kept) ∗ T2MCells S (KR.t2m x.kept) ∗
      L.krest S B x.kept)

/-- The table comes out of `KRestG`: two equations of the view's own cells, so no word is owned twice. -/
theorem KRest_splitG (V : KView) (L2 : Lim2) (KR : KeptKRel L2 V) (L : KeptLbv L2 V KR) (S B : BitVec 64) (x : KImg V) :
    KRestG V S B x = ((L.lbvI x.kept).cells S ∗ KRestLbvG V L2 KR L S B x) := by
  simp only [KRestG, KRestLbvG, KR.cells, L.cells]
  simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]

/-- The table goes back in, at the image whose kept tables hold the new words (`L.back`'s `k'`). -/
theorem KRest_joinG (V : KView) (L2 : Lim2) (KR : KeptKRel L2 V) (L : KeptLbv L2 V KR) (S B : BitVec 64) (x x' : KImg V)
    (ws' : List (BitVec 64)) (himg : x'.img = x.img) (htv : x'.tv = x.tv) (henv : x'.env = x.env)
    (hhs : x'.hs = x.hs) (hlbv : L.lbvI x'.kept = ⟨(L.lbvI x.kept).base, ws'⟩)
    (hxi : KR.xi x'.kept = KR.xi x.kept) (hpi : KR.pi x'.kept = KR.pi x.kept) (hhi : KR.hi x'.kept = KR.hi x.kept)
    (hli : KR.li x'.kept = KR.li x.kept) (ht1 : KR.t1m x'.kept = KR.t1m x.kept)
    (ht2 : KR.t2m x'.kept = KR.t2m x.kept) (hkrest : ∀ S B, L.krest S B x'.kept = L.krest S B x.kept) :
    KRestG V S B x' = (LbvImg.cells ⟨(L.lbvI x.kept).base, ws'⟩ S ∗ KRestLbvG V L2 KR L S B x) := by
  simp only [KRestG, KRestLbvG, himg, htv, henv, hhs, KR.cells, L.cells, hlbv, hxi, hpi, hhi, hli, ht1, ht2, hkrest]
  simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]

theorem kept_atG (V : KView) (L2 : Lim2) (KR : KeptKRel L2 V) (L : KeptLbv L2 V KR) {fe : EnvV} {x : KImg V} {σ : RState}
    {S B : BitVec 64} {yx : KImg V} (hrep : KRep V fe x σ) (hacc : KAcc V S B x) (hgeo : KGeom V yx x)
    (ws : List (BitVec 64)) (hlen : ws.length = lbvWords)
    (hok : LbvImg.OK ⟨(L.lbvI x.kept).base, ws⟩ σ.store) :
    ∃ k : V.Kept, KRep V fe { x with kept := k } σ ∧ KGeom V yx { x with kept := k } ∧
      KAcc V S B { x with kept := k } ∧
      ∀ S' B', KRestG V S' B' { x with kept := k } =
        (LbvImg.cells ⟨(L.lbvI x.kept).base, ws⟩ S' ∗ KRestLbvG V L2 KR L S' B' x) := by
  obtain ⟨k, hkOK, hkGeom, hkXi, hkPi, hkHi, hkLi, hkT1, hkT2, hkLbv, hkKrest⟩ := L.back ws hrep.2.2.2.2 hlen hok
  exact ⟨k, ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hkOK⟩,
    ⟨hgeo.1, hgeo.2.1, hgeo.2.2.1, hgeo.2.2.2.1, V.keptGeom_trans hgeo.2.2.2.2 hkGeom⟩,
    ⟨hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1, V.keptGeom_acc hkGeom hacc.2.2.2.2⟩,
    fun S' B' =>
      KRest_joinG V L2 KR L S' B' x { x with kept := k } ws rfl rfl rfl rfl hkLbv hkXi hkPi hkHi hkLi hkT1 hkT2 hkKrest⟩

/-- A `∃∗` in the memory assertion of a `wpS` is a `∀` in front of it. -/
theorem wpS_sepExistsG {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

/-- A pure fact in front of the memory assertion is a hypothesis of the proof. -/
theorem wpS_pureLG {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
/-- The witness side: a memory holding the table with the words it HAS holds it with some admissible words. -/
theorem mem_anyG {α : Type} {φ : α → Prop} {P : α → SepProp} {m : DataMem} (x : α) (hφ : φ x)
    (h : m ⊨ P x) : m ⊨ ∃∗ y, ⌜φ y⌝ ∗ P y :=
  SepProp.Satisfies.mono
    (SepProp.entails_trans (SepProp.pure_intro hφ) (sepExists_intro (P := fun y => ⌜φ y⌝ ∗ P y) x)) h

omit [XHost] in
/-- A memory that satisfies `∃∗ x, P x` satisfies `P x` for some `x`. -/
theorem satisfies_sepExistsG {α : Sort _} {P : α → SepProp} {m : DataMem} (h : m ⊨ ∃∗ x, P x) :
    ∃ x, m ⊨ P x := by
  obtain ⟨hp, ⟨x, hx⟩, hk⟩ := h
  exact ⟨x, hp, hx, hk⟩

omit [XHost] in
/-- A memory that satisfies `⌜φ⌝ ∗ P` witnesses `φ` and satisfies `P`. -/
theorem satisfies_pureLG {φ : Prop} {P : SepProp} {m : DataMem} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨hh, hQ, hk⟩ := h
  simp only [pure_sepConj] at hQ
  exact ⟨hQ.1, hh, hQ.2, hk⟩

omit [XHost] in
/-- **The weak table inside a frame is the table at SOME admissible words, with the frame.** The table stands
FIRST and everything else is one frame, because that is the shape one `xent` always reaches. -/
theorem any_outG (F : SepProp) (base : BitVec 64) (st : Store) (S : BitVec 64) :
    LAny base st S ∗ F =
      ∃∗ ws' : List (BitVec 64), ⌜ws'.length = lbvWords ∧ LbvImg.OK ⟨base, ws'⟩ st⌝ ∗
        (LbvImg.cells ⟨base, ws'⟩ S ∗ F) := by
  unfold LAny
  simp only [sepExists_sepConj_left, sepConj_assoc]

omit [XHost] in
/-- The one step every branch after a lending takes: name the words the callee left, with their two facts. -/
theorem any_splitG {F : SepProp} {base S : BitVec 64} {st : Store} {m : DataMem}
    (hm : m ⊨ LAny base st S ∗ F) :
    ∃ ws' : List (BitVec 64), ws'.length = lbvWords ∧ LbvImg.OK ⟨base, ws'⟩ st ∧
      m ⊨ LbvImg.cells ⟨base, ws'⟩ S ∗ F := by
  rw [any_outG] at hm
  obtain ⟨ws', hm1⟩ := satisfies_sepExistsG hm
  obtain ⟨⟨hl, ho⟩, hm2⟩ := satisfies_pureLG hm1
  exact ⟨ws', hl, ho, hm2⟩

inductive SCut (W : KView) where
  | slow
  | go (pre : List H) (j : Nat) (e : H) (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat)

/-- **The registers and the facts at `infer_guard__ggo`**. -/
def GoPre (n : Nat) (y : KArgs (KView.withEnv W) GArg) (t : MachineData) (o : GOpen W) (pre : List H)
    (j : Nat) (e : H) (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = o.bp W t y.a.i ∧ s.regs.rbp.toBitVec = o.bp W t y.a.i ∧
    s.regs.rbx.toBitVec.toNat = e ∧ s.regs.r12 = t.regs.r12 ∧
    s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    StackArea y.lo t.regs.rsp.toBitVec ∧ y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
    y.lim.toNat ≤ (o.bp W t y.a.i).toNat ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧ y.a.i < 2 ^ 32 ∧ y.a.D < 2 ^ 29 ∧
    o.nP = y.a.tb.numParams ∧ o.nP < 2 ^ 32 ∧
    (o.bp W t y.a.i).toNat + 88 + gZ o.nP y.a.i = t.regs.rsp.toBitVec.toNat ∧
    j ≤ y.a.i ∧ pre.length ≤ j ∧
    RunsTo (checkProjGuardHF2 (K y.fe n y.e) y.fe y.a.D (y.a.tb.entryH y.a.i) y.a.us y.σ) y.σ.store.ctx
      (guardRowsHF2 (askK (K y.fe n y.e) o.gs y.a.D o.nP y.a.i) pre.reverse (y.a.i - j) (y.a.D + o.nP + j) e) σ ∧
    LiveE σ.store e ∧ (∀ h ∈ pre, LiveE σ.store h) ∧ o.g < 2 ^ 32 ∧
    σ.store.decodeL o.g = some o.gs ∧ Level.zeronessOf o.gs ≠ .never ∧
    KRep (KView.withEnv W) y.fe x σ ∧ KGeom (KView.withEnv W) y.x x ∧ Grown y.σ.store σ ∧
    φ ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ.store y.x.img x.img ∧ KAcc (KView.withEnv W) y.S y.B y.x

/-- **The memory at `infer_guard__ggo`**: the counter `j` at `8(%rbp)`, the row count at `16(%rbp)`, the rows at
`64(%rbp)`, the rest of the buffer any bytes. -/
def GoMemC (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR)
    (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W)
    (pre : List H) (j : Nat) (x : KImg (KView.withEnv W)) (φ : Nat) (ws : List (BitVec 64)) : SepProp :=
  Body.BFrame ra t ∗
    ((((o.bp W t y.a.i) ↦₆₄ BitVec.ofNat 64 (gZ o.nP y.a.i)) ∗ ((o.bp W t y.a.i + 8#64) ↦₆₄ BitVec.ofNat 64 j) ∗
        ((o.bp W t y.a.i + 16#64) ↦₆₄ BitVec.ofNat 64 pre.length) ∗
        ((o.bp W t y.a.i + 24#64) ↦₆₄ BitVec.ofNat 64 y.a.i) ∗
        ((o.bp W t y.a.i + 32#64) ↦₆₄ BitVec.ofNat 64 o.nP) ∗
        ((o.bp W t y.a.i + 40#64) ↦₆₄ BitVec.ofNat 64 o.g) ∗ ((o.bp W t y.a.i + 48#64) ↦₆₄ BitVec.ofNat 64 y.a.D) ∗
        memRegion (o.bp W t y.a.i + 56#64) 8 ∗
        RowCells (o.bp W t y.a.i + 64#64) pre ∗
        memRegion (o.bp W t y.a.i + BitVec.ofNat 64 (64 + 16 * pre.length))
          (gZ o.nP y.a.i - 64 - 16 * pre.length)) ∗
      ((((X86WP.Heap.pointsToWords32 y.B x.img.us) ∗ LbvImg.cells ⟨(L.lbvI x.kept).base, ws⟩ y.S ∗
            KRestLbvG (KView.withEnv W) L2 KR L y.S y.B x) ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((o.bp W t y.a.i).toNat - y.lo.toNat)) ∗ R))

/-- **The memory at `infer_guard__ggo`**: `GoMemC` at SOME admissible words. The cut cannot name the words,
because the call to `has_loose_bvar` hands the table back with others. -/
def GoMem (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR)
    (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W)
    (pre : List H) (j : Nat) (x : KImg (KView.withEnv W)) (φ : Nat) (st : Store) : SepProp :=
  ∃∗ ws : List (BitVec 64),
    ⌜ws.length = lbvWords ∧ LbvImg.OK ⟨(L.lbvI x.kept).base, ws⟩ st⌝ ∗
      GoMemC W L2 KR L y R ra t o pre j x φ ws

/-- The cut table of part SLOW. -/
def scuts (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR) (n : Nat)
    (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W) :
    Cuts (SCut W) where
  lab
    | .slow => "infer_guard__gslow"
    | .go .. => "infer_guard__ggo"
  pre
    | .slow => fun s => SlowPre W K n y t o s
    | .go pre j e σ x φ => fun s => GoPre W K n y t o pre j e σ x φ s
  mem
    | .slow => fun _ => SepProp.Satisfies (SlowMem W y R ra t o)
    | .go pre j _ σ x φ => fun _ => SepProp.Satisfies (GoMem W L2 KR L y R ra t o pre j x φ σ.store)
  meas
    | .slow => fun _ => y.a.i + 2
    | .go _ j .. => fun _ => y.a.i + 1 - j

/-- The region of `infer_guard__gslow`. -/
theorem r_slow (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR) {k : Nat}
    (hk : XInfixAt InferGuard.code k) (n : Nat) {ni : Nat} (hni : ni + 512 ≤ cStackSlack)
    (hil : (instListI (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst_list"))
    (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W) :
    (scuts W K L2 KR L n y R ra t o).Region ((guardC2 W K n).Outcome 0 y R ra t) .slow := by
  xenter hk
  obtain ⟨hsp, hbp, h13, h12, hdf, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32, hD29, hnP, hnP32,
    hlen, hmod, hlr, hlacc, hg32, hdg, hzn, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := hpre
  have htl := t.regs.rsp.toBitVec.isLt
  have hgZb : gZ o.nP y.a.i < 2 ^ 40 := by unfold gZ; omega
  have hnw0 : (o.bp W t y.a.i).toNat ≤ t.regs.rsp.toBitVec.toNat := by
    refine Nat.le_of_not_lt fun hc => ?_
    refine region_clashG (a := t.regs.rsp.toBitVec) (b := y.lo) (k := 8)
      (n := (o.bp W t y.a.i).toNat - y.lo.toNat) (X := ?X) hmem ?he (by decide) ?hin
    case he =>
      simp only [SlowMem, Body.BFrame]
      xent
    case hin =>
      have := harea.1
      simp only [BitVec.toNat_sub]; omega
  have hnw : (o.bp W t y.a.i).toNat + 88 + gZ o.nP y.a.i = t.regs.rsp.toBitVec.toNat := by
    have hbv : (o.bp W t y.a.i).toNat = (t.regs.rsp.toBitVec - 88#64 - BitVec.ofNat 64 (gZ o.nP y.a.i)).toNat := rfl
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hbv
    omega
  have hB' : y.B = s.regs.r15.toBitVec := by rw [h15, hB]
  have hS' : y.S = s.regs.r14.toBitVec := by rw [h14, hS]
  have hspN : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := by rw [hsp, hbp]
  have hbpN : s.regs.rbp.toBitVec.toNat + 88 + gZ o.nP y.a.i = t.regs.rsp.toBitVec.toNat := by rw [hbp]; exact hnw
  have hlimN : y.lim.toNat ≤ s.regs.rbp.toBitVec.toNat := by rw [hbp]; exact hlim
  have hwbp : WrOK s.regs.rbp.toBitVec (gZ o.nP y.a.i) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hlo; omega)
  have hgZ : 80 + 16 * y.a.i + 4 * o.nP ≤ gZ o.nP y.a.i := by unfold gZ; omega
  have hac : s.regs.r13.toBitVec = s.regs.rbp.toBitVec + BitVec.ofNat 64 (80 + 16 * y.a.i) := by
    rw [h13, hbp]; rfl
  have hacN : s.regs.r13.toBitVec.toNat = s.regs.rbp.toBitVec.toNat + 80 + 16 * y.a.i := by
    rw [hac]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hr32 := (live_factsG hrep.1 hlr).2.2.2.2
  simp only [SlowMem]
  rw [← h13, ← hbp, KCells_eqG, hB']
  xrun hk
  have htop : s.regs.r13.toBitVec + BitVec.ofNat 64 o.nP * 4#64 - BitVec.ofNat 64 (4 * o.acc.length) =
      s.regs.r13.toBitVec := by
    rw [hlen]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hlo0 : y.lo.toNat + ni + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hspN]; unfold cStackSlack at hlo hni; omega
  have hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by rw [hspN]; unfold cStackSlack at hlo; omega
  have hsp8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_inG harea (by rw [hsp8]; omega)
    (by rw [hsp8, hspN]; omega)
  have hgZ16 : gZ o.nP y.a.i % 16 = 0 := by unfold gZ; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hspN]; omega
  xcallK2 hil with (⟨y.S, y.B, y.fe, o.x, o.σ, o.φ, y.e, y.lo, y.lim,
      (⟨o.r, s.regs.r13.toBitVec + BitVec.ofNat 64 o.nP * 4#64, o.acc, 0⟩ : IL)⟩ : KArgs (KView.withEnv W) IL)
      (frame := F1)
  case hmem =>
    simp only [KAt, KCells_eqG, GuardSig.IL.cells]
    rw [htop, hB', hspN]
    xent
  case h14 => exact hS'.symm
  case h15 => exact hB'.symm
  case hregs =>
    refine ⟨?_, rfl, ?_, rfl, hlr, hlacc, ?_⟩
    · show (BitVec.ofNat 64 o.r).toNat = o.r
      rw [BitVec.toNat_ofNat]; omega
    · show (BitVec.ofNat 64 o.nP).toNat = o.acc.length
      rw [BitVec.toNat_ofNat, hlen]; omega
    · show 4 * o.acc.length ≤ (s.regs.r13.toBitVec + BitVec.ofNat 64 o.nP * 4#64).toNat
      rw [hlen]; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlo
  case hneed => show y.lo.toNat + ni + 8 ≤ s.regs.rsp.toBitVec.toNat; exact hlo0
  case hacc => exact hacc.of_geom hgeo
  case hxacc =>
    show RdOK (s.regs.r13.toBitVec + BitVec.ofNat 64 o.nP * 4#64 - BitVec.ofNat 64 (4 * o.acc.length))
      (4 * o.acc.length)
    rw [htop]
    refine RdOK.within_wr hwbp ?_
    rw [hac, hlen]; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s3 hg' hm'
    exact Runs.done (Or.inl (by
      rw [guardC2_outcome]; exact rmC.out_end_of _ hg' h14 h15 hkept (end_anyG hm' (by xent))))
  case hret =>
    intro s1 r' σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hm1' : instListHF2 o.r o.acc 0 o.σ = .ok (r', σ1) := hm1
    obtain ⟨hax1, hlv1⟩ := hres1
    have hax1' : s1.regs.rax.toBitVec.toNat = r' := hax1
    have hr'32 : r' < 2 ^ 32 := hlv1.lt32 hrep1.1.wf
    simp only [KAt, KCells_eqG, GuardSig.IL.cells]
    rw [htop, hB', hspN]
    xrun hk
    xcut (.go [] 0 r' σ1 x1 φ1)
    case pre =>
      refine ⟨hsp, hbp, zx32 hax1' hr'32, h12, rfl, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt,
        hi32, hD29, hnP, hnP32, hnw, Nat.zero_le _, Nat.le_refl _, ?_, hlv1, fun p hp => absurd hp List.not_mem_nil,
        hg32, ConLecheX86.Link.decodeL_ext hext1 hdg, hzn, hrep1, hgeo.trans hgeo1, hext.step hext1,
        Nat.le_trans hφ1 hφ, (KPadsKept.transC hext.extC (.of_ext hext1) hext_pk hext1_pk), hacc⟩
      rw [Nat.sub_zero, Nat.add_zero]
      exact RunsTo.bind (c := instListHF2 o.r o.acc) hmod hm1' hext1
    case mem =>
      have hm2 := sat_weakenG hm (by xent)
        (words32_regionG (o.acc.reverse.map (BitVec.ofNat 32)) s.regs.r13.toBitVec (by simp; omega))
      rw [List.length_map, List.length_reverse, hlen] at hm2
      rw [KRest_splitG (KR := KR) (L := L)] at hm2
      simp only [GoMem]
      refine mem_anyG (L.lbvI x1.kept).ws ⟨(L.ok hrep1.2.2.2.2).1, (L.ok hrep1.2.2.2.2).2.2⟩ ?_
      simp only [GoMemC, RowCells]
      rw [← hbp, buf_joinG _ _ _ hi32 hnP32, ← hac, hB']
      simp only [List.length_nil]
      exact SepProp.Satisfies.mono (by xent) hm2
    case meas => omega

set_option maxHeartbeats 4000000 in
/-- The region of `infer_guard__ggo`. -/
theorem r_go (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR) {k : Nat}
    (hk : XInfixAt InferGuard.code k) (n : Nat) {nf nn : Nat}
    (hnf : nf + 512 ≤ cStackSlack) (hnn : nn + 512 ≤ cStackSlack)
    (hlb : hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar"))
    (hcf : CtxFree (KView.withEnv W)) (hfv : (ctxOpenK (KView.withEnv W) opF2 nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hi1 : (inst1I (KView.withEnv W) nn).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData) (o : GOpen W)
    (hrows : RowsGoal W K n y R ra t) (pre : List H) (j : Nat) (e : H) (σ : RState)
    (x : KImg (KView.withEnv W)) (φ : Nat) :
    (scuts W K L2 KR L n y R ra t o).Region ((guardC2 W K n).Outcome 0 y R ra t) (.go pre j e σ x φ) := by
  xenter hk
  simp only [GoMem]
  refine wpS_sepExistsG (fun ws => wpS_pureLG (fun hws => ?_))
  obtain ⟨hwlen, hwok⟩ := hws
  obtain ⟨hsp, hbp, hbx, h12, hdf, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32, hD29, hnP, hnP32,
    hnw, hji, hpl, hmod, hle, hlpre, hg32, hdg, hzn, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := hpre
  have hB' : y.B = s.regs.r15.toBitVec := by rw [h15, hB]
  have hS' : y.S = s.regs.r14.toBitVec := by rw [h14, hS]
  have hlbase : (L.lbvI x.kept).base.toNat + 8 * lbvWords ≤ 2 ^ 64 := (L.ok hrep.2.2.2.2).2.1
  have hlaccS : LbvImg.acc ⟨(L.lbvI x.kept).base, ws⟩ s.regs.r14.toBitVec := by
    rw [← hS']; exact L.acc (hacc.of_geom hgeo).2.2.2.2
  obtain ⟨kw, hrep', hgeo', haccw, hjoinw⟩ :=
    kept_atG (KView.withEnv W) L2 KR L hrep (hacc.of_geom hgeo) hgeo ws hwlen hwok
  refine wpS_entG (P' := Body.BFrame ra t ∗
    (((s.regs.rbp.toBitVec ↦₆₄ BitVec.ofNat 64 (gZ o.nP y.a.i)) ∗
        ((s.regs.rbp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 j) ∗
        ((s.regs.rbp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 pre.length) ∗
        ((s.regs.rbp.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 y.a.i) ∗
        ((s.regs.rbp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 o.nP) ∗
        ((s.regs.rbp.toBitVec + 40#64) ↦₆₄ BitVec.ofNat 64 o.g) ∗ ((s.regs.rbp.toBitVec + 48#64) ↦₆₄ BitVec.ofNat 64 y.a.D) ∗
        memRegion (s.regs.rbp.toBitVec + 56#64) 8 ∗
        RowCells (s.regs.rbp.toBitVec + 64#64) pre ∗
        memRegion (s.regs.rbp.toBitVec + BitVec.ofNat 64 (64 + 16 * pre.length))
          (gZ o.nP y.a.i - 64 - 16 * pre.length)) ∗
      (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ KRestLbvG (KView.withEnv W) L2 KR L y.S y.B x ∗
        LbvImg.cells ⟨(L.lbvI x.kept).base, ws⟩ s.regs.r14.toBitVec ∗
        KnotWords y.S y.lim φ y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))) ?_ ?_
  · simp only [GoMemC]
    rw [hbp, hsp, ← hB', ← hS']
    xent
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB']; exact (hacc.of_geom hgeo).1.2.1
  obtain ⟨he0, he3, hwl, -, he32⟩ := live_factsG hrep.1 hle
  have hbxl : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.us.length := by rw [hbx]; exact he3
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbx]; exact he32
  have hok := hrep.1
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.1 hle
  have hbpN : s.regs.rbp.toBitVec.toNat + 88 + gZ o.nP y.a.i = t.regs.rsp.toBitVec.toNat := by rw [hbp]; exact hnw
  have hspN : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := by rw [hsp, hbp]
  have hlimN : y.lim.toNat ≤ s.regs.rbp.toBitVec.toNat := by rw [hbp]; exact hlim
  have hwbp : WrOK s.regs.rbp.toBitVec (gZ o.nP y.a.i) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hlo; omega)
  have hgZ : 80 + 16 * y.a.i + 4 * o.nP ≤ gZ o.nP y.a.i := by unfold gZ; omega
  xstep 1
  xstep 1
  rw [hbx]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hBw (fun hUg => ?_)
  obtain ⟨rg1, ag1⟩ := hUg.unit s.regs.rbx.toBitVec 4 1 rfl (by omega)
  obtain ⟨rg2, ag2⟩ := hUg.unit s.regs.rbx.toBitVec 8 2 rfl (by omega)
  xstep 5
  ·
    xend
    rw [guardC2_outcome]
    exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept (end_anyG hm (by xent))
  rotate_left
  ·
    xrun hk
    rename_i h7 hjne _
    obtain ⟨dom, body, rfl⟩ := tag_eq7G hok.arena hv0 h7
    have hpw := pi_wordG hok.arena hv0
    obtain ⟨hld, hlbd⟩ := pi_liveG hok.wf hv0
    have hd32 := (live_factsG hok hld).2.2.2.2
    have hb32 := (live_factsG hok hlbd).2.2.2.2
    have hjlt : j < y.a.i := by
      have : j ≠ y.a.i := by
        intro h; rw [h] at hjne; simp at hjne
      omega
    have hrsi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = body := by
      rw [hbx]; exact unit_val hpw.2 hb32
    have htl := t.regs.rsp.toBitVec.isLt
    have hgZ16 : gZ o.nP y.a.i % 16 = 0 := by unfold gZ; omega
    have hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by rw [hspN]; unfold cStackSlack at hlo; omega
    have hsp8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := area_inG harea (by rw [hsp8]; omega)
      (by rw [hsp8, hspN]; omega)
    rw [area_split8G hlo8]
    refine X86WP.Mech.wpS_callR' (x := (⟨⟨σ.store, x.img, y.lim, y.lo⟩,
        ⟨(L.lbvI x.kept).base, ws⟩⟩ : LbvArgs)) (D := 8) (F := ?frame)
      (by xtgt) hlb (by omega) (by decide) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
    case hmem =>
      simp only [hasLooseBVarC, lbvReadC, LbvCells, RdCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, KnotWords, LimitCell]
      rw [← hS']
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspN]; omega
    case hdf => exact hdf
    case hargs =>
      refine ⟨hok, by show y.lo.toNat + 64 ≤ y.lim.toNat; unfold cStackSlack at hlo; omega,
        hwlen, hlbase, hwok, ?_⟩
      show (σ.store.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat).isSome = true
      rw [hrsi]
      obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.1 hlbd
      exact ConLecheX86.Link.decodeE_isSome_of_view hok.wf hvb
    case hacc =>
      refine ⟨hBw, ?_, harea8, hlaccS⟩
      show RdOK (s.regs.r14.toBitVec + 56#64) 8
      rw [← hS']
      exact RdOK.within_wr (hacc.of_geom hgeo).1.1 (by simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact StackArea.guard (slack := 0) harea8 (by omega)
    case hend =>
      intro ra' a' s3 hg' hm'
      exact Runs.done (Or.inl (by
        rw [guardC2_outcome]; exact rmC.out_end_of _ hg' h14 h15 hkept (end_anyG hm' (by xent))))
    case hret =>
      intro s1 hres
      obtain ⟨b, hb, hax⟩ := hres
      have hb' : looseBVarBS σ.store body 0 = some b := by rw [← hrsi]; exact hb
      have hm1 := hlb_run hb'
      simp only [hasLooseBVarC, lbvReadC, post_eq, RdCells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hax ⊢
      have hax' : s1.regs.rax.toBitVec.toNat = b.toNat := hax
      refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hBw (fun hUh => ?_)
      obtain ⟨rh1, ah1⟩ := hUh.unit s.regs.rbx.toBitVec 4 1 rfl (by omega)
      obtain ⟨rh2, ah2⟩ := hUh.unit s.regs.rbx.toBitVec 8 2 rfl (by omega)
      xstep 5
      rotate_left
      ·
        rename_i _ hz _ _
        have hbt := resB_true hax' hz
        subst hbt
        have hZ16 : 16 ≤ gZ o.nP y.a.i - 64 - 16 * pre.length := by omega
        rw [row_carve s.regs.rbp.toBitVec pre.length _ hZ16 (by omega)]
        have hw72 : WrOK (s.regs.rbp.toBitVec + BitVec.ofNat 64 pre.length <<< 4 + 72#64) 4 := hwbp.within (by
          rw [shl4G]; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
        xrun hk
        have hrd : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 =
            BitVec.ofNat 32 dom := by
          rw [hbx]; exact hpw.1
        rw [hrd, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
        have hlo0 : y.lo.toNat + nf + 8 ≤ s.regs.rsp.toBitVec.toNat := by
          rw [hspN]; unfold cStackSlack at hlo hnf; omega
        have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hspN]; omega
        refine wpS_entG (P' := LAny (L.lbvI x.kept).base σ.store s.regs.r14.toBitVec ∗ _) (by xent) ?_
        rw [any_outG]
        refine wpS_sepExistsG (fun wsT => wpS_pureLG (fun hwT => ?_))
        obtain ⟨hwTl, hwTo⟩ := hwT
        obtain ⟨kwT, hrepT, hgeoT, haccT, hjoinT⟩ :=
          kept_atG (KView.withEnv W) L2 KR L hrep (hacc.of_geom hgeo) hgeo wsT hwTl hwTo
        xcallKF2 hfv with (⟨y.S, y.B, y.fe, { x with kept := kwT }, σ, φ, y.e, y.lo, y.lim,
            (⟨y.a.D + o.nP + j, dom, true⟩ : OA)⟩ : KArgs (KView.withEnv W) OA) (frame := F1)
        case hxi => trivial
        case hxf => exact AfterOne.first _ _
        case hmem =>
          simp only [KAt, KCells_eqG, hjoinT y.S y.B, KnotWords, LimitCell]
          rw [← hB', ← hS', area_split8G hlo8]
          xent
        case h14 => exact hS'.symm
        case h15 => exact hB'.symm
        case hregs =>
          refine ⟨?_, ?_, ⟨fun _ => rfl, fun _ => rfl⟩, hld⟩
          · show (BitVec.ofNat 64 (y.a.D + (o.nP + j))).toNat = y.a.D + o.nP + j
            rw [BitVec.toNat_ofNat]; omega
          · show (BitVec.setWidth 64 (BitVec.ofNat 32 dom)).toNat = dom
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        case hrep => exact hrepT
        case hn => exact Nat.le_trans hφ hφt
        case htop => exact Nat.le_trans hφ hφt
        case hlo => exact hlo
        case hneed => show y.lo.toNat + nf + 8 ≤ s.regs.rsp.toBitVec.toNat; exact hlo0
        case hacc => exact haccT
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => rfl
        case hend =>
          intro ra' a' s3 hg' hm'
          exact Runs.done (Or.inl (by
            rw [guardC2_outcome]; exact rmC.out_end_of _ hg' h14 h15 hkept (end_anyG hm' (by xent))))
        case hret =>
          intro s2 v σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          have hX2 : σ.store.Ext σ2.store := hext2
          have hX2_pk := hext2_pk
          have hG2 : KGeom (KView.withEnv W) y.x x2 := hgeoT.trans hgeo2
          have hΦ2 : φ2 ≤ y.φ := Nat.le_trans hφ2 hφ
          have hm2' : openC opF2 (y.a.D + o.nP + j) dom true σ = .ok (v, σ2) := hm2
          have hrun := RunsTo.opened (hmod.same (by
            rw [show y.a.i - j = (y.a.i - (j + 1)) + 1 by omega]; exact goRows_row hv0 hm1)) openOK_opF2 (hcf.strict hrep) hrep.1.wf2 hld hm2'
          have hrepo := hcf.rep (ctxAt (y.a.D + o.nP + j) v σ.store.ctx) hrep2
          obtain ⟨hax2, hlv2⟩ := hres2
          have hax2' : s2.regs.rax.toBitVec.toNat = v := hax2
          have hv2 := hX2.viewE? hv0
          have hpw2 := pi_wordG hrep2.1.arena hv2
          obtain ⟨-, he3', -, -, -⟩ := live_factsG hrep2.1 (hle.ext hX2)
          have hbxl2 : s.regs.rbx.toBitVec.toNat + 3 ≤ x2.img.us.length := by rw [hbx]; exact he3'
          have hBw2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
            rw [← hB']; exact (hacc.of_geom hG2).1.2.1
          have hv32 : v < 2 ^ 32 := hlv2.lt32 hrep2.1.wf
          simp only [KAt, KCells_eqG]
          rw [hB']
          refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x2.img.us) (by xent) hBw2 (fun hUi => ?_)
          obtain ⟨ri2, ai2⟩ := hUi.unit s.regs.rbx.toBitVec 8 2 rfl (by omega)
          xrun hk
          have hlo1 : y.lo.toNat + nn + 8 ≤ s.regs.rsp.toBitVec.toNat := by
            rw [hspN]; unfold cStackSlack at hlo hnn; omega
          xcallK2 hi1 with (⟨y.S, y.B, y.fe, x2, putCtx σ2 (ctxAt (y.a.D + o.nP + j) v σ.store.ctx), φ2, y.e, y.lo, y.lim, (⟨body, v, 0⟩ : HHN)⟩ :
              KArgs (KView.withEnv W) HHN) (frame := F2)
          case hmem =>
            simp only [KAt, KCells_eqG]
            rw [hB']
            xent
          case h14 => exact hS'.symm
          case h15 => exact hB'.symm
          case hregs =>
            refine ⟨?_, zx32 hax2' hv32, rfl, (show LiveE σ2.store body from hlbd.ext hX2), hlv2⟩
            show (BitVec.setWidth 64 (x2.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = body
            rw [hbx]; exact unit_val hpw2.2 hb32
          case hrep => exact hrepo
          case hn => exact Nat.le_trans hΦ2 hφt
          case htop => exact Nat.le_trans hΦ2 hφt
          case hlo => exact hlo
          case hneed => show y.lo.toNat + nn + 8 ≤ s.regs.rsp.toBitVec.toNat; exact hlo1
          case hacc => exact hacc.of_geom hG2
          case hxacc => trivial
          case harea => exact harea8
          case hal => exact hal0
          case hdf => rfl
          case hend =>
            intro ra' a' s3 hg' hm'
            exact Runs.done (Or.inl (by
              rw [guardC2_outcome]; exact rmC.out_end_of _ hg' h14 h15 hkept (end_anyG hm' (by xent))))
          case hret =>
            intro s3 b' σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            have hX3 : (putCtx σ2 (ctxAt (y.a.D + o.nP + j) v σ.store.ctx)).store.Ext σ3.store := hext3
            have hm3' : inst1HF2 body v 0 (putCtx σ2 (ctxAt (y.a.D + o.nP + j) v σ.store.ctx)) = .ok (b', σ3) := hm3
            obtain ⟨hax3, hlv3⟩ := hres3
            have hax3' : s3.regs.rax.toBitVec.toNat = b' := hax3
            have hb'32 : b' < 2 ^ 32 := hlv3.lt32 hrep3.1.wf
            simp only [KAt, KCells_eqG]
            xrun hk
            have hXo : ExtC σ.store (putCtx σ2 (ctxAt (y.a.D + o.nP + j) v σ.store.ctx)).store := (ExtC.of_ext hX2).withCtx _
            have hX03 : ExtC σ.store σ3.store := hXo.snoc hX3
            have hX03_pk : KPadsKept σ.store σ3.store x.img x3.img := KPadsKept.transC hXo (.of_ext hX3) hX2_pk hext3_pk
            have hdg3 : σ3.store.decodeL o.g = some o.gs := ConLecheX86.Link.decodeL_ext hX3 ((decodeL_put _ _).trans (ConLecheX86.Link.decodeL_ext hX2 hdg))
            xcut (.go (pre ++ [dom]) (j + 1) b' σ3 x3 φ3)
            case pre =>
              refine ⟨hsp, hbp, zx32 hax3' hb'32, h12, rfl, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt,
                hi32, hD29, hnP, hnP32, hnw, by omega, by rw [List.length_append, List.length_singleton]; omega, ?_, hlv3,
                ?_, hg32, hdg3, hzn, hrep3, hG2.trans hgeo3,
                ((hext.step hX2).put _).step hX3, Nat.le_trans hφ3 hΦ2, KPadsKept.transC hext.extC hX03 hext_pk hX03_pk, hacc⟩
              · rw [List.reverse_append, ← Nat.add_assoc]
                exact RunsTo.bind (c := inst1HF2 body v) hrun hm3' hX3
              · intro p hp
                rcases List.mem_append.1 hp with hp | hp
                · exact LiveE.extC (hlpre p hp) hX03
                · rw [List.mem_singleton] at hp; subst hp; exact LiveE.extC hld hX03
            case mem =>
              rw [BitVec.ofNat_add_ofNat, hspN, show BitVec.ofNat 64 pre.length + 1#64 = BitVec.ofNat 64 (pre.length + 1) from BitVec.ofNat_add_ofNat ..] at hm
              rw [KRest_splitG (KR := KR) (L := L)] at hm
              simp only [GoMem]
              refine mem_anyG (L.lbvI x3.kept).ws ⟨(L.ok hrep3.2.2.2.2).1, (L.ok hrep3.2.2.2.2).2.2⟩ ?_
              simp only [GoMemC]
              rw [← hbp, ← row_close s.regs.rbp.toBitVec pre dom]
              simp only [List.length_append, List.length_singleton]
              rw [show gZ o.nP y.a.i - 64 - 16 * (pre.length + 1) = gZ o.nP y.a.i - 64 - 16 * pre.length - 16 by
                omega]
              xsep hm
            case meas => omega
      ·
        xrun hk
        rename_i _ hz
        have hbf := resB_false hax' hz
        subst hbf
        xcut (.go pre (j + 1) body σ x φ)
        case pre =>
          refine ⟨hsp, hbp, hrsi, h12, rfl, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32, hD29, hnP,
            hnP32, hnw, by omega, by omega, ?_, hlbd, hlpre, hg32, hdg, hzn, hrep, hgeo, hext, hφ, hext_pk, hacc⟩
          rw [← Nat.add_assoc]
          exact hmod.same (by rw [show y.a.i - j = (y.a.i - (j + 1)) + 1 by omega]; exact goRows_skip hv0 hm1)
        case mem =>
          rw [BitVec.ofNat_add_ofNat, hspN, ← hB', ← hS'] at hm
          obtain ⟨wsF, hwFl, hwFo, hm⟩ := any_splitG (SepProp.Satisfies.mono
            (Q := LAny (L.lbvI x.kept).base σ.store y.S ∗ _) (by xent) hm)
          simp only [GoMem]
          refine mem_anyG wsF ⟨hwFl, hwFo⟩ ?_
          simp only [GoMemC, KnotWords, LimitCell]
          rw [← hbp, area_split8G (r := s.regs.rbp.toBitVec) (by rw [← hspN]; exact hlo8)]
          xsep hm
        case meas => omega
  ·
    intro m0 hm0
    xgoto hk hm0
    xstep 4
    rename_i h7 hjeq _ _
    obtain ⟨dom, body, rfl⟩ := tag_eq7G hok.arena hv0 h7
    have hpw := pi_wordG hok.arena hv0
    obtain ⟨hld, hlb⟩ := pi_liveG hok.wf hv0
    have hd32 := (live_factsG hok hld).2.2.2.2
    have hb32 := (live_factsG hok hlb).2.2.2.2
    have hj : j = y.a.i := by
      have := congrArg BitVec.toNat hjeq; simp only [BitVec.toNat_ofNat] at this; omega
    subst hj
    have hZ16 : 16 ≤ gZ o.nP y.a.i - 64 - 16 * pre.length := by omega
    rw [row_carve s.regs.rbp.toBitVec pre.length _ hZ16 (by omega)]
    have htl := t.regs.rsp.toBitVec.isLt
    have hw72 : WrOK (s.regs.rbp.toBitVec + BitVec.ofNat 64 pre.length <<< 4 + 72#64) 4 := hwbp.within (by
      rw [shl4G]; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
    xrun hk stops ["infer_guard__gcheck"]
    refine exit_runs fun m' hm' => ?_
    have hrd : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 =
        BitVec.ofNat 32 dom := by
      rw [hbx]; exact hpw.1
    have hcnt : BitVec.ofNat 64 pre.length + 1#64 = BitVec.ofNat 64 (pre ++ [dom]).length := by
      rw [List.length_append, List.length_singleton]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hrd, hcnt] at hm'
    refine runs_trans (hrows { o with σ := σ, x := { x with kept := kw }, φ := φ }
        (pre ++ [dom]) _ ?_ m' ?_)
      (fun st hst => Runs.done (Or.inl hst))
    · refine ⟨hsp, hbp, h12, hdf, hkept, h14, h15, hS, hB, hal, harea, hlo, hlim, hφn, hφt, hi32, hD29, hnP, hnP32,
        ?_, ?_, ?_, hg32, hdg, hzn, hrep', hgeo', hext, hφ, hext_pk, hacc⟩
      · rw [List.length_append, List.length_singleton]; omega
      · exact hmod.same (by rw [Nat.sub_self, goRows_last hv0, List.reverse_cons, List.reverse_reverse])
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hlpre p hp
        · rw [List.mem_singleton] at hp; subst hp; exact hld
    · refine SepProp.Satisfies.mono ?_ hm'
      simp only [RowsMem]
      rw [show GOpen.bp W t y.a.i { o with σ := σ, x := { x with kept := kw }, φ := φ } =
            s.regs.rbp.toBitVec from hbp.symm,
        ← row_close s.regs.rbp.toBitVec pre dom, KCells_eqG, hjoinw y.S y.B, ← hB', ← hS',
        ← hspN]
      simp only [List.length_append, List.length_singleton]
      rw [show gZ o.nP y.a.i - 64 - 16 * (pre.length + 1) = gZ o.nP y.a.i - 64 - 16 * pre.length - 16 by omega]
      xent

/-- **Part SLOW**: from `infer_guard__gslow`, every run reaches `infer_guard`'s outcome, given the part from
`infer_guard__gcheck` (`RowsGoal`). -/
theorem slow_runs (L2 : Lim2) (KR : KeptKRel L2 (KView.withEnv W)) (L : KeptLbv L2 (KView.withEnv W) KR) {k : Nat}
    (hk : XInfixAt InferGuard.code k) (n : Nat) {ni nf nn : Nat}
    (hni : ni + 512 ≤ cStackSlack) (hnf : nf + 512 ≤ cStackSlack) (hnn : nn + 512 ≤ cStackSlack)
    (hil : (instListI (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst_list"))
    (hlb : hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar"))
    (hCF : CtxFree (KView.withEnv W)) (hco : (ctxOpenC (KView.withEnv W) nf).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hi1 : (inst1I (KView.withEnv W) nn).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (y : KArgs (KView.withEnv W) GArg) (R : SepProp) (ra : Int64) (t : MachineData)
    (hrows : RowsGoal W K n y R ra t) : SlowGoal W K n y R ra t := by
  intro o s hpre m hmem
  exact (scuts W K L2 KR L n y R ra t o).runs_label
    (fun
      | .slow => r_slow W K L2 KR L hk n hni hil y R ra t o
      | .go pre j e σ x φ => r_go W K L2 KR L hk n hnf hnn hlb hCF hco hi1 y R ra t o hrows pre j e σ x φ)
    .slow rfl (s := { s with dmem := m }) hpre hmem

end Slow

end ConLecheX86.F2.Prove.F7.Infer.Guard
