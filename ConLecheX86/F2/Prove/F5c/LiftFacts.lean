import ConLecheX86.Compose.LinkF8.Ct
import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.M3a.LevelInstLink
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F1.PvTele
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F5c.LiftFacts
import ConLecheX86.F2.Store.BehindKeep
import ConLecheX86.Prove.Kept.XGet

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FreshWords FreshW NameOK)

namespace ConLecheX86.F2.Prove.F5c.Lift.Facts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.Lift
open ConLecheX86.Prove.F5c.Lift.Facts (entry_of_node words_e words_n BvarOK.res NamesOK.res XRel.congr PairRel.congr SideRel.congr ext_res freshFor_shape ctPutS_live cvPutS_live constTyAtFH_hit constValAtFH_hit levels_decode viewE_of_decodeE)

/-! ## Spans -/

theorem span_eq {st : Store} (hwf : st.WF2) {h k : Nat} {eh ek : Entry} (hh : st.nodes[h]? = some eh)
    (hk : st.nodes[k]? = some ek) {i j : Nat} (hi : i < eh.node.units) (hj : j < ek.node.units)
    (he : h + i = k + j) : h = k := by
  rcases Nat.lt_trichotomy h k with hlt | heq | hgt
  · have := hwf.apart h eh k ek hh hk hlt
    simp only [Handle] at this; omega
  · exact heq
  · have := hwf.apart k ek h eh hk hh hgt
    simp only [Handle] at this; omega

/-! ## What the put does to the units -/

/-- **The units after the put**: the length is kept; a header unit is unchanged or has bit 10
cleared; every other unit inside a live node is unchanged, but units 6 and 7 of the node `k`. -/
structure WStep (st : Store) (k : Nat) (us us' : List (BitVec 32)) : Prop where
  len : us'.length = us.length
  hdr : ∀ (h : Nat) (ent : Entry), st.nodes[h]? = some ent →
    us'.getD h 0#32 = us.getD h 0#32 ∨ us'.getD h 0#32 = us.getD h 0#32 &&& ~~~1024#32
  inside : ∀ (h : Nat) (ent : Entry) (i : Nat), st.nodes[h]? = some ent → 0 < i → i < ent.node.units →
    ¬ (h = k ∧ (i = 6 ∨ i = 7)) → us'.getD (h + i) 0#32 = us.getD (h + i) 0#32

theorem WStep.refl (st : Store) (k : Nat) (us : List (BitVec 32)) : WStep st k us us :=
  ⟨rfl, fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ _ => rfl⟩

/-- `kr_fresh`'s units are a step. -/
theorem WStep.of_fresh {st : Store} (hwf : st.WF2) {k : Nat} {us us' : List (BitVec 32)} (hw : FreshW st us us') :
    WStep st k us us' := by
  refine ⟨hw.1, fun h ent _ => ?_, fun h ent i hh hi0 hi _ => ?_⟩
  · rcases hw.2 h with e | ⟨-, e⟩
    · exact Or.inl e
    · exact Or.inr e
  · rcases hw.2 (h + i) with e | ⟨hn, -⟩
    · exact e
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn
      obtain ⟨ent', hent', -⟩ := entry_of_node hv
      have := span_eq hwf hh hent' hi (Node.units_pos _) (by omega : h + i = (h + i) + 0)
      omega

/-- The write of unit `k + 6 + o / 4` (`o / 4 < 2`: unit 6 or 7 of the const node `k`, 8 units), after a step. -/
theorem WStep.put3 {st : Store} (hwf : st.WF2) {k : Nat} {ek : Entry} (hk : st.nodes[k]? = some ek)
    (hk8 : ek.node.units = 8) {us us' : List (BitVec 32)} (hs : WStep st k us us') {o : Nat} (ho : o / 4 < 2)
    (v : Nat) : WStep st k us (ConLecheX86.F2.Prove.Kept.CtPut.put3 o us' k v) := by
  have hother : ∀ j, j ≠ k + 6 + o / 4 →
      (ConLecheX86.F2.Prove.Kept.CtPut.put3 o us' k v).getD j 0#32 = us'.getD j 0#32 := fun j hj => by
    rw [ConLecheX86.F2.Prove.Kept.CtPut.put3_def]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
  refine ⟨?_, fun h ent hh => ?_, fun h ent i hh hi0 hi hn => ?_⟩
  · rw [ConLecheX86.F2.Prove.Kept.CtPut.put3_def, List.length_set]; exact hs.len
  · have hne : h ≠ k + 6 + o / 4 := by
      intro e
      have := span_eq hwf hh hk (Node.units_pos _) (by omega : 6 + o / 4 < ek.node.units)
        (by omega : h + 0 = k + (6 + o / 4))
      omega
    rw [hother h hne]; exact hs.hdr h ent hh
  · have hne : h + i ≠ k + 6 + o / 4 := by
      intro e
      have := span_eq hwf hh hk hi (by omega : 6 + o / 4 < ek.node.units) (by omega : h + i = k + (6 + o / 4))
      exact hn ⟨this, by omega⟩
    rw [hother (h + i) hne]; exact hs.inside h ent i hh hi0 hi hn

/-! ## Unit counts -/

theorem units_e {v : NodeE} (hs : (Node.e v).small = false) : 6 ≤ (Node.e v).units := by
  have := words_e v
  simp only [Node.units, hs, Bool.false_eq_true, ite_false]; omega

theorem units_l (v : NodeL) : (Node.l v).units = 6 := by
  cases v <;> rfl

theorem units_n (v : NodeN) : 6 ≤ (Node.n v).units := by
  have := words_n v
  simp only [Node.units, Node.small, Bool.false_eq_true, ite_false]; omega

theorem units_const (n us : Handle) : (Node.e (.const n us)).units = 8 := rfl

theorem small_of_fixed {v : Node} (hf : genFixed v = true) : v.small = false := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [genFixed, Node.small]

theorem small_of_var {v : Node} (hv : genVar v = true) : v.small = false := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [genVar, Node.small]

theorem units_of_small {v : Node} (hs : v.small = false) : v.units = 2 * v.words := by
  simp only [Node.units, hs, Bool.false_eq_true, ite_false]

/-- A 64-bit read inside a live node (units `j`, `j + 1`, `0 < j`) is unchanged by a step, unless it meets units 6,
7 of the node `k`. -/
theorem WStep.u64 {st : Store} {k : Nat} {us us' : List (BitVec 32)} (hs : WStep st k us us') {h : Nat} {v : Node}
    (hv : st.node? h = some v) {j : Nat} (hj : 0 < j) (hj2 : j + 2 ≤ v.units) (hk : h ≠ k ∨ j + 2 ≤ 6) :
    u64At us' (h + j) = u64At us (h + j) := by
  obtain ⟨ent, he, hent⟩ := entry_of_node hv
  have e0 : us'.getD (h + j) 0 = us.getD (h + j) 0 :=
    hs.inside h ent j he hj (by rw [hent]; omega) (fun h' => by
      obtain ⟨h1, h2⟩ := h'
      rcases h2 with h2 | h2 <;> rcases hk with hk | hk <;> omega)
  have e1 : us'.getD (h + j + 1) 0 = us.getD (h + j + 1) 0 := by
    rw [show h + j + 1 = h + (j + 1) by omega]
    exact hs.inside h ent (j + 1) he (by omega) (by rw [hent]; omega) (fun h' => by
      obtain ⟨h1, h2⟩ := h'
      rcases h2 with h2 | h2 <;> rcases hk with hk | hk <;> omega)
  unfold u64At; rw [e0, e1]

theorem WStep.w2 {st : Store} {k : Nat} {us us' : List (BitVec 32)} (hs : WStep st k us us') {h : Nat} {v : Node}
    (hv : st.node? h = some v) (h6 : 6 ≤ v.units) : u64At us' (h + 4) = u64At us (h + 4) :=
  hs.u64 hv (by omega) (by omega) (Or.inr (by omega))

/-- A unit inside a live node (`0 < i`) is unchanged by a step, unless it is unit 6 or 7 of the node `k`. -/
theorem WStep.u32 {st : Store} {k : Nat} {us us' : List (BitVec 32)} (hs : WStep st k us us') {h : Nat} {v : Node}
    (hv : st.node? h = some v) {i : Nat} (hi : 0 < i) (hi2 : i < v.units) (hk : h ≠ k ∨ i < 6) :
    us'.getD (h + i) 0#32 = us.getD (h + i) 0#32 := by
  obtain ⟨ent, he, hent⟩ := entry_of_node hv
  exact hs.inside h ent i he hi (by rw [hent]; exact hi2) (fun h' => by
    obtain ⟨h1, h2⟩ := h'
    rcases h2 with h2 | h2 <;> rcases hk with hk | hk <;> omega)

/-! ## Bit 11 after bit 10 is cleared -/

theorem fld11_clear32 (u : BitVec 32) :
    X86WP.Heap.fld ((u &&& ~~~1024#32).setWidth 64).toNat 11 1 = X86WP.Heap.fld (u.setWidth 64).toNat 11 1 := by
  have h : ((u &&& ~~~1024#32).setWidth 64).getLsbD 11 = (u.setWidth 64).getLsbD 11 := by simp
  rw [BitVec.getLsbD, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq] at h
  have a1 : ((u &&& ~~~1024#32).setWidth 64).toNat / 2 ^ 11 % 2 < 2 := Nat.mod_lt _ (by decide)
  have a2 : (u.setWidth 64).toNat / 2 ^ 11 % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [X86WP.Heap.fld_def, Nat.pow_one]
  by_cases e : (u.setWidth 64).toNat / 2 ^ 11 % 2 = 1
  · rw [e]; simp only [e, decide_true, decide_eq_true_eq] at h; exact h
  · have e0 : (u.setWidth 64).toNat / 2 ^ 11 % 2 = 0 := by omega
    rw [e0]; simp only [e, decide_false, decide_eq_false_iff_not] at h; omega

/-! ## The store image after the write of unit `k + 6` / `k + 7` -/

/-- **The write keeps the store image**: units 6 and 7 of a const node are its cache units (no header, no field;
the field is units 2, 3). -/
theorem StoreImgOK2.put3 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {k : Nat} {n us : Handle}
    (hk : st.node? k = some (.e (.const n us))) {o : Nat} (ho : o / 4 < 2) (v : Nat) :
    StoreImgOK2 st { img with us := ConLecheX86.F2.Prove.Kept.CtPut.put3 o img.us k v } := by
  obtain ⟨ek, hek, hekn⟩ := entry_of_node hk
  have hk8 : ek.node.units = 8 := by rw [hekn]; rfl
  have hwf := hok.wf2
  have hsp := hwf.span k ek hek
  have hother : ∀ m, m ≠ k + 6 + o / 4 →
      (ConLecheX86.F2.Prove.Kept.CtPut.put3 o img.us k v).getD m 0 = img.us.getD m 0 := fun m hm => by
    rw [ConLecheX86.F2.Prove.Kept.CtPut.put3_def]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hm)]
  have hoff : ∀ (g : Nat) (eg : Entry), st.nodes[g]? = some eg →
      (ConLecheX86.F2.Prove.Kept.CtPut.put3 o img.us k v).getD g 0 = img.us.getD g 0 := by
    intro g eg hg
    apply hother
    intro e
    have := span_eq hwf hg hek (Node.units_pos _) (by omega : 6 + o / 4 < ek.node.units)
      (by omega : (g : Nat) + 0 = k + (6 + o / 4))
    omega
  refine ⟨hwf, ⟨?_, ?_, ?_, fun (h : Nat) ent hent => ?_,
    fun g eg hg => fvr_frame hwf.toWF hoff hg (hok.arena.fvr g eg hg)⟩, hok.top, hok.limit, hok.tapp, hok.tlam,
    hok.tpi, hok.behind.write_in hwf (by rw [ConLecheX86.F2.Prove.Kept.CtPut.put3_def, List.length_set])
      ⟨k, ek, hek, by simp only [Handle] at *; omega, by simp only [Handle] at *; omega⟩ hother, hok.floor, hok.tie⟩
  · rw [ConLecheX86.F2.Prove.Kept.CtPut.put3_def, List.length_set]; exact hok.arena.len
  · rw [hother 0 (by omega)]; exact hok.arena.unit0
  · rw [hother 1 (by omega)]; exact hok.arena.unit1
  · obtain ⟨hH, hF⟩ := hok.arena.node h ent hent
    have h0 : (h : Nat) ≠ k + 6 + o / 4 := by
      intro e
      have := span_eq hwf hent hek (Node.units_pos _) (by omega : 6 + o / 4 < ek.node.units)
        (by omega : (h : Nat) + 0 = k + (6 + o / 4))
      omega
    refine ⟨by unfold hdrAt; rw [hother _ h0]; exact hH, ?_⟩
    by_cases hhk : (h : Nat) = k
    · subst hhk
      rw [hek] at hent; cases hent
      rw [hekn] at hF ⊢
      show u64At (ConLecheX86.F2.Prove.Kept.CtPut.put3 o img.us h v) (h + 2) = pack n us
      have hF' : u64At img.us (h + 2) = pack n us := hF
      unfold u64At at hF' ⊢
      rw [hother (h + 2 + 1) (by omega), hother (h + 2) (by omega)]; exact hF'
    · apply ConLecheX86.F2.Prove.Env.fieldsOK_inside _ hF
      intro m hm1 hm2
      apply hother
      intro e
      have := span_eq hwf hent hek (by omega : m - h < ent.node.units) (by omega : 6 + o / 4 < ek.node.units)
        (by omega : (h : Nat) + (m - h) = k + (6 + o / 4))
      exact hhk this

/-! ## The other tables of the store -/

theorem GenOKx.res {st : Store} {g : GenImg} (hg : GenOKx st g) (r : HSet) : GenOKx { st with res := r } g :=
  ⟨hg.lg_pos, hg.lg_le31, hg.len, hg.count, hg.limit, hg.limit_lt, hg.sound, hg.complete, hg.lg_ge3, hg.al8,
    hg.nowrap, hg.flg_ge3, hg.flg_le⟩

/-- **The payload units after a step** (the R set changed; header bits 10 cleared; units 6, 7 of the const node
`k`). -/
theorem PayloadOK2.step {st : Store} {us us' : List (BitVec 32)} (hp : PayloadOK2 st us) {k : Nat}
    {n us0 : Handle} (hk : st.node? k = some (.e (.const n us0))) (hs : WStep st k us us') (r : HSet) :
    PayloadOK2 { st with res := r } us' := by
  have hnotk : ∀ (h : Nat) (v : Node), st.node? h = some v → (∀ n' us', v ≠ .e (.const n' us')) → h ≠ k := by
    intro h v hv hc e
    subst e
    rw [hk] at hv; cases hv
    exact hc n us0 rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h v hv hf
    have hv' : st.node? h = some v := hv
    obtain ⟨h1, h3⟩ := hp.fixW2 h v hv' hf
    have hu := units_of_small (small_of_fixed hf)
    have h2 := gen_two_le_words v
    refine ⟨?_, fun hk3 => ?_⟩
    · rw [hs.u64 hv' (j := 2) (by decide) (by omega) (Or.inr (by decide))]; exact h1
    · have h4 := gen_key3_words hk3
      have hne : (h : Nat) ≠ k := by
        apply hnotk h v hv'
        intro n' us' e; subst e; simp [genKey3] at hk3
      rw [hs.u64 hv' (j := 6) (by decide) (by omega) (Or.inl hne)]; exact h3 hk3
  · intro h v hv hvar j hj
    have hv' : st.node? h = some v := hv
    have hc := gen_chunk_span hvar
    have hu := units_of_small (small_of_var hvar)
    have hne : (h : Nat) ≠ k := by
      apply hnotk h v hv'
      intro n' us' e; subst e; simp [genVar] at hvar
    rw [hs.u64 hv' (j := 2 * (genOff v + 1 + j)) (by omega) (by omega) (Or.inl hne)]
    exact hp.key2 h v hv' hvar j hj
  · intro h n' hv hbig
    have hv' : st.node? h = some (.e (.natLit n')) := hv
    obtain ⟨h1, h3⟩ := hp.bigLink2 h n' hv' hbig
    have hw5 : (Node.e (.natLit n')).words = 5 + limbs n' := by
      show (if n' < 2 ^ 64 then 3 else 5 + limbs n') = 5 + limbs n'
      split <;> omega
    have hu : (Node.e (.natLit n')).units = 2 * (5 + limbs n') := by
      rw [units_of_small rfl, hw5]
    have hne : (h : Nat) ≠ k := hnotk h _ hv' (fun _ _ e => by cases e)
    rw [hs.u64 hv' (j := 2) (by decide) (by omega) (Or.inl hne),
      hs.u64 hv' (j := 6) (by decide) (by omega) (Or.inl hne)]
    exact ⟨h1, h3⟩
  · intro h v hv
    have hv' : st.node? h = some v := hv
    have hb := hp.natBit2 h v hv'
    obtain ⟨ent, he, hent⟩ := entry_of_node hv'
    rcases hs.hdr h ent he with e | e
    · have e' : us'.getD h 0 = us.getD h 0 := e
      show NatBitOK ((us'.getD h 0).setWidth 64) v
      rw [e']; exact hb
    · have e' : us'.getD h 0 = us.getD h 0 &&& ~~~1024#32 := e
      show NatBitOK ((us'.getD h 0).setWidth 64) v
      rw [e']
      cases v with
      | e v' =>
        cases v' with
        | natLit m =>
          show (X86WP.Heap.fld ((us.getD h 0 &&& ~~~1024#32).setWidth 64).toNat 11 1 = 1) = (2 ^ 64 ≤ m)
          rw [fld11_clear32]; exact hb
        | _ => trivial
      | _ => trivial

/-! ## The environment -/

theorem EnvRep.step {st : Store} {V : EnvV} {img img' : StoreImg2} {e : Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) {k : Nat} (hs : WStep st k img.us img'.us) (r : HSet) :
    ConLecheX86.F2.Prove.Env.EnvRep { st with res := r } V img' e := by
  have hnw : ∀ (h : Nat) (v : NodeN), st.node? h = some (.n v) →
      ConLecheX86.F2.Prove.Env.nw img'.us h = ConLecheX86.F2.Prove.Env.nw img.us h := by
    intro h v hv
    have e : u64At img'.us (h + 4) = u64At img.us (h + 4) :=
      hs.u64 hv (j := 4) (by decide) (units_n v) (Or.inr (by decide))
    simp only [ConLecheX86.F2.Prove.Env.nw]
    rw [e]
  exact
    { hr with
      word := fun h v hv => by rw [hnw h v hv]; exact hr.word h v hv
      own := fun k' c o hk ho => by
        obtain ⟨v, hv⟩ := hr.decl_name c.cv.name (by rw [hr.own_decl k' c hk]; omega)
        rw [hnw _ v hv]; exact hr.own k' c o hk ho
      fresh := fun j hj => by
        obtain ⟨a, b, v, hv⟩ := hr.fresh j hj
        exact ⟨a, by rw [hnw _ v hv]; exact b, v, hv⟩ }

/-! ## The kept tables besides T8 / T9 -/

/-- A side view (T1M / T2M) reads the nodes and the memo only. -/
theorem sideView_congr {st st' : Store} {m m' : Handle → Option Handle} {t : SideImg} (h : SideView st m t)
    (hn : ∀ h, st'.node? h = st.node? h) (hm : ∀ h, m' h = m h) : SideView st' m' t :=
  ⟨h.ok, fun i hi hs => by rw [hn]; exact h.small i hi hs,
    fun h' v hv hsm => by rw [hm]; exact h.get h' v (by rw [← hn]; exact hv) hsm, h.uniq⟩

theorem T12Rel.step {L2 : Lim2} {s s' : RState} {us us' : List (BitVec 32)} {t1m t2m : SideImg} {k : Nat}
    (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m) (hs : WStep s.store k us us') (h1 : s'.t1 = s.t1)
    (h2 : s'.t2 = s.t2) (hc1 : s'.cnt1 = s.cnt1) (hc2 : s'.cnt2 = s.cnt2)
    (hn : ∀ h, s'.store.node? h = s.store.node? h) (ho : s'.opened = s.opened := by first | rfl | assumption) :
    ConLecheX86.F2.Prove.Kept.T12Rel L2 s' us' t1m t2m := by
  have hE : ∀ h, IsE s'.store h ↔ IsE s.store h := fun h => by simp only [IsE_def, hn]
  have hsm : ∀ h, s'.store.smallAt h = s.store.smallAt h := fun h => by simp only [Store.smallAt, hn]
  have hw : ∀ h i, IsE s.store h → s.store.smallAt h = false → (i = 4 ∨ i = 5) →
      us'.getD (h + i) 0#32 = us.getD (h + i) 0#32 := by
    intro h i he hsf hi
    obtain ⟨v, hv⟩ := (IsE_def _ _).mp he
    have hsv : (Node.e v).small = false := by
      have := hsf; simp only [Store.smallAt, hv] at this; exact this
    have := units_e hsv
    exact hs.u32 hv (by omega) (by omega) (Or.inr (by omega))
  refine ⟨fun h he hs1 => ?_, fun h he hs1 => ?_,
    ConLecheX86.F2.Prove.Kept.pl_congr hr.pl ho fun v hv => ⟨(ConLecheX86.F2.Prove.Kept.isFv_congr (hn v)).trans hv,
      hw v 5 (ConLecheX86.F2.Prove.Kept.isE_of_isFv hv).1 (ConLecheX86.F2.Prove.Kept.isE_of_isFv hv).2 (Or.inr rfl)⟩, sideView_congr hr.side1 hn (fun h => by rw [h1]),
    sideView_congr hr.side2 hn (fun h => by rw [h2]), by rw [hc1]; exact hr.cnt1, by rw [hc2]; exact hr.cnt2,
    hr.lim1, hr.lim2, fun h hh => ?_, fun h hh => ?_, hr.t1ok, hr.sh2⟩
  · have he' := (hE h).mp he
    rw [hsm] at hs1
    rw [h1, hw h 4 he' hs1 (Or.inl rfl)]; exact hr.t1 h he' hs1
  · have he' := (hE h).mp he
    rw [hsm] at hs1
    rw [h2, ConLecheX86.F2.Prove.Kept.w2hi_congr (hn h) (fun _ => hw h 5 he' hs1 (Or.inr rfl))]; exact hr.t2 h he' hs1
  · rw [h1] at hh; exact (hE h).mpr (hr.t1dom h hh)
  · rw [h2] at hh; exact (hE h).mpr (hr.t2dom h hh)

/-- **T11 after a step**. -/
theorem T11Rel.step {s s' : RState} {us us' : List (BitVec 32)} {k : Nat}
    (hr : ConLecheX86.F2.Prove.View.T11Rel s us) (hs : WStep s.store k us us') (h1 : s'.lsimp = s.lsimp)
    (h2 : s'.lnz = s.lnz) (hn : ∀ h, s'.store.node? h = s.store.node? h) :
    ConLecheX86.F2.Prove.View.T11Rel s' us' := by
  have hL : ∀ h, View.IsLevelN s'.store h ↔ View.IsLevelN s.store h := fun h => by
    simp only [View.IsLevelN, hn]
  refine ⟨fun h hl => ?_, fun h hh => ?_, fun h => ?_⟩
  · have hl' := (hL h).mp hl
    obtain ⟨v, hv⟩ := hl'
    rw [h1, hs.u32 hv (i := 4) (by decide) (by rw [units_l]; decide) (Or.inr (by decide))]
    exact hr.simp h ⟨v, hv⟩
  · rw [h1] at hh; exact (hL h).mpr (hr.dom h hh)
  · rw [h2]; exact hr.lnz h

/-- **The tables' EQUAL STATE of the kept part after the put** (`View.KeptOKW`, the first half of the whole
view's `keptOKW`): the state is the old one with the store's R set and the constant-type memo changed; T8 / T9
given; the walk area any of the right length and stamps; T1M / T2M the old ones. -/
theorem keptOKW_put {L2 : Lim2} {fe : EnvV} {img img' : StoreImg2} {kp kp' : ConLecheX86.F2.Prove.View.KeptW}
    {σ : RState} {kk : Nat} (r : HSet)
    (m : Memo Handle Handle) (hk : ConLecheX86.F2.Prove.View.KeptOKW L2 fe img kp σ)
    (hs : WStep σ.store kk img.us img'.us)
    (h89 : ConLecheX86.F2.Prove.View.T89Rel { σ with store := { σ.store with res := r }, constTy := m } img'.us)
    (hx : kp'.x = kp.x) (hp : kp'.p = kp.p) (hr : kp'.rule = kp.rule) (hq : kp'.leqv = kp.leqv)
    (hwl : kp'.walk.length = Walk.aWords) (hst : Walk.StampsLe kp'.gen kp'.walk) (hwf : σ.store.WF2)
    (hl : kp'.l = kp.l := by first | rfl | assumption) (hlbB : kp'.lbvB = kp.lbvB := by first | rfl | assumption)
    (hlbv : kp'.lbv = kp.lbv := by first | rfl | assumption)
    (hwb : kp'.wb = kp.wb := by first | rfl | assumption)
    (ht1 : kp'.t1m = kp.t1m := by first | rfl | assumption) (ht2 : kp'.t2m = kp.t2m := by first | rfl | assumption)
    (hhm : kp'.mem.fr.home = kp.mem.fr.home := by first | rfl | assumption) :
    ConLecheX86.F2.Prove.View.KeptOKW L2 fe img' kp' { σ with store := { σ.store with res := r }, constTy := m } := by
  refine ⟨⟨?_, ?_, ?_⟩, h89, ?_, ?_, ?_, hk.inst, hwl, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht1, ht2]; exact T12Rel.step hk.krel.t12 hs rfl rfl rfl rfl (fun _ => rfl)
  · rw [hx]; exact XRel.congr hk.krel.x rfl rfl
  · rw [hp, hhm]; exact ConLecheX86.Prove.Kept.PairRel.congr hk.krel.pair rfl rfl rfl
  · exact T11Rel.step hk.t11 hs rfl rfl (fun _ => rfl)
  · rw [hr, hq]; exact SideRel.congr hk.side rfl rfl rfl
  · rw [hq]; exact hk.leqvVals
  · rw [hl]; exact LocRel.of_eq hk.lrel rfl rfl rfl
  · rw [hl]; exact hk.lbound
  · rw [hhm]; exact hk.hbound
  · rw [hlbv]; exact hk.lbvLen
  · rw [hlbB]; exact hk.lbvFit
  · show (ConLecheX86.F2.Prove.View.KeptW.lbvI kp').OK { σ.store with res := r }
    rw [show ConLecheX86.F2.Prove.View.KeptW.lbvI kp' = ConLecheX86.F2.Prove.View.KeptW.lbvI kp by
      simp only [ConLecheX86.F2.Prove.View.KeptW.lbvI, hlbB, hlbv]]
    exact ConLecheX86.F2.Prove.View.lbvOK_ext hk.lbvOK hwf
      (⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩ : σ.store.Ext { σ.store with res := r })
  · rw [hx, hp, hr, hq, hl, hlbB, hwb, ht1, ht2]; exact hk.geom

/-- **The kept part's other invariants after a step** (`View.KeptMore`, the second half of `keptOKW`): the memos
of both towers, `lsimp`, T10's view and the numeral bound are the old ones, the store has grown (a live node stays
live, a level decodes as before), the walk area's base is the old one, and every T8 / T9 answer after the step is
an old one or live. -/
theorem keptMore_step {fe : EnvV} {kp kp' : ConLecheX86.F2.Prove.View.KeptW} {σ σ' : RState} (hk : ConLecheX86.F2.Prove.View.KeptMore fe kp σ)
    (hm : ∀ e, σ'.memos e = σ.memos e) (hx : σ.store.Ext σ'.store) (hwb : kp'.wb = kp.wb)
    (hlimb : kp'.lsp = kp.lsp ∧ kp'.bt = kp.bt ∧ kp'.bf = kp.bf)
    (hls : σ'.lsimp = σ.lsimp) (hrb : σ'.ruleBody = σ.ruleBody) (hmx : σ'.maxNatSize = σ.maxNatSize)
    (h89 : ∀ h v, ((σ'.constTy.get? h = some v ∧ v ≠ 1) ∨ σ'.constVal.get? h = some v) →
      ((σ.constTy.get? h = some v ∧ v ≠ 1) ∨ σ.constVal.get? h = some v) ∨ ConLecheX86.Prove.F7.LiveE σ'.store v)
    (hlr : kp'.lr = kp.lr)
    (hfl : σ'.store.decl = σ.store.decl ∧ σ'.store.natRes = σ.store.natRes ∧ σ'.store.strRes = σ.store.strRes)
    (hR : ConLecheX86.Prove.View.RBase σ'.store fe) (hwf : σ.store.WF)
    (hmm : kp'.mem = kp.mem := by first | rfl | assumption)
    (hloc : σ'.loc = σ.loc := by first | rfl | assumption) (hhm : σ'.hm = σ.hm := by first | rfl | assumption)
    (hcx : ConLecheX86.F2.Prove.Kept.MemoTable.CtxSame σ σ' := by first | exact ⟨rfl, rfl, rfl⟩ | assumption) :
    ConLecheX86.F2.Prove.View.KeptMore fe kp' σ' where
  live := ⟨fun e sl key v h => ConLecheX86.Prove.F7.LiveE.ext hx (hk.live.1 e sl key v (by rw [← hm e]; exact h)),
    hk.live.2.mono (fun p q h => by
      have e : (σ'.memos false).want.get? p = (σ.memos false).want.get? p := by rw [hm false]
      exact e.symm.trans h) hx⟩
  wfit := by rw [hwb]; exact hk.wfit
  lsBack u v h := by
    rw [hls] at h
    obtain ⟨lu, h1, h2⟩ := hk.lsBack u v h
    exact ⟨lu, ConLecheX86.Link.decodeL_ext hx h1, ConLecheX86.Link.decodeL_ext hx h2⟩
  liveT89 h v hv := (h89 h v hv).elim (fun ho => ConLecheX86.Prove.F7.LiveE.ext hx (hk.liveT89 h v ho)) id
  liveRB key v h := by
    rw [hrb] at h
    exact ConLecheX86.Prove.F7.LiveE.ext hx (hk.liveRB key v h)
  maxNat := hmx.trans hk.maxNat
  limbLen := by rw [hlimb.1]; exact hk.limbLen
  bools := by
    obtain ⟨nil, h0, h1, h2⟩ := hk.bools
    rw [hlimb.2.1, hlimb.2.2]
    exact ⟨nil, hx.node? h0, hx.node? h1, hx.node? h2⟩
  lit := by
    rw [hlr]
    exact ⟨ConLecheX86.Prove.View.LitBasisWk.of_decl hfl.1 hk.lit.1, ConLecheX86.Prove.View.LitResOK.of_flags hfl.2.1 hfl.2.2 hk.lit.2⟩
  res := hR
  lrHi := by rw [hlr]; exact hk.lrHi
  llive := LocLive.of_loc hk.llive hloc hx
  mem := by
    rw [hmm]
    have hm := hk.mem.ext hwf hx hfl.1
    exact ⟨hm.1, ConLecheX86.F2.Prove.Kept.MemoTable.FrOK.lsUp hm.2 (fun u v h => by rw [hls]; exact h) hhm hcx⟩

/-! ## The model's runs -/

theorem constTyAtFH_miss {fe : EnvV} {k n us : Handle} {σ : RState} {c : CInfoH} {usL : List Handle} {r : Handle}
    {st1 : Store} {s1 : RState} (h0 : ∀ v, σ.constTy.get? k = some v → v ≤ 1) (hv : σ.store.viewE? k = some (.const n us))
    (hf : fe.findV σ.store n = some c) (hl : σ.store.viewLs? us = some usL)
    (hrun : instLPWTF2 memoAlways σ.store c.cv.lps usL c.cv.type = some (r, st1))
    (hfr : ({ σ with store := st1 } : RState).freshFor fe k = some s1) :
    constTyAtFH fe (constTyComputeF2 fe) k σ = .ok (r, ConLecheX86.Compose.LinkF8.ctPutS s1 k r) := by
  have hc : constTyComputeF2 fe k σ = .ok (r, { σ with store := st1 }) := by
    simp [constTyComputeF2, Red.view, Red.readS, Red.findC, Red.lsView, Red.instLPHF2, Red.runW, hv, hf, hl, hrun,
      bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure,
      set, StateT.set, MonadStateOf.set]
  have hp := ConLecheX86.Compose.LinkF8.putConstTyF_run fe k r { σ with store := st1 }
  rw [hfr] at hp
  simp only [constTyAtFH, probeConstTyAt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.bind, Except.pure, ConLecheX86.Prove.F5c.Lift.Facts.constTy_filter_none h0]
  rw [hc]
  simp only []
  rw [hp]

theorem constValAtFH_miss {fe : EnvV} {k n us : Handle} {σ : RState} {cv : CValH} {v : Handle}
    {hint : ReducibilityHint} {usL : List Handle} {r : Handle}
    {st1 : Store} {s1 : RState} (h0 : σ.constVal.get? k = none) (hv : σ.store.viewE? k = some (.const n us))
    (hf : fe.findV σ.store n = some (.defnInfo cv v hint)) (hl : σ.store.viewLs? us = some usL)
    (hrun : instLPWTF2 memoAlways σ.store cv.lps usL v = some (r, st1))
    (hfr : ({ σ with store := st1 } : RState).freshFor fe k = some s1) :
    constValAtFH fe (M3c.constValMissHF2 fe) k σ = .ok (r, ConLecheX86.Compose.LinkF8.cvPutS s1 k r) := by
  have hc : M3c.constValMissHF2 fe k σ = .ok (r, { σ with store := st1 }) := by
    simp [M3c.constValMissHF2, viewE, findC, instLevelParamsHF2, Red.lsView, Red.readS, Red.runW, hv, hf, hl, hrun,
      bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure,
      set, StateT.set, MonadStateOf.set]
  have hp := ConLecheX86.Compose.LinkF8.putConstValF_run fe k r { σ with store := st1 }
  rw [hfr] at hp
  simp only [constValAtFH, probeConstVal, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.bind, Except.pure, h0]
  rw [hc]
  simp only []
  rw [hp]

theorem ilp_grows {st st1 : Store} (hwf : st.WF) {ks usL : List Handle} {e r : Handle}
    (hE : ∃ E, st.decodeE e = some E) (hks : ∃ Ks, ConLecheX86.Link.NamesDec st ks Ks)
    (hus : ∃ Us, st.decodeLList usL = some Us)
    (hrun : instLPWTF2 memoAlways st ks usL e = some (r, st1)) :
    st1.WF ∧ ConLecheX86.Link.Kept.Grows st st1 ∧ (st1.decodeE r).isSome := by
  obtain ⟨E, hE⟩ := hE
  obtain ⟨Ks, hks⟩ := hks
  obtain ⟨Us, hus⟩ := hus
  obtain ⟨h1, h2, h3⟩ := ConLecheX86.Link.instLPWT_spec'F2 hwf hE hks hus hrun
  exact ⟨h1, h2, by rw [h3]; rfl⟩

/-! ## What the put leaves -/

theorem post_facts {o : Nat} (ho : o / 4 < 2) {x : ConLecheX86.F2.Prove.Kept.CtPut.Args} {st' : Store}
    {img' : StoreImg2} {n us : Handle} (hok : StoreImgOK2 x.fx.st x.fx.img)
    (hk : x.fx.st.node? x.h = some (.e (.const n us))) (hh : x.fx.h = x.h)
    (hp : ConLecheX86.F2.Prove.Kept.CtPut.Post o x st' img') :
    StoreImgOK2 st' img' ∧ (∃ r, st' = { x.fx.st with res := r }) ∧ WStep x.fx.st x.h x.fx.img.us img'.us ∧
      img' = { x.fx.img with us := img'.us } := by
  obtain ⟨ek, hek, hekn⟩ := entry_of_node hk
  have hk8 : ek.node.units = 8 := by rw [hekn]; rfl
  unfold ConLecheX86.F2.Prove.Kept.CtPut.Post at hp
  split at hp
  · obtain ⟨img1, hfs, hok1, hfw, himg⟩ := hp
    rw [hh] at hfs
    have hres := ConLecheX86.Prove.Kept.Fresh.freshStore_res hfs
    have hws1 : WStep x.fx.st x.h x.fx.img.us img1.us := WStep.of_fresh hok.wf2 hfw.2
    have hk' : st'.node? x.h = some (.e (.const n us)) := by rw [hres]; exact hk
    have hsh : img1 = { x.fx.img with us := img1.us } := hfw.1
    split at himg
    · subst himg
      exact ⟨hok1, ⟨_, hres⟩, hws1, hsh⟩
    · subst himg
      refine ⟨StoreImgOK2.put3 hok1 hk' ho x.v, ⟨_, hres⟩, WStep.put3 hok.wf2 hek hk8 hws1 ho x.v, ?_⟩
      rw [hsh]
  · obtain ⟨rfl, rfl⟩ := hp
    exact ⟨StoreImgOK2.put3 hok hk ho x.v, ⟨x.fx.st.res, rfl⟩,
      WStep.put3 hok.wf2 hek hk8 (WStep.refl _ _ _) ho x.v, rfl⟩

end ConLecheX86.F2.Prove.F5c.Lift.Facts
