import ConLecheX86.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F1.OwnDeclared
import ConLecheX86.F2.Prove.F1.OwnRec
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M4a.BasisExt
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.M4a.NatPinsLink
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd LpsAt u32At lpsWords)
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.IfaceWhole (AccW ext_node_isSome)

namespace ConLecheX86.F2.Prove.F9.Arms.Whole
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

variable [XHost] {L2 : Lim2} (O : Outer L2)

/-! ## The growth laws -/

omit [XHost] in
theorem envGeom_refl (e : ConLecheX86.Prove.Env.EnvImg) : ConLecheX86.Prove.Env.EnvGeom e e :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [XHost] in
theorem envGeom_trans {a b c : ConLecheX86.Prove.Env.EnvImg} (h1 : ConLecheX86.Prove.Env.EnvGeom a b)
    (h2 : ConLecheX86.Prove.Env.EnvGeom b c) : ConLecheX86.Prove.Env.EnvGeom a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

omit [XHost] in
theorem keptGeomW_refl (k : F2.Prove.View.KeptW) : F2.Prove.View.keptGeomW k k :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩

omit [XHost] in
theorem keptGeomW_trans {a b c : F2.Prove.View.KeptW} (h1 : F2.Prove.View.keptGeomW a b)
    (h2 : F2.Prove.View.keptGeomW b c) : F2.Prove.View.keptGeomW a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15, b16.trans a16, b17.trans a17, b18.trans a18, b19.trans a19,
    ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.trans a20 b20⟩

/-- **`grows_refl`**, given that the outer areas' relation is reflexive. -/
theorem growsW_refl (hOr : ∀ σ o, O.grows σ o σ o) (σ : St L2) (g : DG O) : GrowsW O σ g σ g :=
  ⟨ConLecheX86.Model.Store.Ext.refl _, List.prefix_refl _, rfl, rfl, envGeom_refl _, Nat.le_refl _,
    fun _ _ => rfl, List.prefix_refl _, ⟨rfl, rfl, rfl⟩, keptGeomW_refl _, rfl, rfl, rfl, newAtW_refl O g, hOr σ g.o,
    hotGeomW_refl _,
    fun _ _ hk ho => absurd ho (by rw [List.getElem?_eq_none hk]; simp),
    ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩

/-- **`grows_trans`**, given that the outer areas' relation is transitive. -/
theorem growsW_trans
    (hOt : ∀ {a b c : St L2} {oa ob oc : O.O}, O.grows a oa b ob → O.grows b ob c oc → O.grows a oa c oc)
    {a b c : St L2} {ga gb gc : DG O} (h1 : GrowsW O a ga b gb) (h2 : GrowsW O b gb c gc) : GrowsW O a ga c gc := by
  obtain ⟨x1, p1, w1, n1, e1, t1, j1, o1, v1, k1, l12, s1, m1, a1, q1, g1, f1, d1⟩ := h1
  obtain ⟨x2, p2, w2, n2, e2, t2, j2, o2, v2, k2, l2, s2, m2, a2, q2, g2, f2, d2⟩ := h2
  refine ⟨x1.trans x2, p1.trans p2, w2.trans w1, n2.trans n1, envGeom_trans e1 e2, Nat.le_trans t1 t2,
    fun j hj => (j2 j (Nat.lt_of_lt_of_le hj t1)).trans (j1 j hj), o1.trans o2,
    ⟨v2.1.trans v1.1, v2.2.1.trans v1.2.1, v2.2.2.trans v1.2.2⟩, keptGeomW_trans k1 k2, l2.trans l12,
    s2.trans s1, m2.trans m1, newAtW_trans O o1 o2 a1 a2, hOt q1 q2, hotGeomW_trans g1 g2, ?_,
    ConLecheX86.F2.Prove.F7.KPadsKept.trans x1 x2 d1 d2⟩
  intro k o hk ho ws st hws htop hnode
  by_cases hb : gb.w.env.off.length ≤ k
  · exact f2 k o hb ho ws st hws htop hnode
  · have hlt : k < gb.w.env.off.length := Nat.lt_of_not_le hb
    have hob : gb.w.env.off[k]? = some o := by
      obtain ⟨t, ht⟩ := o2
      rw [← ht, List.getElem?_append_left hlt] at ho
      exact ho
    exact f1 k o hk hob ws st (fun j hj => (hws j (Nat.lt_of_lt_of_le hj t2)).trans (j2 j hj))
      (Nat.le_trans x2.top htop) (fun x hx => hnode x (ext_node_isSome x2 hx))

/-- **`live_grows`**: a live node stays live (the store only grows). -/
theorem liveW_grows {σ σ' : St L2} {g g' : DG O} {h : Handle} (hg : GrowsW O σ g σ' g') (hl : LiveW σ h) :
    LiveW σ' h := by
  obtain ⟨hn, hlt⟩ := hl
  refine ⟨?_, hlt⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn
  rw [hg.1.node? hv]; rfl

/-- **`dec_grows`**: an expression node stays one (the store only grows). -/
theorem decW_grows {σ σ' : St L2} {g g' : DG O} {h : Handle} (hg : GrowsW O σ g σ' g')
    (hd : (σ.core.store.decodeE h).isSome) : (σ'.core.store.decodeE h).isSome :=
  ConLecheX86.Link.isSome_decodeE_ext hg.1 hd

/-- **`lvl_grows`**: a level node stays one (the store only grows). -/
theorem lvlW_grows {σ σ' : St L2} {g g' : DG O} {h : Handle} (hg : GrowsW O σ g σ' g')
    (hd : (σ.core.store.decodeL h).isSome) : (σ'.core.store.decodeL h).isSome :=
  ConLecheX86.Link.isSome_decodeL_ext hg.1 hd

/-- **`name_grows`**: a name node stays one (the store only grows). -/
theorem nameW_grows {σ σ' : St L2} {g g' : DG O} {h : Handle} (hg : GrowsW O σ g σ' g')
    (hn : ∃ v, σ.rs.store.node? h = some (.n v)) : ∃ v, σ'.rs.store.node? h = some (.n v) := by
  obtain ⟨v, hv⟩ := hn
  exact ⟨v, hg.1.node? hv⟩

omit [XHost] in
/-- A list of name handles that decodes keeps decoding in an extended store (by `decodeN_ext`). -/
theorem decNs_isSome_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {hs : List Handle}, (st.decNs hs).isSome → (st'.decNs hs).isSome
  | [], _ => rfl
  | h :: hs, hd => by
    unfold Store.decNs at hd ⊢
    rw [List.mapM_cons] at hd ⊢
    cases h1 : st.decodeN h with
    | none => simp [h1] at hd
    | some n =>
      cases h2 : hs.mapM st.decodeN with
      | none => simp [h1, h2] at hd
      | some nsF2 =>
        have e2 : (st'.decNs hs).isSome := decNs_isSome_ext hx (by unfold Store.decNs; rw [h2]; rfl)
        obtain ⟨ns', e2'⟩ := Option.isSome_iff_exists.mp e2
        unfold Store.decNs at e2'
        simp [ConLecheX86.Link.decodeN_ext hx h1, e2']

/-- **`ns_grows`**: a list of name handles that decodes keeps decoding (the store only grows). -/
theorem nsW_grows {σ σ' : St L2} {g g' : DG O} {hs : List Handle} (hg : GrowsW O σ g σ' g')
    (hd : (σ.core.store.decNs hs).isSome) : (σ'.core.store.decNs hs).isSome :=
  decNs_isSome_ext hg.1 hd

omit [XHost] in
/-- **`lp_grows`**: the level names of a term are the same after a growth, so a yes stays a yes. -/
theorem lpW_grows {st st' : Store} (hx : st.Ext st') (hwf : st.WF) (hwf' : st'.WF) {lps : List Handle} {h : Handle} (hn : (st.decNs lps).isSome)
    (hd : (st.decodeE h).isSome) (hy : allLPDefinedH st lps h = some true) : allLPDefinedH st' lps h = some true := by
  obtain ⟨Ps, hPs⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  have h1 := ConLecheX86.Link.allLPDefinedH_eq hwf hPs he hy
  have he' := ConLecheX86.Link.decodeE_ext hx he
  obtain ⟨v, hv⟩ : ∃ v, st'.viewE? h = some v := by
    cases hv : st'.viewE? h with
    | some v => exact ⟨v, rfl⟩
    | none => rw [Store.decodeE, hv] at he'; cases he'
  cases hr : allLPDefinedH st' lps h with
  | none =>
    obtain ⟨b, vis, hg, -, -⟩ := ConLecheX86.Prove.F9.Lp.lpGoE_memo (ps := lps) hwf' ⟨v, hv⟩ (ConLecheX86.Prove.F9.Lp.Sound.empty (st := st'))
    unfold allLPDefinedH at hr
    split at hr
    · cases hr
    · rw [hg] at hr; cases hr
  | some b => rw [ConLecheX86.Link.allLPDefinedH_eq hwf' (ConLecheX86.Link.decNs_ext hx hPs) he' hr, ← h1]

omit [XHost] in
/-- **`own_lp`**: a record whose names bit says yes names declared levels alone. -/
theorem ownW_lp {st : Store} (hwf : st.WF) {r : DeclH} {cv : CValH} {v : Handle} (hd : (st.decD r).isSome) (ho : ConLecheX86.F2.Prove.F1.Masks.OwnRec st r)
    (hr : (∃ h, r = .defnDecl cv v h) ∨ r = .thmDecl cv v ∨ r = .opaqueDecl cv v) :
    allLPDefinedH st cv.lps cv.type = some true ∧ allLPDefinedH st cv.lps v = some true := by
  have hs := ConLecheX86.F2.Prove.F1.Masks.valRoots_dec hd
  rcases hr with ⟨h, rfl⟩ | rfl | rfl
  all_goals exact ⟨ho.1.declared hwf (hs _ List.mem_cons_self), ho.2.declared hwf (hs _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-! ## The lps list facts -/

/-- `LpsL` of the instance with the count word inside BLOCK's words (DeclShape's last conjunct). -/
def LpsLW (_S _B : BitVec 64) (d : DeclImg) (L : BitVec 64) (lps : List Handle) : Prop :=
  ∃ l, L = d.bb + BitVec.ofNat 64 (8 * l) ∧ LpsAt d.bw d.top l lps ∧ d.top ≤ d.bw.length

omit [XHost] in
/-- The instance's `LpsL` (the bound outside the `∃`) gives `LpsLW`. -/
theorem lpsLW_of {S B : BitVec 64} {d : DeclImg} {L : BitVec 64} {lps : List Handle}
    (h : (∃ l, L = d.bb + BitVec.ofNat 64 (8 * l) ∧ LpsAt d.bw d.top l lps) ∧ d.bw.length ≤ 2 ^ 32 ∧
      d.top ≤ d.bw.length ∧ d.bb.toNat + 8 * d.bw.length < 2 ^ 64) :
    LpsLW S B d L lps := by
  obtain ⟨⟨l, hL, hA⟩, -, hT, -⟩ := h
  exact ⟨l, hL, hA, hT⟩

omit [XHost] in
theorem u32At_lt (ws : List (BitVec 64)) (o j : Nat) : u32At ws o j < 2 ^ 32 := by
  unfold u32At; exact Nat.mod_lt _ (by decide)

omit [XHost] in
/-- **`lps_len`** (at the instance's `LpsL`). -/
theorem lps_len_L (_S _B : BitVec 64) (d : DeclImg) (L : BitVec 64) (lps : List Handle)
    (h : ∃ l, L = d.bb + BitVec.ofNat 64 (8 * l) ∧ LpsAt d.bw d.top l lps) : lps.length < 2 ^ 32 := by
  obtain ⟨l, -, hA⟩ := h
  rw [← hA.2.1]; exact u32At_lt _ _ _

omit [XHost] in
theorem lps_word_lt {d : DeclImg} {l : Nat} {lps : List Handle} (hA : LpsAt d.bw d.top l lps)
    (hT : d.top ≤ d.bw.length) : l < d.bw.length := by
  have h1 := hA.1
  unfold lpsWords at h1
  omega

/-- **`lps_rd`** at `LpsLW`. -/
theorem lps_rd_W (S B : BitVec 64) (d : DeclImg) (L : BitVec 64) (lps : List Handle) (h : LpsLW S B d L lps)
    (_ : AccW S B) (hD : DeclRd S d) : RdOK L 4 := by
  obtain ⟨l, rfl, hA, hT⟩ := h
  have hl := lps_word_lt hA hT
  exact (hD.2.2).sub (8 * l) 4 (by omega)

/-- **`lps_cnt`** at `LpsLW`: the count word is BLOCK word `l`'s low half. -/
theorem lps_cnt_W (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (L : BitVec 64) (lps : List Handle)
    (R : SepProp) (h : LpsLW S B d L lps) :
    MemRd (Satisfies ((DeclCells S d ∗ VW O S B σ g) ∗ R)) L .W32 (BitVec.ofNat 32 lps.length) := by
  obtain ⟨l, rfl, hA, hT⟩ := h
  have hl := lps_word_lt hA hT
  have hlen : lps.length < 2 ^ 32 := by rw [← hA.2.1]; exact u32At_lt _ _ _
  have hent : ((DeclCells S d ∗ VW O S B σ g) ∗ R) ⊢ (d.bb ↦₆₄* d.bw) ∗
      ((((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
        ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
        ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
        (d.db ↦₆₄* d.dw)) ∗ VW O S B σ g ∗ R) := by
    have e : ((DeclCells S d ∗ VW O S B σ g) ∗ R) = ((d.bb ↦₆₄* d.bw) ∗
        ((((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗
          ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗ ((S + 1112#64) ↦₆₄ d.bb) ∗
          ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
          (d.db ↦₆₄* d.dw)) ∗ VW O S B σ g ∗ R)) := by
      simp only [DeclCells]; ac_rfl
    rw [e]; exact entails_refl _
  have hr := MemRd.of_words64_word (w := .W32) (j := l) (o := 0) hent (by decide) hl
  have ha : d.bb + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 0 = d.bb + BitVec.ofNat 64 (8 * l) := by
    simp
  have hv : ((d.bw.getD l 0#64 >>> (8 * 0)).setWidth Width.W32.bits) = BitVec.ofNat 32 lps.length := by
    apply BitVec.eq_of_toNat_eq
    have h2 := hA.2.1
    unfold u32At at h2
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h2
    rw [lo32_toNat, BitVec.toNat_ofNat, h2, Nat.mod_eq_of_lt hlen]
  rw [ha, hv] at hr
  exact hr

end ConLecheX86.F2.Prove.F9.Arms.Whole
