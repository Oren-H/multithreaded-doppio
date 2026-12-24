import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.Prove.Lvl.LvlLemmas
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.BehindKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Lvl.LvlC

open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL memo_put_self memo_put_ne)

/-! ## Helpers -/

/-- A level node lies inside `[2, top)` with its six units. -/
theorem IsL.span2 {st : Store} (hwf : st.WF2) {h : Nat} (hl : IsL st h) : 2 ≤ h ∧ h + 6 ≤ st.top := by
  obtain ⟨ent, he, v, hv⟩ := hl.entry
  have h1 := hwf.span h ent he
  have e : ent.node.units = 6 := by rw [hv]; cases v <;> rfl
  rw [e] at h1
  exact h1

theorem getD_set_ne32 {l : List (BitVec 32)} {i j : Nat} {x : BitVec 32} (h : i ≠ j) :
    (l.set i x).getD j 0 = l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem lput_length (us : List (BitVec 32)) (h v : Nat) : (lput us h v).length = us.length := by
  simp [lput]

theorem lput_ne {us : List (BitVec 32)} {h v j : Nat} (hj : j ≠ h + 4) : (lput us h v).getD j 0 = us.getD j 0 :=
  getD_set_ne32 (Ne.symm hj)

/-- `lput_ne` with the default written `0#32` (as `LsRel` reads). -/
theorem lput_ne32 {us : List (BitVec 32)} {h v j : Nat} (hj : j ≠ h + 4) :
    (lput us h v).getD j 0#32 = us.getD j 0#32 :=
  getD_set_ne32 (Ne.symm hj)

theorem lput_self32 {us : List (BitVec 32)} {h v : Nat} (hl : h + 4 < us.length) :
    (lput us h v).getD (h + 4) 0#32 = BitVec.ofNat 32 v :=
  getD_set_self2 hl

/-! ## `LGrow` -/

theorem LGrow.refl (st : Store) (img : StoreImg2) : LGrow st img img :=
  ⟨rfl, Nat.le_refl _, fun _ _ => Or.inl rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem LGrow.of_grow {st : Store} {img img' : StoreImg2} (h : Grow2 img img') : LGrow st img img' :=
  ⟨h.len, h.top, fun j hj => Or.inl (h.old j hj), h.tabs, h.keep⟩

theorem LGrow.trans {st₁ st₂ : Store} {img img₁ img₂ : StoreImg2} (h₁ : LGrow st₁ img img₁)
    (h₂ : LGrow st₂ img₁ img₂) (hx : st₁.Ext st₂) : LGrow st₂ img img₂ := by
  refine ⟨h₂.len.trans h₁.len, Nat.le_trans h₁.top h₂.top, fun j hj => ?_, ?_, h₂.keep.1.trans h₁.keep.1, h₂.keep.2.trans h₁.keep.2⟩
  · have hj₁ : j < img₁.top := Nat.lt_of_lt_of_le hj h₁.top
    rcases h₁.old j hj with e₁ | ⟨a, ha, hla⟩ <;> rcases h₂.old j hj₁ with e₂ | ⟨b, hb, hlb⟩
    · exact Or.inl (e₂.trans e₁)
    · exact Or.inr ⟨b, hb, hlb⟩
    · exact Or.inr ⟨a, ha, hla.ext hx⟩
    · exact Or.inr ⟨b, hb, hlb⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h₁.tabs
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h₂.tabs
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

/-- The lsimp write at a level node of `st'`. -/
theorem LGrow.lput {st' : Store} {img : StoreImg2} {u v : Nat} (hu : IsL st' u) :
    LGrow st' img { img with us := lput img.us u v } := by
  refine ⟨lput_length _ _ _, Nat.le_refl _, fun j _ => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  by_cases hj : j = u + 4
  · exact Or.inr ⟨u, hj, hu⟩
  · exact Or.inl (lput_ne hj)

/-! ## Cache words and footprints, in units -/

/-- A cache word `w` of a node (two units `2w`, `2w + 1`) lies inside its footprint. -/
theorem cacheWords2_lt (v : Node) (w : Nat) (hw : w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 v) :
    2 * w + 2 ≤ v.units := by
  unfold ConLecheX86.F2.Prove.F7.cacheWords2 at hw
  unfold Node.units
  cases hs : v.small
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    have := ConLecheX86.Prove.Lvl.LvlC.cacheWords_lt' v w hw
    omega
  · simp only [hs, ↓reduceIte] at hw; simp at hw

/-- Nodes do not overlap: a unit inside node `g`'s footprint that is the lsimp cell (unit `h' + 4`) of a level node
`h'` is `g`'s own. -/
theorem apart_cell2 {st : Store} (hwf : st.WF2) {g : Handle} {ent : Entry} (hg : st.nodes[g]? = some ent)
    {j h' : Nat} (hj : j < ent.node.units) (hl : IsL st h') (he : g + j = h' + 4) : h' = g := by
  obtain ⟨e', he', v, hv⟩ := hl.entry
  have h6 : e'.node.units = 6 := by rw [hv]; cases v <;> rfl
  have hj' : @LT.lt Nat instLTNat j ent.node.units := hj
  have he2 : @Eq Nat (g + j) (h' + 4) := he
  rcases Nat.lt_trichotomy g h' with hlt | heq | hgt
  · have h1 : @LE.le Nat instLENat (g + ent.node.units) h' := hwf.apart g ent h' e' hg he' hlt
    omega
  · exact heq.symm
  · have h1 : @LE.le Nat instLENat (h' + e'.node.units) g := hwf.apart h' e' g ent he' hg hgt
    omega

/-! ## `LPost` -/

theorem LPost.refl {V : Tables2} {S : BitVec 64} {σ : RState} {img : StoreImg2} {vi : V.Img}
    (hok : StoreImgOK2 σ.store img) (hv : V.ok σ.store img vi) (ha : V.acc S vi) (hl : LsRel σ img.us) :
    LPost V S σ σ img img vi :=
  ⟨hok, hv, ha, hl, LGrow.refl _ _, Store.Ext.refl _, rfl,
    fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (Option.some_ne_none _), rfl, rfl, rfl,
    ConLecheX86.Prove.View.StoreStepR.refl _⟩

theorem LPost.trans {V : Tables2} {S : BitVec 64} {σ σ₁ σ₂ : RState} {img img₁ img₂ : StoreImg2}
    {vi₁ vi₂ : V.Img} (h₁ : LPost V S σ σ₁ img img₁ vi₁) (h₂ : LPost V S σ₁ σ₂ img₁ img₂ vi₂) :
    LPost V S σ σ₂ img img₂ vi₂ := by
  refine ⟨h₂.imgOK, h₂.tabs, h₂.tacc, h₂.ls, h₁.grow.trans h₂.grow h₂.ext, h₁.ext.trans h₂.ext, ?_, ?_,
    h₂.decl.trans h₁.decl, h₂.natRes.trans h₁.natRes, h₂.strRes.trans h₁.strRes,
    ConLecheX86.Prove.View.StoreStepR.trans h₁.ext h₁.decl h₁.natRes h₁.strRes h₁.rbits h₂.rbits⟩
  · have e1 := h₁.only
    have e2 := h₂.only
    calc σ₂ = { σ₁ with store := σ₂.store, lsimp := σ₂.lsimp } := e2
      _ = { σ with store := σ₂.store, lsimp := σ₂.lsimp } := by rw [e1]
  · intro g ent hc ha w hw
    obtain ⟨g, rfl⟩ : ∃ n : Nat, n = g := ⟨_, rfl⟩
    cases hb : σ₁.store.nodes[g]? with
    | none => exact h₂.fresh g ent hc hb w hw
    | some ent' =>
      have e : ent' = ent := Option.some.inj ((h₂.ext.nodes g ent' hb).symm.trans hc)
      subst e
      have hok := h₁.imgOK
      have hspan : @LE.le Nat instLENat (g + ent'.node.units) σ₁.store.top := (hok.wf2.span g ent' hb).2
      have hwl : 2 * w + 2 ≤ ent'.node.units := cacheWords2_lt ent'.node w hw
      have hlt0 : g + 2 * w < img₁.top := by rw [hok.top]; omega
      have hlt1 : g + 2 * w + 1 < img₁.top := by rw [hok.top]; omega
      have hi : img₂.us.getD (g + 2 * w + 1) 0 = img₁.us.getD (g + 2 * w + 1) 0 := by
        rcases h₂.grow.old _ hlt1 with e2 | ⟨h', hh', hl'⟩
        · exact e2
        · have hh2 : @Eq Nat (g + 2 * w + 1) (h' + 4) := hh'
          have := apart_cell2 h₂.imgOK.wf2 hc (j := 2 * w + 1) (by omega) hl' (by omega)
          omega
      rcases h₂.grow.old _ hlt0 with e2 | ⟨h', hh', hl'⟩
      · have hu : u64At img₂.us (g + 2 * w) = u64At img₁.us (g + 2 * w) := by
          unfold u64At; rw [e2, hi]
        rcases h₁.fresh g ent' hb ha w hw with z | ⟨hw2, hl1, hi1⟩
        · exact Or.inl (hu.trans z)
        · subst hw2
          refine Or.inr ⟨rfl, hl1.ext h₂.ext, ?_⟩
          have e5 : g + 2 * 2 + 1 = g + 5 := by omega
          rw [e5] at hi
          exact hi.trans hi1
      · have hh2 : @Eq Nat (g + 2 * w) (h' + 4) := hh'
        have hg' : h' = g := apart_cell2 h₂.imgOK.wf2 hc (j := 2 * w) (by omega) hl' hh'
        have hw2 : w = 2 := by omega
        subst hw2
        rw [hg'] at hl'
        refine Or.inr ⟨rfl, hl', ?_⟩
        have e5 : g + 2 * 2 + 1 = g + 5 := by omega
        rw [e5] at hi
        refine hi.trans ?_
        rcases h₁.fresh g ent' hb ha 2 hw with z | ⟨_, _, hi1⟩
        · have hh := WordsU.u64At_hi img₁.us (g + 2 * 2)
          rw [z, e5] at hh
          exact hh.symm.trans (by decide)
        · exact hi1

/-- `LPost` keeps the access facts of the store's image. -/
theorem LPost.acc [XHost] {V : Tables2} {S B : BitVec 64} {σ σ' : RState} {img img' : StoreImg2} {vi' : V.Img}
    (h : LPost V S σ σ' img img' vi') (ha : StoreAcc2 B S img) : StoreAcc2 B S img' :=
  ha.of_geom h.grow.len h.grow.tabs h.grow.keep

/-! ## The memo write -/

theorem fieldsOK2_above {us us' : List (BitVec 32)} {h : Nat} {v : Node}
    (H : ∀ m, h ≤ m → m < h + v.units → us'.getD m 0 = us.getD m 0) (hf : FieldsOK2 us h v) :
    FieldsOK2 us' h v := by
  have U : ∀ j, h ≤ j → j + 2 ≤ h + v.units → u64At us' j = u64At us j := fun j hj1 hj => by
    unfold u64At; rw [H j (by omega) (by omega), H (j + 1) (by omega) (by omega)]
  rcases v with ((i|⟨i, ty⟩|u|⟨n, ls⟩|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|⟨t, x, b⟩|x|x|⟨sn, i, e⟩)|
    (_|u|⟨u, w⟩|⟨u, w⟩|n)|hs|(_|⟨p, x⟩|⟨p, k⟩)|x|x)
  all_goals simp only [FieldsOK2] at hf ⊢
  all_goals simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false, ite_true] at H U
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [H _ (by omega) (by omega), H _ (by omega) (by omega)]; exact hf
  · rw [H _ (by omega) (by omega), H _ (by omega) (by omega)]; exact hf
  · rw [H _ (by omega) (by omega), H _ (by omega) (by omega)]; exact hf
  · rw [U (h + 2) (by omega) (by omega), U (h + 6) (by omega) (by omega)]; exact hf
  · intro hx
    have hx' : x < 2 ^ 64 := hx
    simp only [hx', ite_true] at U
    rw [U _ (by omega) (by omega)]; exact hf hx
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U (h + 2) (by omega) (by omega), U (h + 6) (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · refine ⟨by rw [U _ (by omega) (by omega)]; exact hf.1, fun i hi => ?_⟩
    rw [H (h + 4 + i) (by omega) (by omega)]
    exact hf.2 i hi
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U (h + 2) (by omega) (by omega), U (h + 6) (by omega) (by omega)]; exact hf
  · refine ⟨by rw [U _ (by omega) (by omega)]; exact hf.1, fun j hj => ?_⟩
    rw [U (h + 4 + 2 * j) (by omega) (by omega)]
    exact hf.2 j hj
  · refine ⟨by rw [U _ (by omega) (by omega)]; exact hf.1, fun j hj => ?_⟩
    rw [U (h + 4 + 2 * j) (by omega) (by omega)]
    exact hf.2 j hj

/-- A level node's fields are its units `h + 2`, `h + 3` only. -/
theorem fieldsOK2_l {us us' : List (BitVec 32)} {h : Nat} {v : NodeL}
    (H2 : us'.getD (h + 2) 0 = us.getD (h + 2) 0) (H3 : us'.getD (h + 3) 0 = us.getD (h + 3) 0)
    (hf : FieldsOK2 us h (.l v)) : FieldsOK2 us' h (.l v) := by
  have U : u64At us' (h + 2) = u64At us (h + 2) := by unfold u64At; rw [H2, H3]
  cases v <;> simp only [FieldsOK2] at hf ⊢ <;> first | (rw [U]; exact hf) | exact hf

/-- **The lsimp write keeps the store's image**: a level node's unit `h + 4` is neither a header nor a field of any
node (`HdrOK` reads unit `h`, `FieldsOK2` of a level node units `h + 2`, `h + 3`; the nodes do not overlap). -/
theorem StoreImgOK2.lput {st : Store} {img : StoreImg2} {u v : Nat} (hok : StoreImgOK2 st img) (hu : IsL st u) :
    StoreImgOK2 st { img with us := lput img.us u v } := by
  obtain ⟨eu, heu, lv, hlv⟩ := hu.entry
  have hwf := hok.wf2
  have hsu := IsL.span2 hwf hu
  have hoff : ∀ (c : Nat) (ec : Entry), st.nodes[c]? = some ec → c ≠ u + 4 := by
    intro c ec hc hcu
    have : @LE.le Nat instLENat (u + eu.node.units) c := hwf.apart u eu c ec heu hc (show @LT.lt Nat instLTNat u c by omega)
    have h6 : eu.node.units = 6 := by rw [hlv]; cases lv <;> rfl
    omega
  refine ⟨hwf, ⟨by rw [lput_length]; exact hok.arena.len, ?_, ?_, fun (h : Nat) ent he => ?_,
    fun (g : Nat) eg hg => fvr_frame hwf.toWF (fun (c : Nat) ec hc => lput_ne (hoff c ec hc)) hg
      (hok.arena.fvr g eg hg)⟩, hok.top, hok.limit,
    hok.tapp, hok.tlam, hok.tpi, hok.behind.write_in hwf (lput_length ..)
      ⟨u, eu, heu, by show (u : Nat) < u + 4; omega, by
        have h6 : eu.node.units = 6 := by rw [hlv]; cases lv <;> rfl
        show u + 4 < u + eu.node.units
        omega⟩ (fun m hm => lput_ne hm), hok.floor, hok.tie⟩
  · show (LvlC.lput img.us u v).getD 0 0 = 0
    rw [lput_ne (by omega)]; exact hok.arena.unit0
  · show (LvlC.lput img.us u v).getD 1 0 = 0
    rw [lput_ne (by omega)]; exact hok.arena.unit1
  · show HdrOK (hdrAt (LvlC.lput img.us u v) h) ent.node ent.hdr (st.resBit h) ∧
      FieldsOK2 (LvlC.lput img.us u v) h ent.node
    obtain ⟨hH, hF⟩ := hok.arena.node h ent he
    have hsp : 2 ≤ h ∧ h + ent.node.units ≤ st.top := hwf.span h ent he
    have hup := Node.units_pos ent.node
    have hhd : hdrAt (LvlC.lput img.us u v) h = hdrAt img.us h := by
      unfold hdrAt
      by_cases hh : h = u
      · rw [lput_ne (by omega)]
      · rcases Nat.lt_or_gt_of_ne hh with hlt | hgt
        · have : @LE.le Nat instLENat (h + ent.node.units) u := hwf.apart h ent u eu he heu hlt
          rw [lput_ne (by omega)]
        · have : @LE.le Nat instLENat (u + eu.node.units) h := hwf.apart u eu h ent heu he hgt
          have h6 : eu.node.units = 6 := by rw [hlv]; cases lv <;> rfl
          rw [lput_ne (by omega)]
    rw [hhd]
    by_cases hh : h = u
    · subst hh
      have e : ent = eu := by rw [heu] at he; exact (Option.some.inj he).symm
      subst e
      refine ⟨hH, ?_⟩
      rw [hlv] at hF ⊢
      exact fieldsOK2_l (lput_ne (by omega)) (lput_ne (by omega)) hF
    · have hap : h + ent.node.units ≤ u ∨ u + 6 ≤ h := by
        rcases Nat.lt_or_gt_of_ne hh with hlt | hgt
        · have : @LE.le Nat instLENat (h + ent.node.units) u := hwf.apart h ent u eu he heu hlt
          omega
        · have : @LE.le Nat instLENat (u + eu.node.units) h := hwf.apart u eu h ent heu he hgt
          have h6 : eu.node.units = 6 := by rw [hlv]; cases lv <;> rfl
          omega
      exact ⟨hH, fieldsOK2_above (fun m hm1 hm2 => lput_ne (by omega)) hF⟩

/-- **The lsimp write is the model's put**: `u` a level node of `l`, `r` a handle of `Level.simplify l`. -/
theorem LsRel.put {σ : RState} {us : List (BitVec 32)} {u r : Nat} {l : Level} (hl : LsRel σ us)
    (hu : σ.store.decodeL u = some l) (hr : σ.store.decodeL r = some (Level.simplify l)) (hr0 : r ≠ 0)
    (hr32 : r < 2 ^ 32) (hlen : u + 4 < us.length) :
    LsRel { σ with lsimp := σ.lsimp.put u r } (lput us u r) := by
  have hul : IsL σ.store u := isL_of_decodeL hu
  refine ⟨fun h hh => ?_, fun h w hw => ?_, fun a b hab => ?_⟩
  · show (σ.lsimp.put u r).get? h = dec32 ((lput us u r).getD (h + 4) 0#32).toNat
    by_cases e : h = u
    · subst e
      rw [lput_self32 hlen, memo_put_self]
      have : (BitVec.ofNat 32 r).toNat = r := by simp only [BitVec.toNat_ofNat]; omega
      rw [this]; unfold dec32; simp only [hr0, ↓reduceIte]
    · rw [lput_ne32 (by omega), memo_put_ne (Ne.symm e)]
      exact hl.cell h hh
  · rcases Memo.get?_put hw with ⟨rfl, -⟩ | hw'
    · exact hul
    · exact hl.dom h w hw'
  · rcases Memo.get?_put hab with ⟨rfl, rfl⟩ | hab'
    · exact ⟨l, hu, hr⟩
    · exact hl.back a b hab'

theorem LPost.put {V : Tables2} {S : BitVec 64} {σ : RState} {img : StoreImg2} {vi : V.Img} {u r : Nat} {l : Level}
    (hK : LKeep V) (hok : StoreImgOK2 σ.store img) (hv : V.ok σ.store img vi) (ha : V.acc S vi)
    (hl : LsRel σ img.us) (hu : σ.store.decodeL u = some l) (hr : σ.store.decodeL r = some (Level.simplify l))
    (hr0 : r ≠ 0) (hr32 : r < 2 ^ 32) :
    LPost V S σ { σ with lsimp := σ.lsimp.put u r } img { img with us := lput img.us u r } vi := by
  have hul := isL_of_decodeL hu
  have hlen : u + 4 < img.us.length := by
    have := IsL.span2 hok.wf2 hul
    have := hok.wf2.top_le
    rw [hok.arena.len]; omega
  exact ⟨StoreImgOK2.lput hok hul, hK hok.wf2 hul hv, ha, hl.put hu hr hr0 hr32 hlen, LGrow.lput hul,
    Store.Ext.refl _, rfl, fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (Option.some_ne_none _), rfl, rfl,
    rfl, ConLecheX86.Prove.View.StoreStepR.refl _⟩

/-- A memo hit: the cell's value is the model's entry. -/
theorem LsRel.hit {σ : RState} {us : List (BitVec 32)} {u : Nat} (hl : LsRel σ us) (hu : IsL σ.store u)
    (h0 : (us.getD (u + 4) 0#32).toNat ≠ 0) : σ.lsimp.get? u = some (us.getD (u + 4) 0#32).toNat := by
  rw [hl.cell u hu]; unfold dec32; simp only [h0, ↓reduceIte]

/-- A memo miss: the cell is 0. -/
theorem LsRel.miss {σ : RState} {us : List (BitVec 32)} {u : Nat} (hl : LsRel σ us) (hu : IsL σ.store u)
    (h0 : (us.getD (u + 4) 0#32).toNat = 0) : σ.lsimp.get? u = none := by
  rw [hl.cell u hu, h0]; rfl

end ConLecheX86.F2.Prove.Lvl.LvlC
