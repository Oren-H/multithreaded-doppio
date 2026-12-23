import ConLecheX86.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.FlushCone.Cap16.TopCanon
import ConLecheX86.Prove.Env.Step

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf KindAt u32At tableOfK listWords)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopValue

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame

/-! ## Part A. Agreement survives a larger store -/

theorem node_ext' {st st' : Store} {h : Handle} {v : Node} (hx : st.Ext st') (hn : st.node? h = some v) :
    st'.node? h = some v := by
  unfold Store.node? at hn ⊢
  cases hent : st.nodes[h]? with
  | none => rw [hent] at hn; simp at hn
  | some ent => rw [hent] at hn; rw [hx.nodes h ent hent]; exact hn

theorem decE_none {st : Store} {h : Handle} (hv : st.viewE? h = none) : st.decodeE h = none := by
  rw [Store.decodeE.eq_def, hv]
theorem decL_none {st : Store} {h : Handle} (hv : st.viewL? h = none) : st.decodeL h = none := by
  rw [Store.decodeL.eq_def, hv]
theorem decLs_none {st : Store} {h : Handle} (hv : st.viewLs? h = none) : st.decodeLs h = none := by
  unfold Store.decodeLs; rw [hv]
theorem decN_none {st : Store} {h : Handle} (hv : st.viewN? h = none) : st.decodeN h = none := by
  rw [Store.decodeN.eq_def, hv]
theorem decS_none {st : Store} {h : Handle} (hv : st.viewS? h = none) : st.decodeS h = none := by
  unfold Store.decodeS; exact hv
theorem decB_none {st : Store} {h : Handle} (hv : st.viewB? h = none) : st.decodeB h = none := by
  unfold Store.decodeB; exact hv

/-- **The decodes of a node do not move when the store grows** (`st` well formed): the node's own kind
decodes in `st` and so in `st'`, the views of the other kinds are `none` on both sides. -/
theorem dec_ext {st st' : Store} {h : Handle} {n : Node} (hwf : st.WF) (hx : st.Ext st')
    (hn : st.node? h = some n) :
    st'.decodeE h = st.decodeE h ∧ st'.decodeL h = st.decodeL h ∧ st'.decodeLs h = st.decodeLs h ∧
      st'.decodeN h = st.decodeN h ∧ st'.decodeS h = st.decodeS h ∧ st'.decodeB h = st.decodeB h := by
  have hn' := node_ext' hx hn
  have hd := hwf.decodes_node hn
  cases n with
  | e w =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
    refine ⟨by rw [hy, ConLecheX86.Link.decodeE_ext hx hy], ?_, ?_, ?_, ?_, ?_⟩
    · rw [decL_none (by simp [Store.viewL?, hn']), decL_none (by simp [Store.viewL?, hn])]
    · rw [decLs_none (by simp [Store.viewLs?, hn']), decLs_none (by simp [Store.viewLs?, hn])]
    · rw [decN_none (by simp [Store.viewN?, hn']), decN_none (by simp [Store.viewN?, hn])]
    · rw [decS_none (by simp [Store.viewS?, hn']), decS_none (by simp [Store.viewS?, hn])]
    · rw [decB_none (by simp [Store.viewB?, hn']), decB_none (by simp [Store.viewB?, hn])]
  | l w =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
    refine ⟨?_, by rw [hy, ConLecheX86.Link.decodeL_ext hx hy], ?_, ?_, ?_, ?_⟩
    · rw [decE_none (by simp [Store.viewE?, hn']), decE_none (by simp [Store.viewE?, hn])]
    · rw [decLs_none (by simp [Store.viewLs?, hn']), decLs_none (by simp [Store.viewLs?, hn])]
    · rw [decN_none (by simp [Store.viewN?, hn']), decN_none (by simp [Store.viewN?, hn])]
    · rw [decS_none (by simp [Store.viewS?, hn']), decS_none (by simp [Store.viewS?, hn])]
    · rw [decB_none (by simp [Store.viewB?, hn']), decB_none (by simp [Store.viewB?, hn])]
  | ls us =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
    refine ⟨?_, ?_, by rw [hy, ConLecheX86.Link.decodeLs_ext hx hy], ?_, ?_, ?_⟩
    · rw [decE_none (by simp [Store.viewE?, hn']), decE_none (by simp [Store.viewE?, hn])]
    · rw [decL_none (by simp [Store.viewL?, hn']), decL_none (by simp [Store.viewL?, hn])]
    · rw [decN_none (by simp [Store.viewN?, hn']), decN_none (by simp [Store.viewN?, hn])]
    · rw [decS_none (by simp [Store.viewS?, hn']), decS_none (by simp [Store.viewS?, hn])]
    · rw [decB_none (by simp [Store.viewB?, hn']), decB_none (by simp [Store.viewB?, hn])]
  | n w =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
    refine ⟨?_, ?_, ?_, by rw [hy, ConLecheX86.Link.decodeN_ext hx hy], ?_, ?_⟩
    · rw [decE_none (by simp [Store.viewE?, hn']), decE_none (by simp [Store.viewE?, hn])]
    · rw [decL_none (by simp [Store.viewL?, hn']), decL_none (by simp [Store.viewL?, hn])]
    · rw [decLs_none (by simp [Store.viewLs?, hn']), decLs_none (by simp [Store.viewLs?, hn])]
    · rw [decS_none (by simp [Store.viewS?, hn']), decS_none (by simp [Store.viewS?, hn])]
    · rw [decB_none (by simp [Store.viewB?, hn']), decB_none (by simp [Store.viewB?, hn])]
  | s y =>
    have hy : st.decodeS h = some y := by simp only [Store.decodeS, Store.viewS?, hn]
    have hb : st.decodeB h = some y.toUTF8 := by simp only [Store.decodeB, Store.viewB?, hn]
    refine ⟨?_, ?_, ?_, ?_, by rw [hy, ConLecheX86.Link.decodeS_ext hx hy],
      by rw [hb, ConLecheX86.Link.decodeB_ext hx hb]⟩
    · rw [decE_none (by simp [Store.viewE?, hn']), decE_none (by simp [Store.viewE?, hn])]
    · rw [decL_none (by simp [Store.viewL?, hn']), decL_none (by simp [Store.viewL?, hn])]
    · rw [decLs_none (by simp [Store.viewLs?, hn']), decLs_none (by simp [Store.viewLs?, hn])]
    · rw [decN_none (by simp [Store.viewN?, hn']), decN_none (by simp [Store.viewN?, hn])]
  | bs y =>
    have hb : st.decodeB h = some y := by simp only [Store.decodeB, Store.viewB?, hn]
    refine ⟨?_, ?_, ?_, ?_, ?_, by rw [hb, ConLecheX86.Link.decodeB_ext hx hb]⟩
    · rw [decE_none (by simp [Store.viewE?, hn']), decE_none (by simp [Store.viewE?, hn])]
    · rw [decL_none (by simp [Store.viewL?, hn']), decL_none (by simp [Store.viewL?, hn])]
    · rw [decLs_none (by simp [Store.viewLs?, hn']), decLs_none (by simp [Store.viewLs?, hn])]
    · rw [decN_none (by simp [Store.viewN?, hn']), decN_none (by simp [Store.viewN?, hn])]
    · rw [decS_none (by simp [Store.viewS?, hn']), decS_none (by simp [Store.viewS?, hn])]

/-- A handle a live node of the read store agrees with is a node of the other store. -/
theorem node_of_agree {src st : Store} {h h1 : Handle} {v : Node} (hwf0 : src.WF)
    (hn : src.node? h = some v) (ha : denoteAgree src st h h1) : ∃ n1, st.node? h1 = some n1 := by
  have hd := hwf0.decodes_node hn
  obtain ⟨aE, aL, aLs, aN, aS, aB⟩ := ha
  suffices hs : (st.nodes[h1]?).isSome = true by
    obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨ent.node, by simp [Store.node?, he]⟩
  cases v with
  | e w =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
    exact ConLecheX86.Link.isSome_nodes_of_decodeE (by rw [aE, hy]; rfl)
  | l w =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
    exact ConLecheX86.Link.isSome_nodes_of_decodeL (by rw [aL, hy]; rfl)
  | ls us =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
    exact ConLecheX86.Link.isSome_nodes_of_decodeLs (by rw [aLs, hy]; rfl)
  | n w =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
    exact ConLecheX86.Link.isSome_nodes_of_decodeN (by rw [aN, hy]; rfl)
  | s y =>
    have hy : src.decodeS h = some y := by simp only [Store.decodeS, Store.viewS?, hn]
    exact ConLecheX86.Link.isSome_nodes_of_decodeS (by rw [aS, hy]; rfl)
  | bs y =>
    have hy : src.decodeB h = some y := by simp only [Store.decodeB, Store.viewB?, hn]
    exact ConLecheX86.Link.isSome_nodes_of_decodeB (by rw [aB, hy]; rfl)

/-- **`denoteAgree` survives a larger, well-formed-from store.** -/
theorem agree_ext {src st st' : Store} {h h1 : Handle} {v : Node} (hwf0 : src.WF)
    (hn : src.node? h = some v) (hwf : st.WF) (hx : st.Ext st') (ha : denoteAgree src st h h1) :
    denoteAgree src st' h h1 := by
  obtain ⟨n1, hn1⟩ := node_of_agree hwf0 hn ha
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := dec_ext hwf hx hn1
  obtain ⟨aE, aL, aLs, aN, aS, aB⟩ := ha
  exact ⟨e1.trans aE, e2.trans aL, e3.trans aLs, e4.trans aN, e5.trans aS, e6.trans aB⟩

/-! ## Part B. The renaming after the field -/

/-- The renaming with the field's handle `hn` sent to its promotion `h'`. -/
def rhoAfter (rho : Handle → Handle) (hn h' : Handle) : Handle → Handle :=
  fun u => if u = hn then h' else rho u

/-- **Every handle the renaming already spoke of keeps its image**. -/
theorem rho_keep {V : Tables} {x : PromoArgs V} {gh : Ghost V} {st' : Store} {hn h' u : Handle}
    (hwf0 : x.st.WF) (hlive : x.sb ≤ hn → (x.st.node? hn).isSome)
    (hpw : PromotedW x.st gh.st st' x.sb hn h') (hu : RenOK x gh u) :
    rhoAfter gh.rho hn h' u = gh.rho u := by
  unfold rhoAfter
  by_cases e : u = hn
  · subst e
    rw [if_pos rfl]
    by_cases hlt : u < x.sb
    · rw [(hpw.1 hlt).1, hu.2 hlt]
    · have hge : x.sb ≤ u := Nat.le_of_not_lt hlt
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hlive hge)
      exact (TopCanon74.promoted_canon hwf0 hv (ConLecheX86.Model.Store.Ext.refl _) (hu.1 hge).2
        (hpw.2 hge)).symm
  · rw [if_neg e]

theorem renOK_step {V : Tables} {x : PromoArgs V} {gh gh' : Ghost V} {u : Handle}
    (hwf0 : x.st.WF) (hwf : gh.st.WF) (hx : gh.st.Ext gh'.st) (hlive : x.sb ≤ u → (x.st.node? u).isSome)
    (hrho : gh'.rho u = gh.rho u) (h : RenOK x gh u) : RenOK x gh' u := by
  refine ⟨fun hge => ?_, fun hlt => by rw [hrho]; exact h.2 hlt⟩
  obtain ⟨hlt, hag⟩ := h.1 hge
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hlive hge)
  rw [hrho]
  exact ⟨Nat.lt_of_lt_of_le hlt hx.top, agree_ext hwf0 hv hwf hx hag⟩

/-! ## Part C. Renaming a record: congruence, the value-free part -/

theorem cv_congr {ρ ρ' : Handle → Handle} {cv : CValH} (h : ∀ u ∈ cv.hs, ρ' u = ρ u) :
    cv.mapH ρ' = cv.mapH ρ := by
  have h1 := h cv.name (by simp [CValH.hs])
  have h2 := h cv.type (by simp [CValH.hs])
  have h3 : cv.lps.map ρ' = cv.lps.map ρ := List.map_congr_left (fun u hu => h u (by simp [CValH.hs, hu]))
  simp only [CValH.mapH, h1, h2, h3]

theorem fire_congr {ρ ρ' : Handle → Handle} {f : RecRuleFireH} (h : ∀ u ∈ f.hs, ρ' u = ρ u) :
    f.mapH ρ' = f.mapH ρ := by
  cases f with
  | plain => rfl
  | nested lv ps =>
    simp only [RecRuleFireH.hs, List.mem_append] at h
    simp only [RecRuleFireH.mapH, List.map_congr_left (fun u hu => h u (Or.inl hu)),
      List.map_congr_left (fun u hu => h u (Or.inr hu))]
  | levels lv =>
    simp only [RecRuleFireH.hs] at h
    simp only [RecRuleFireH.mapH, List.map_congr_left (fun u hu => h u hu)]

theorem rule_congr {ρ ρ' : Handle → Handle} {r : RecRuleH} (h : ∀ u ∈ r.hs, ρ' u = ρ u) :
    r.mapH ρ' = r.mapH ρ := by
  have h1 := h r.ctor (by simp [RecRuleH.hs])
  have h2 := h r.rhs (by simp [RecRuleH.hs])
  have h3 := fire_congr (ρ := ρ) (ρ' := ρ') (f := r.fire) (fun u hu => h u (by simp [RecRuleH.hs, hu]))
  simp only [RecRuleH.mapH, h1, h2, h3]

theorem mapH_congr {ρ ρ' : Handle → Handle} {c : CInfoH} (h : ∀ u ∈ c.hs, ρ' u = ρ u) :
    c.mapH ρ' = c.mapH ρ := by
  cases c with
  | axiomInfo v =>
    simp only [CInfoH.hs] at h
    simp only [CInfoH.mapH, cv_congr h]
  | defnInfo v x hi =>
    simp only [CInfoH.hs, List.mem_cons] at h
    simp only [CInfoH.mapH, cv_congr (fun u hu => h u (Or.inr hu)), h x (Or.inl rfl)]
  | thmInfo v =>
    simp only [CInfoH.hs] at h
    simp only [CInfoH.mapH, cv_congr h]
  | indInfo v cs =>
    simp only [CInfoH.hs, List.mem_append, IndCapsH.hs] at h
    have e1 : cs.all.map ρ' = cs.all.map ρ := List.map_congr_left (fun u hu => h u (Or.inr (Or.inl hu)))
    have e2 : cs.ctors.map ρ' = cs.ctors.map ρ := List.map_congr_left (fun u hu => h u (Or.inr (Or.inr hu)))
    simp only [CInfoH.mapH, IndCapsH.mapH, cv_congr (fun u hu => h u (Or.inl hu)), e1, e2]
  | ctorInfo v nP nF T =>
    simp only [CInfoH.hs, List.mem_cons] at h
    simp only [CInfoH.mapH, cv_congr (fun u hu => h u (Or.inr hu)), h T (Or.inl rfl)]
  | recInfo v mI rP isK rs =>
    simp only [CInfoH.hs, List.mem_append, List.mem_flatMap] at h
    have e : rs.map (RecRuleH.mapH ρ') = rs.map (RecRuleH.mapH ρ) :=
      List.map_congr_left (fun r hr => rule_congr (fun u hu => h u (Or.inr ⟨r, hr, hu⟩)))
    simp only [CInfoH.mapH, cv_congr (fun u hu => h u (Or.inl hu)), e]

theorem cv_mapH (ρ : Handle → Handle) (c : CInfoH) : (c.mapH ρ).cv = c.cv.mapH ρ := by
  cases c <;> rfl

theorem cv_mapCv (ρ : Handle → Handle) (c : CInfoH) : (mapCv ρ c).cv = c.cv.mapH ρ := by
  cases c <;> rfl

/-- A renaming keeps a rule's fire SIZE: every field of a fire is a list of handles, which `mapH` maps. -/
theorem fireWords_mapH (ρ : Handle → Handle) : ∀ f : RecRuleFireH,
    ConLecheX86.Prove.Env.Laid.fireWords (f.mapH ρ) = ConLecheX86.Prove.Env.Laid.fireWords f
  | .plain => rfl
  | .levels _ => by simp [RecRuleFireH.mapH, ConLecheX86.Prove.Env.Laid.fireWords]
  | .nested _ _ => by simp [RecRuleFireH.mapH, ConLecheX86.Prove.Env.Laid.fireWords]

theorem shape_mapCv_mapH (ρ ρ' : Handle → Handle) : ∀ c : CInfoH,
    ConLecheX86.Prove.Env.Laid.Shape (mapCv ρ c) (c.mapH ρ')
  | .axiomInfo _ => by simp [ConLecheX86.Prove.Env.Laid.Shape, mapCv, CInfoH.mapH, CValH.mapH]
  | .defnInfo .. => by simp [ConLecheX86.Prove.Env.Laid.Shape, mapCv, CInfoH.mapH, CValH.mapH]
  | .thmInfo _ => by simp [ConLecheX86.Prove.Env.Laid.Shape, mapCv, CInfoH.mapH, CValH.mapH]
  | .ctorInfo .. => by simp [ConLecheX86.Prove.Env.Laid.Shape, mapCv, CInfoH.mapH, CValH.mapH]
  | .indInfo .. => by
      simp [ConLecheX86.Prove.Env.Laid.Shape, mapCv, CInfoH.mapH, CValH.mapH, IndCapsH.mapH]
  | .recInfo .. => by
      simp [ConLecheX86.Prove.Env.Laid.Shape, mapCv, CInfoH.mapH, CValH.mapH, List.map_map,
        Function.comp_def, RecRuleH.mapH, fireWords_mapH]

/-! ## Part D. The one half rewritten -/

def valJ (o : Nat) : Nat := 2 * (o + 2) + 1

section Write

variable {ws : List (BitVec 64)} {o : Nat} {w : BitVec 32}

theorem fld_lo (a b : BitVec 32) : fld (b ++ a) 0 32 = a.toNat := by
  unfold fld
  rw [append_toNat]
  have := a.isLt
  simp only [Nat.pow_zero, Nat.div_one]
  omega

theorem fld_hi (a b : BitVec 32) : fld (b ++ a) 32 32 = b.toNat := by
  unfold fld
  rw [append_toNat]
  have := a.isLt
  have := b.isLt
  omega

theorem fld_kind (a b : BitVec 32) : fld (b ++ a) 0 8 = a.toNat % 2 ^ 8 := by
  unfold fld
  rw [append_toNat]
  simp only [Nat.pow_zero, Nat.div_one]
  omega

variable (hj : valJ o + 1 ≤ 2 * ws.length)
include hj

theorem w_out (q : Nat) (hq : q ≠ o + 2) : (setHalves ws (valJ o) [w]).getD q 0 = ws.getD q 0 :=
  getD_setHalves_out ws (valJ o) [w] (by simpa using hj) q (by simp only [valJ, List.length_cons, List.length_nil]; omega)

theorem half_lo (q : Nat) :
    (halves (setHalves ws (valJ o) [w])).getD (2 * q) 0 = (halves ws).getD (2 * q) 0 :=
  halves_getD_out ws (valJ o) [w] (by simpa using hj) (2 * q) (by simp only [valJ, List.length_cons, List.length_nil]; omega)

theorem w_lo : fld ((setHalves ws (valJ o) [w]).getD (o + 2) 0) 0 32 = fld (ws.getD (o + 2) 0) 0 32 := by
  rw [getD_halves (setHalves ws (valJ o) [w]), getD_halves ws, fld_lo, fld_lo, half_lo hj]

theorem w_hi : fld ((setHalves ws (valJ o) [w]).getD (o + 2) 0) 32 32 = w.toNat := by
  rw [getD_halves (setHalves ws (valJ o) [w]), fld_hi]
  have := halves_getD_in ws (valJ o) [w] (by simpa using hj) 0 (by simp)
  simp only [Nat.add_zero, List.getD_cons_zero] at this
  rw [show 2 * (o + 2) + 1 = valJ o from rfl, this]

theorem w_kind (q : Nat) : kindOf (setHalves ws (valJ o) [w]) q = kindOf ws q := by
  unfold kindOf
  rw [getD_halves (setHalves ws (valJ o) [w]), getD_halves ws, fld_kind, fld_kind, half_lo hj]

theorem w_size (q : Nat) (hq : q ≠ o + 2) : crecSize (setHalves ws (valJ o) [w]) q = crecSize ws q := by
  unfold crecSize; rw [w_out hj q hq]

theorem w_len : (setHalves ws (valJ o) [w]).length = ws.length :=
  length_setHalves ws (valJ o) [w] (by simpa using hj)

theorem w_agree {p n : Nat} (ht : InTile ws o p n) (h2 : 1 ≤ o + 2) :
    WAgree ws (setHalves ws (valJ o) [w]) p (p + n) := by
  intro q h1 h3
  refine w_out hj q ?_
  rcases ht with h | ⟨hp, hn⟩ | ⟨hp, hn⟩ <;> omega

/-- **A definition's value word rewritten.** -/
theorem crec_defn {lim : Nat} {cv : CValH} {v : Handle} {hi}
    (hc : CRecOK ws lim o (.defnInfo cv v hi)) (ht : TailsIn ws o (.defnInfo cv v hi)) :
    CRecOK (setHalves ws (valJ o) [w]) lim o (.defnInfo cv w.toNat hi) := by
  obtain ⟨h0, h1, h2, h3, k1, k2, k3⟩ := hc
  have hl : InTile ws o (fld (ws.getD (o + 1) 0) 32 32) (listWords cv.lps.length) := ht.2.1
  refine ⟨h0, ?_, ?_, ?_, ?_, w_hi hj, ?_⟩
  · rw [w_out hj (o + 1) (by omega)]; exact h1
  · rw [w_out hj (o + 1) (by omega)]; exact ListAt.frame h2 (w_agree hj hl (by omega))
  · rw [w_lo hj]; exact h3
  · rw [w_out hj o (by omega)]; exact k1
  · rw [w_out hj o (by omega), w_out hj (o + 3) (by omega)]; exact k3

/-- **A theorem's byte 20 rewritten**: the view does not read it. -/
theorem crec_thm {lim : Nat} {cv : CValH} (hc : CRecOK ws lim o (.thmInfo cv))
    (ht : TailsIn ws o (.thmInfo cv)) : CRecOK (setHalves ws (valJ o) [w]) lim o (.thmInfo cv) := by
  obtain ⟨h0, h1, h2, h3, k1⟩ := hc
  have hl : InTile ws o (fld (ws.getD (o + 1) 0) 32 32) (listWords cv.lps.length) := ht.2.1
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · rw [w_out hj (o + 1) (by omega)]; exact h1
  · rw [w_out hj (o + 1) (by omega)]; exact ListAt.frame h2 (w_agree hj hl (by omega))
  · rw [w_lo hj]; exact h3
  · show fld ((setHalves ws (valJ o) [w]).getD o 0) 0 8 = 3
    rw [w_out hj o (by omega)]; exact k1

/-- **The tails of a record whose kind has none stay in its tile** after the write. -/
theorem tails_write {c c' : CInfoH} (ht : TailsIn ws o c) (hl : c'.cv.lps.length = c.cv.lps.length)
    (hk : KTails (setHalves ws (valJ o) [w]) o c') (hap : TailsApart (setHalves ws (valJ o) [w]) o c') :
    TailsIn (setHalves ws (valJ o) [w]) o c' := by
  have hs := w_size (w := w) hj o (by omega)
  refine ⟨by rw [hs]; exact ht.1, ?_, hk, hap⟩
  have h1 := ht.2.1
  unfold InTile at h1 ⊢
  rw [hs, w_out hj (o + 1) (by omega), hl]
  exact h1

end Write

/-! ## Part E. The ghost after the field -/

def valW {V : Tables} (gh : Ghost V) : BitVec 32 := (halves gh.e.ews).getD (valJ gh.i) 0

/-- The renaming after the field. -/
abbrev rhoA {V : Tables} (gh : Ghost V) (h' : BitVec 32) : Handle → Handle :=
  rhoAfter gh.rho (valW gh).toNat h'.toNat

def vAfter {V : Tables} (gh : Ghost V) (k0 : Nat) (c : CInfoH) (h' : BitVec 32) : EnvT :=
  ⟨gh.V.consts.setIfInBounds k0 (c.mapH (rhoA gh h')), gh.V.tables⟩

def after {V : Tables} (gh : Ghost V) (k0 : Nat) (c : CInfoH) (st' : Store) (img' : StoreImg) (vi' : V.Img)
    (h' : BitVec 32) : Ghost V :=
  { st := st', img := img', vi := vi', e := gh.e.setHalves (valJ gh.i) [h'], V := vAfter gh k0 c h',
    rho := rhoA gh h', i := gh.i }

/-- Two records at one offset are one record. -/
theorem off_inj {off : List Nat} (hm : off.Pairwise (· < ·)) {k k' o : Nat} (h1 : off[k]? = some o)
    (h2 : off[k']? = some o) : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := off_lt hm h h1 h2; omega
  · exact h
  · have := off_lt hm h h2 h1; omega

/-! ## Part F. What the store keeps by itself -/

section Kids

open ConLecheX86.Link ConLecheX86.Model.Store

theorem lList_some {st : Store} : ∀ {us : List Handle}, (st.decodeLList us).isSome = true →
    ∀ u ∈ us, (st.decodeL u).isSome = true
  | [], _ => by simp
  | u :: us, h => by
    have h' : (opt2 List.cons (st.decodeL u) (st.decodeLList us)).isSome = true := h
    rw [opt2_isSome, Bool.and_eq_true] at h'
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h'.1
    · exact lList_some h'.2 v hv

/-- **Every child of a node has a node** (well formed: the node decodes, so every child decodes). -/
theorem kids_some {st : Store} {h : Handle} {v : Node} (hn : st.node? h = some v) (hd : st.Decodes h v) :
    ∀ c ∈ v.kids, (st.nodes[c]?).isSome = true := by
  rcases v with (w|w|us|w|x)
  · have hv := viewE_of_node hn
    simp only [Decodes] at hd
    rw [Store.decodeE.eq_def, hv] at hd
    cases w <;>
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, opt3_isSome, below_isSome,
        Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] <;> and_intros <;>
      first
        | exact isSome_nodes_of_decodeE (by simp only [hd])
        | exact isSome_nodes_of_decodeL (by simp only [hd])
        | exact isSome_nodes_of_decodeLs (by simp only [hd])
        | exact isSome_nodes_of_decodeN (by simp only [hd])
        | (rename_i w
           unfold litKid
           split at hd <;> rename_i hm <;>
             simp only [hm, ↓reduceIte, Option.isSome_map, below_isSome, Bool.and_eq_true, decide_eq_true_eq] at hd ⊢ <;>
             first
               | exact isSome_nodes_of_decodeS hd.2
               | exact isSome_nodes_of_decodeB hd.2)
  · have hv := viewL_of_node hn
    simp only [Decodes] at hd
    rw [Store.decodeL.eq_def, hv] at hd
    cases w <;>
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, below_isSome,
        Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] <;> and_intros <;>
      first
        | exact isSome_nodes_of_decodeL (by simp only [hd])
        | exact isSome_nodes_of_decodeN (by simp only [hd])
  · have hv := viewLs_of_node hn
    simp only [Decodes] at hd
    unfold decodeLs at hd
    rw [hv] at hd
    simp only [isSome_ite_none, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
    intro c hc
    exact isSome_nodes_of_decodeL (lList_some hd.2 c hc)
  · have hv := viewN_of_node hn
    simp only [Decodes] at hd
    rw [Store.decodeN.eq_def, hv] at hd
    cases w <;>
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, below_isSome,
        Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] <;> and_intros <;>
      first
        | exact isSome_nodes_of_decodeN (by simp only [hd])
        | exact isSome_nodes_of_decodeS (by simp only [hd])
  · simp only [Node.kids, List.not_mem_nil, false_implies, implies_true]
  · simp only [Node.kids, List.not_mem_nil, false_implies, implies_true]

/-- **Every child of a node of a well-formed store is a live handle below the top.** -/
theorem kids_live {st : Store} {h : Handle} {v : Node} (hwf : st.WF) (hn : st.node? h = some v) :
    ∀ c ∈ v.kids, 1 ≤ c ∧ c < st.top := by
  intro c hc
  have hd := hwf.decodes_node hn
  have hlt := decodes_kids_lt hn hd c hc
  obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp (kids_some hn hd c hc)
  obtain ⟨hc1, -⟩ := hwf.span c ent he
  obtain ⟨ent0, he0, -⟩ : ∃ ent0, st.nodes[h]? = some ent0 ∧ ent0.node = v := by
    simp only [Store.node?, Option.map_eq_some_iff] at hn; exact hn
  obtain ⟨-, hh2⟩ := hwf.span h ent0 he0
  exact ⟨hc1, Nat.lt_of_lt_of_le hlt (Nat.le_trans (Nat.le_add_right _ _) hh2)⟩

end Kids

theorem u32At_hi (ws : List (BitVec 64)) (p : Nat) : u32At ws p 1 = fld (ws.getD p 0) 32 32 := by
  simp [u32At]

theorem u32At_00 (ws : List (BitVec 64)) : u32At ws 0 0 = fld (ws.getD 0 0) 0 32 := by
  simp [u32At]

section After

variable {V : Tables} {gh : Ghost V} {k0 : Nat} {c : CInfoH} {st' : Store} {img' : StoreImg} {vi' : V.Img}
  {h' : BitVec 32}

@[simp] theorem after_st : (after gh k0 c st' img' vi' h').st = st' := rfl
@[simp] theorem after_img : (after gh k0 c st' img' vi' h').img = img' := rfl
@[simp] theorem after_vi : (after gh k0 c st' img' vi' h').vi = vi' := rfl
@[simp] theorem after_i : (after gh k0 c st' img' vi' h').i = gh.i := rfl
@[simp] theorem after_rho : (after gh k0 c st' img' vi' h').rho = rhoA gh h' := rfl
@[simp] theorem after_e : (after gh k0 c st' img' vi' h').e = gh.e.setHalves (valJ gh.i) [h'] := rfl
@[simp] theorem after_V : (after gh k0 c st' img' vi' h').V = vAfter gh k0 c h' := rfl

end After

/-! ## Part F'. The fire facts of the other records survive the write -/

/-- The kind byte at `o` is 6 only for a REC row. -/
theorem fire_in_tile {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (ht : TailsIn ws o c) (h6 : kindOf ws o = 6) (hne : FireWalked ws o) :
    InTile ws o (fireExtent ws o).1 (fireExtent ws o).2 := by
  have hk := hc.2.2.2.2
  unfold kindOf at h6
  cases c with
  | recInfo v mI rP isK rules =>
    have kt := ht.2.2.1
    simp only [KTails] at kt
    exact kt.2.2.1 hne
  | axiomInfo v => exfalso; simp only [KindAt] at hk; omega
  | defnInfo v w hint => exfalso; simp only [KindAt] at hk; have := hk.1; omega
  | thmInfo v => exfalso; simp only [KindAt] at hk; omega
  | indInfo v caps => exfalso; simp only [KindAt] at hk; have := hk.1; omega
  | ctorInfo v nP nF T => exfalso; simp only [KindAt] at hk; have := hk.1; omega

theorem rule_word_frame {ws ws' : List (BitVec 64)} {lim o i : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (ht : TailsIn ws o c) (ha : TileAgree ws ws' o) (h6 : kindOf ws o = 6)
    (hi : i < (rulesExtent ws o).2 / 2) :
    ws'.getD ((rulesExtent ws o).1 + 2 * i + 1) 0 = ws.getD ((rulesExtent ws o).1 + 2 * i + 1) 0 := by
  have hk := hc.2.2.2.2
  unfold kindOf at h6
  cases c with
  | recInfo v mI rP isK rules =>
    have kt := ht.2.2.1
    simp only [KTails] at kt
    simp only [KindAt] at hk
    have hlen := hk.2.2.2.2.1
    simp only [rulesExtent] at hi ⊢
    exact (kt.1.agree ha) _ (by omega) (by omega)
  | axiomInfo v => exfalso; simp only [KindAt] at hk; omega
  | defnInfo v w hint => exfalso; simp only [KindAt] at hk; have := hk.1; omega
  | thmInfo v => exfalso; simp only [KindAt] at hk; omega
  | indInfo v caps => exfalso; simp only [KindAt] at hk; have := hk.1; omega
  | ctorInfo v nP nF T => exfalso; simp only [KindAt] at hk; have := hk.1; omega

theorem FireAtW.frame {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : FireAtW ws o)
    (hc : CRecOK ws lim o c) (ht : TailsIn ws o c) (ha : TileAgree ws ws' o) : FireAtW ws' o := by
  have h6 := ht.1
  have hk := (kind_c5_frame ha h6).1
  have w4 := ha.hdr h6 4 (by omega)
  have hre : rulesExtent ws' o = rulesExtent ws o := by simp only [rulesExtent, w4]
  have hfe : (fireExtent ws' o).1 = (fireExtent ws o).1 := fireBase_frame ha h6
  intro h6' i hi
  rw [hk] at h6'
  rw [hre] at hi ⊢
  rw [hfe, rule_word_frame hc ht ha h6' hi]
  exact h h6' i hi

theorem FireLive.frame {ws ws' : List (BitVec 64)} {lim o sb : Nat} {src : Store} {c : CInfoH}
    (h : FireLive ws sb src o) (hc : CRecOK ws lim o c) (ht : TailsIn ws o c) (ha : TileAgree ws ws' o) :
    FireLive ws' sb src o := by
  have h6 := ht.1
  have hk := (kind_c5_frame ha h6).1
  intro h6' hne
  rw [hk] at h6'
  rw [fireWalked_frame ha h6] at hne
  have hin := fire_in_tile hc ht h6' hne
  obtain ⟨hl, hp, -, hu0⟩ := fire_parts_frame ha h6 hin
  have hb := fireBase_frame ha h6
  have key := fire_words ha hin
  have hpos := fireExtent_pos ws o
  have he1 : (fireExtent ws o).1 = fireBase ws o := rfl
  have hpin : firePin ws o = fireBase ws o + 1 + (fireLv ws o + 1) / 2 := rfl
  have hu : ∀ p m, fireBase ws o ≤ p + m / 2 → p + m / 2 < fireBase ws o + (fireExtent ws o).2 →
      u32At ws' p m = u32At ws p m := by
    intro p m h1 h2; unfold u32At; rw [key (p + m / 2) (by omega) (by omega)]
  have hf0 : ws'.getD (fireBase ws o) 0 = ws.getD (fireBase ws o) 0 := key _ (by omega) (by omega)
  obtain ⟨hA, hB⟩ := h h6' hne
  rw [hb, hl, hp, hf0]
  refine ⟨fun hkb i hi hge => ?_, fun hkb i hi hge => ?_⟩
  · have hx := fireExtent_lv (ews := ws) (o := o) hkb
    rw [hu (fireBase ws o + 1) i (by omega) (by omega)] at hge ⊢; exact hA hkb i hi hge
  · have hx := fireExtent_one (ews := ws) (o := o) hkb
    rw [hu0 hkb] at hi
    rw [hu (firePin ws o) (i + 1) (by omega) (by omega)] at hge ⊢; exact hB hkb i hi hge

/-! ## Part F''. The projection tables' rows -/

theorem ptab_congr {ρ ρ' : Handle → Handle} {t : ProjTableH} (h : ∀ u ∈ ProjTableH.hs t, ρ' u = ρ u) :
    t.mapH ρ' = t.mapH ρ := by
  have h1 := h t.structName (by simp [ProjTableH.hs])
  have h2 := h t.ctor (by simp [ProjTableH.hs])
  have h3 : t.levelParams.map ρ' = t.levelParams.map ρ := List.map_congr_left (fun u hu =>
    h u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hu))))
  have h4 : t.bodies.map ρ' = t.bodies.map ρ := by
    apply Array.ext'
    simp only [Array.toList_map]
    exact List.map_congr_left (fun u hu =>
      h u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hu))))
  simp only [ProjTableH.mapH, h1, h2, h3, h4]

end ConLecheX86.Prove.Cap16.TopValue
