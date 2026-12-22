import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.Prove.Store.GenView

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

/-- A live node of a `WF2` store lies in `[2, top)`, in units. -/
theorem gen_span2 {st : Store} (hwf : st.WF2) {g : Handle} {w : Node} (hw : st.node? g = some w) :
    2 ≤ (g : Nat) ∧ (g : Nat) + w.units ≤ st.top := by
  unfold Store.node? at hw
  obtain ⟨ent, hent, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact hwf.span g ent hent

/-- The two outcomes of a successful `intern2`, as `node?`: found (store unchanged) or added at the placement. -/
theorem gen_intern2_node? {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    st' = st ∨ (h = placeU st.top v ∧ st'.top = placeU st.top v + v.units ∧
      placeU st.top v + v.units ≤ st.cap ∧ st.index[v]? = none ∧
      ∀ g, st'.node? g = if g = placeU st.top v then some v else st.node? g) := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨hidx, -, hroom, rfl, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, rfl, hroom, hidx, fun g => ?_⟩
    rw [ConLecheX86.Link.addNode2_node?]
    by_cases hg : g = placeU st.top v
    · subst hg; simp
    · rw [if_neg (Ne.symm hg), if_neg hg]

theorem gen_intern2_live {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st'))
    {g : Handle} {w : Node} (hw : st'.node? g = some w) :
    (g = placeU st.top v ∧ w = v) ∨ st.node? g = some w := by
  rcases gen_intern2_node? hi with rfl | ⟨-, -, -, -, hn⟩
  · exact Or.inr hw
  · rw [hn] at hw
    split at hw
    · exact Or.inl ⟨‹_›, (Option.some.inj hw).symm⟩
    · exact Or.inr hw

/-- After a successful `intern2` in a well-formed store, every old node is kept. -/
theorem gen_intern2_old {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (h, st')) {g : Handle} {w : Node} (hw : st.node? g = some w) :
    st'.node? g = some w := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact hw
  · exact (ConLecheX86.Link.addNode2_ext hwf v).node? hw

/-- An `intern2` of a node T_GEN does not hold keeps `GenOK` (the table's image unchanged). -/
theorem GenOK.of_intern2_nonGen {st st' : Store} {t : GenImg} {v : Node} {h : Handle}
    (hg : GenOK st t) (hwf : st.WF) (hv : inGen v = false) (hi : st.intern2 v = some (h, st')) :
    GenOK st' t := by
  refine ⟨hg.lg_pos, hg.lg_le, hg.len, hg.count, hg.limit, hg.limit_lt, ?_, ?_, hg.lg_ge3, hg.al8, hg.nowrap⟩
  · intro i hi' hs
    obtain ⟨w, hw, hin, hsw⟩ := hg.sound i hi' hs
    exact ⟨w, gen_intern2_old hwf hi hw, hin, hsw⟩
  · intro g w hw hin
    rcases gen_intern2_live hi hw with ⟨-, rfl⟩ | hw0
    · rw [hv] at hin; cases hin
    · exact hg.complete g w hw0 hin

/-- A node T_GEN holds is not a 12-byte node, so it has `2 * words` units (at least 4). -/
theorem gen_units_of_inGen {w : Node} (hin : inGen w = true) : w.units = 2 * w.words := by
  have hs : w.small = false := by
    rcases w with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [inGen, genFixed, genVar, Node.small]
  simp only [Node.units, hs, Bool.false_eq_true, ite_false]

/-- An `intern2` of a node T_GEN does not hold keeps `PayloadOK2` when the units below the old top are unchanged
(`Grow2`); a new node that T_GEN does not hold is no natural literal and reads no payload. -/
theorem PayloadOK2.of_intern_nonGen {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hp : PayloadOK2 st img.us) (hok : StoreImgOK2 st img) (hv : inGen v = false)
    (hi : st.intern2 v = some (h, st')) (hgr : Grow2 img img') : PayloadOK2 st' img'.us := by
  have hwf := hok.wf2
  have htop := hok.top
  have hold : ∀ j, j < st.top → img'.us.getD j 0 = img.us.getD j 0 :=
    fun j hj => hgr.old j (by omega)
  have hold64 : ∀ j, j + 2 ≤ st.top → u64At img'.us j = u64At img.us j :=
    fun j hj => u64At_congr (fun m hm => hold m (by omega))
  have hfx : genFixed v = false := by
    cases h1 : genFixed v
    · rfl
    · simp [inGen, h1] at hv
  have hvr : genVar v = false := by
    cases h1 : genVar v
    · rfl
    · simp [inGen, h1] at hv
  have hin_fix : ∀ {w : Node}, genFixed w = true → inGen w = true := fun {w} hf => by
    simp [inGen, hf]
  have hin_var : ∀ {w : Node}, genVar w = true → inGen w = true := fun {w} hf => by
    simp [inGen, hf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g w hw hf
    rcases gen_intern2_live hi hw with ⟨-, rfl⟩ | hw0
    · rw [hfx] at hf; cases hf
    · obtain ⟨h1, h3⟩ := hp.fixW2 g w hw0 hf
      have hs := gen_span2 hwf hw0
      have hu := gen_units_of_inGen (hin_fix hf)
      have h2 := gen_two_le_words w
      refine ⟨by rw [hold64 _ (by simp only [Handle] at *; omega)]; exact h1, fun hk => ?_⟩
      have h4 := gen_key3_words hk
      rw [hold64 _ (by simp only [Handle] at *; omega)]
      exact h3 hk
  · intro g w hw hvw
    rcases gen_intern2_live hi hw with ⟨-, rfl⟩ | hw0
    · rw [hvr] at hvw; cases hvw
    · have hk := hp.key2 g w hw0 hvw
      have hs := gen_span2 hwf hw0
      have hu := gen_units_of_inGen (hin_var hvw)
      have hc := gen_chunk_span hvw
      intro j hj
      rw [hold64 _ (by simp only [Handle] at *; omega)]
      exact hk j hj
  · intro g n hw hbig
    rcases gen_intern2_live hi hw with ⟨-, hvn⟩ | hw0
    · subst hvn
      rw [gen_inGen_of_natLit] at hv
      cases hv
    · obtain ⟨h1, h3⟩ := hp.bigLink2 g n hw0 hbig
      have hs := gen_span2 hwf hw0
      have hu := gen_units_of_inGen (gen_inGen_of_natLit n)
      have hw5 : (Node.e (.natLit n)).words = 5 + limbs n := by
        simp only [Node.words]
        have : ¬ n < 2 ^ 64 := by omega
        simp [this]
      rw [hu, hw5] at hs
      rw [hold64 _ (by simp only [Handle] at *; omega), hold64 _ (by simp only [Handle] at *; omega)]
      exact ⟨h1, h3⟩
  · intro g w hw
    rcases gen_intern2_live hi hw with ⟨-, rfl⟩ | hw0
    · rcases w with ((_|_|_|_|_|_|_|_|n|_|_)|_|_|_|_) <;> simp only [NatBitOK]
      rw [gen_inGen_of_natLit] at hv
      cases hv
    · have hs := gen_span2 hwf hw0
      have h2 := Node.units_pos w
      unfold hdrAt
      rw [hold _ (by simp only [Handle] at *; omega)]
      exact hp.natBit2 g w hw0

end ConLecheX86.Prove.Store
