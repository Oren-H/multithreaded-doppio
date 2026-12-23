import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Env.FindLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Env

open ConLecheX86.Prove.Env

/-! ## Bounds at `Nat` (a `Handle`-typed `<` is invisible to `omega`) -/

theorem name_word_lt_nat {st : Store} {img : StoreImg2} {n : Nat} {v : NodeN} (hok : StoreImgOK2 st img)
    (hn : st.node? n = some (.n v)) : n + 5 < img.us.length := name_word_lt hok hn

theorem name_pos_nat {st : Store} {img : StoreImg2} {n : Nat} {v : NodeN} (hok : StoreImgOK2 st img)
    (hn : st.node? n = some (.n v)) : 0 < n := by
  unfold Store.node? at hn
  cases hent : st.nodes[n]? with
  | none => rw [hent] at hn; simp at hn
  | some ent => exact (hok.wf.span n ent hent).1

theorem ws_cap_nat {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) : img.us.length ≤ 2 ^ 32 := by
  rw [hok.arena.len]; exact hok.wf2.cap_le

theorem name_lt32_nat {st : Store} {img : StoreImg2} {n : Nat} {v : NodeN} (hok : StoreImgOK2 st img)
    (hn : st.node? n = some (.n v)) : n < 2 ^ 32 := by
  have := name_word_lt_nat hok hn; have := ws_cap_nat hok; omega

theorem name_ne_zero_nat {st : Store} {img : StoreImg2} {n : Nat} {v : NodeN} (hok : StoreImgOK2 st img)
    (hn : st.node? n = some (.n v)) : n ≠ 0 := Nat.pos_iff_ne_zero.mp (name_pos_nat hok hn)

/-! ## The name-word load at 32 bits -/

/-- The name word is the value of unit `n + 4`. -/
theorem nw_toNat (us : List (BitVec 32)) (n : Nat) : nw us n = (us.getD (n + 4) 0#32).toNat :=
  fld_u64At_loU us (n + 4)

theorem u32_ne_zero {u : BitVec 32} (h : (u == 0#32) = false) : u.toNat ≠ 0 := by
  intro h0
  have : u = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
  rw [this] at h; exact absurd h (by decide)

theorem u32_eq_zero {u : BitVec 32} (h : u = 0#32) : u.toNat = 0 := by rw [h]; rfl

theorem sw64_u32_zero {u : BitVec 32} (h : u = 0#32) : BitVec.setWidth 64 u = 0#64 := by rw [h]; rfl

/-- The prefix CREC's address: `leaq (%rdx,%rax,8), %rax` with `rax` the zero-extended unit. -/
theorem sw64_u32_mul8 (u : BitVec 32) : BitVec.setWidth 64 u * 8#64 = BitVec.ofNat 64 (8 * u.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth]
  have := u.isLt
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## The three paths -/

section Paths

variable {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {n : Handle} {v : NodeN}

/-- An overlay constant's name is its entry's name. -/
theorem ovl_name (hr : EnvRep st V img e) {j : Nat} {c : CInfoH} (hc : V.ovl.reverse[j]? = some c) :
    c.cv.name = entName e j := (hr.ovl j c hc).2.1.symm

theorem ovl_idx_lt (hr : EnvRep st V img e) {j : Nat} {c : CInfoH} (hc : V.ovl.reverse[j]? = some c) : j < e.n := by
  have := (List.getElem?_eq_some_iff.mp hc).1
  rw [List.length_reverse, hr.ovl_len] at this
  exact this

/-- With the name word 0, the table has no constant of the name. -/
theorem findH_none (hr : EnvRep st V img e) (hn : st.node? n = some (.n v)) (hw : nw img.us n = 0) :
    V.base.findH st n = none := by
  have h0 : st.declOf n = 0 := ((hr.word n v hn).1).mpr hw
  unfold EnvT.findH; rw [h0]

/-- **Path (P)**: a nonzero name word `w`: the found constant is the prefix one, its CREC at word `w` of ENV. -/
theorem findV_P (hr : EnvRep st V img e) (hn : st.node? n = some (.n v)) (hw : nw img.us n ≠ 0) :
    ∃ c, V.findV st n = some c ∧ CRecOK e.ews e.et (nw img.us n) c := by
  obtain ⟨hiff, hk⟩ := hr.word n v hn
  have hd : st.declOf n ≠ 0 := fun h => hw (hiff.mp h)
  obtain ⟨k, hk1⟩ : ∃ k, st.declOf n = k + 1 := ⟨st.declOf n - 1, by omega⟩
  have hoff := hk k hk1
  have hklt : k < V.base.consts.size := by
    have := (List.getElem?_eq_some_iff.mp hoff).1
    rw [hr.off_len] at this; exact this
  obtain ⟨c, hc⟩ : ∃ c, V.base.consts[k]? = some c := ⟨_, Array.getElem?_eq_getElem hklt⟩
  have hovl : V.ovl.find? (fun c => c.cv.name == n) = none := by
    apply find?_none_of_rev
    intro j c' hc'
    have hjn := ovl_idx_lt hr hc'
    have hname := ovl_name hr hc'
    have hfr := (hr.fresh j hjn).2.1
    simp only [beq_eq_false_iff_ne]
    intro he
    rw [hname] at he
    rw [he] at hfr
    exact hw hfr
  refine ⟨c, ?_, hr.crec k c _ hc hoff⟩
  unfold EnvV.findV
  rw [hovl]
  unfold EnvT.findH
  rw [hk1]
  exact hc

/-- **Path (Z)**: the name word 0 and no overlay entry: none. -/
theorem findV_Z (hr : EnvRep st V img e) (hn : st.node? n = some (.n v)) (hw : nw img.us n = 0) (hN : e.n = 0) :
    V.findV st n = none := by
  have hl : V.ovl = [] := List.eq_nil_of_length_eq_zero (hr.ovl_len.trans hN)
  unfold EnvV.findV
  rw [hl]
  exact findH_none hr hn hw

/-- The probe facts of the image in the form LP takes. -/
theorem lp_map (hr : EnvRep st V img e) {nm d : Nat} (hnm : nm ≠ 0) (hv : Visited e.mws nm d) (hs : Stop e.mws nm d) :
    Answer e e.n nm (e.mws.getD (chain nm d) 0) := by
  rw [hr.map] at hv hs ⊢
  exact lp (fun j hj => (hr.probe j hj).2.1) (fun j hj => (hr.fresh j hj).1) e.n (Nat.le_refl _) nm d hnm hv hs

/-- **Path (O), the probe stops at an empty slot**: none. -/
theorem findV_O_none (hr : EnvRep st V img e) (hn : st.node? n = some (.n v)) (hw : nw img.us n = 0) (hn0 : n ≠ 0)
    {d : Nat} (hv : Visited e.mws n d) (hz : e.mws.getD (chain n d) 0 = 0#64) : V.findV st n = none := by
  have ha := lp_map hr hn0 hv (Or.inl hz)
  rw [hz] at ha
  have hall : ∀ i, i < e.n → entName e i ≠ n := by
    rcases ha with ⟨-, hall⟩ | ⟨i, -, hni, -, hv0⟩
    · exact hall
    · exfalso
      have hn32 : n < 2 ^ 32 := hni ▸ entName_lt e i
      exact pack_ne_zero hn32 (entOff_lt e i) hn0 hv0.symm
  have hovl : V.ovl.find? (fun c => c.cv.name == n) = none := by
    apply find?_none_of_rev
    intro j c hc
    simp only [beq_eq_false_iff_ne]
    rw [ovl_name hr hc]
    exact hall j (ovl_idx_lt hr hc)
  unfold EnvV.findV
  rw [hovl]
  exact findH_none hr hn hw

theorem findV_O_hit (hr : EnvRep st V img e) (hn0 : n ≠ 0)
    {d : Nat} (hv : Visited e.mws n d) (hl : fld (e.mws.getD (chain n d) 0) 0 32 = n) :
    ∃ c o, V.findV st n = some c ∧ e.mws.getD (chain n d) 0 = pack n o ∧ o < 2 ^ 32 ∧ CRecOK e.rws e.rt o c := by
  have ha := lp_map hr hn0 hv (Or.inr hl)
  rcases ha with ⟨hz, -⟩ | ⟨i, hi, hni, hgt, hvi⟩
  · exfalso; rw [hz, fld_zero] at hl; exact hn0 hl.symm
  · have hilt : i < V.ovl.reverse.length := by rw [List.length_reverse, hr.ovl_len]; exact hi
    refine ⟨V.ovl.reverse[i], entOff e i, ?_, hvi, entOff_lt e i, hr.ovl i _ (List.getElem?_eq_getElem hilt)⟩
    have hovl : V.ovl.find? (fun c => c.cv.name == n) = some V.ovl.reverse[i] := by
      apply find?_some_of_rev V.ovl _ i _ (List.getElem?_eq_getElem hilt)
      · simp only [beq_iff_eq]
        rw [ovl_name hr (List.getElem?_eq_getElem hilt)]; exact hni
      · intro i' c' hii' hc'
        simp only [beq_eq_false_iff_ne]
        rw [ovl_name hr hc']
        exact hgt i' hii' (ovl_idx_lt hr hc')
    unfold EnvV.findV
    rw [hovl]

end Paths

end ConLecheX86.F2.Prove.Env
