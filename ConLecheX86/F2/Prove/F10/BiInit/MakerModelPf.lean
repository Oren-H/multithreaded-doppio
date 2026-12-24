import ConLecheX86.Prove.F10.BiInit.MakerModelPf
import ConLecheX86.F2.Roots.Prove.F10.BiInit.MakerModelPf
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.Store.GenKeep
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.BehindKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.BiInit (bi_name_words bi_node_of_decodeN bi_flagT_fresh bi_flagT_lt frel_names_pf)

namespace ConLecheX86.F2.Prove.F10.BiInit

/-- `omega` after unfolding `Handle` (omega reads `Nat` facts only). -/
local macro "bomega" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-! ## Helpers -/

/-- A name node takes at least six units. -/
theorem bi_name_units (nv : NodeN) : 6 ≤ (Node.n nv).units := by
  have h := bi_name_words nv
  unfold Node.units
  simp only [Node.small, Bool.false_eq_true, ite_false]
  omega

/-- A 64-bit word of the unit list is 0 iff both its units are. -/
theorem u64At_eq_zero {us : List (BitVec 32)} {j : Nat} (h : u64At us j = 0) :
    us.getD j 0 = 0 ∧ us.getD (j + 1) 0 = 0 := by
  have h0 := WordsU.u64At_lo us j
  have h1 := WordsU.u64At_hi us j
  rw [h] at h0 h1
  exact ⟨h0.symm, h1.symm⟩

/-- **The nodes after a maker**: every node of `st'` is a node of `st`, or the new node `v` at `h`, at or above the
old top. -/
def NewAt (st st' : Store) (v : Node) (h : Handle) : Prop :=
  ∀ n ent, st'.nodes[n]? = some ent → st.nodes[n]? = some ent ∨ (n = h ∧ ent.node = v ∧ st.top ≤ h)

theorem newAt_of_intern2 {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    NewAt st st' v h := by
  intro n ent hn
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact Or.inl hn
  · rw [addNode2_nodes] at hn
    split at hn
    · rename_i hp
      refine Or.inr ⟨hp.symm, ?_, top_le_place st.top v⟩
      rw [← Option.some.inj hn]
    · exact Or.inl hn

theorem newAt_of_internC2 {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    NewAt st st' v h := by
  intro n ent hn
  rcases Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact Or.inl hn
  · exact Or.inl hn
  · rw [addNode2_nodes] at hn
    split at hn
    · rename_i hp
      refine Or.inr ⟨hp.symm, ?_, top_le_place st.top v⟩
      rw [← Option.some.inj hn]
    · exact Or.inl hn

/-! ## The facts -/

/-- **`NameW2` after a maker** (any step whose new nodes are `NewAt`). -/
theorem w2_intern_pf {st st' : Store} {v : Node} {h : Handle} {img img' : StoreImg2} {fl : List (Handle × Nat)}
    (hN : NewAt st st' v h) (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    (hf : (∃ nv, v = .n nv) → Fresh02 img img' h 2) (hw2 : NameW2 st img.us (flagT fl))
    (hfl : ∀ p ∈ fl, (st.decodeN p.1).isSome) : NameW2 st' img'.us (flagT fl) := by
  have hwf := hok.wf
  intro n hn'
  obtain ⟨nv, hnv⟩ := bi_node_of_decodeN hn'
  obtain ⟨ent', hent', hnode'⟩ := node?_eq_some hnv
  rcases hN n ent' hent' with hold | ⟨rfl, hv, htop⟩
  · have hdn : (st.decodeN n).isSome := by
      have := hwf.decodes n ent' hold
      rw [hnode'] at this
      exact this
    have hsp := (hok.wf2.span n ent' hold).2
    have hu : 6 ≤ ent'.node.units := by rw [hnode']; exact bi_name_units nv
    have h4 : n + 4 < img.top := by rw [hok.top]; bomega
    have h5 : n + 5 < img.top := by rw [hok.top]; bomega
    rw [hg.old _ h4, hg.old _ h5]
    exact hw2 n hdn
  · have h0 := hf ⟨nv, by rw [← hv, hnode']⟩ (by rw [hok.top]; exact htop)
    obtain ⟨z4, z5⟩ := u64At_eq_zero h0
    have hflag : flagT fl n = 0 := by
      apply bi_flagT_fresh
      intro p hp
      have hs := ConLecheX86.Link.isSome_nodes_of_decodeN (hfl p hp)
      obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hs
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (hwf.lt_top he) htop)
    refine ⟨z4, ?_⟩
    rw [hflag]
    exact z5

/-- **A write of unit `h + 4` or `h + 5` of a live name node keeps `StoreImgOK2`.** -/
theorem stoimg_set2_pf {st : Store} {img : StoreImg2} {h : Handle} {j : Nat} (w : BitVec 32)
    (hj : j = h + 4 ∨ j = h + 5) (hok : StoreImgOK2 st img) (hn : (st.decodeN h).isSome) :
    StoreImgOK2 st { img with us := img.us.set j w } := by
  obtain ⟨nv, hnv⟩ := bi_node_of_decodeN hn
  obtain ⟨enth, henth, hnode⟩ := node?_eq_some hnv
  have hwf2 := hok.wf2
  have hsph := (hwf2.span h enth henth).1
  have huh : 6 ≤ enth.node.units := by rw [hnode]; exact bi_name_units nv
  have hoff : ∀ (g : Handle) (eg : Entry), st.nodes[g]? = some eg → (img.us.set j w).getD g 0 = img.us.getD g 0 := by
    intro g eg hg
    refine getD_set_ne2 ?_
    intro hjg
    rcases Nat.lt_or_ge h g with hlt | hge
    · have := hwf2.apart h enth g eg henth hg hlt
      bomega
    · bomega
  refine ⟨hwf2, ⟨?_, ?_, ?_, ?_, fun g eg hg => fvr_frame hwf2.toWF hoff hg (hok.arena.fvr g eg hg)⟩,
    hok.top, hok.limit, hok.tapp, hok.tlam, hok.tpi, hok.behind.write_in hwf2 (List.length_set ..)
      ⟨h, enth, henth, by bomega, by bomega⟩ (fun m hm => getD_set_ne2 (Ne.symm hm)), hok.floor, hok.tie⟩
  · show (img.us.set j w).length = st.cap
    rw [List.length_set]; exact hok.arena.len
  · show (img.us.set j w).getD 0 0 = 0
    rw [getD_set_ne2 (by bomega)]; exact hok.arena.unit0
  · show (img.us.set j w).getD 1 0 = 0
    rw [getD_set_ne2 (by bomega)]; exact hok.arena.unit1
  · intro g ent hent
    show HdrOK (hdrAt (img.us.set j w) g) ent.node ent.hdr (st.resBit g) ∧ FieldsOK2 (img.us.set j w) g ent.node
    obtain ⟨hH, hF⟩ := hok.arena.node g ent hent
    by_cases hgh : g = h
    · subst hgh
      have he : ent = enth := by rw [hent] at henth; exact Option.some.inj henth
      subst he
      refine ⟨?_, ?_⟩
      · unfold hdrAt at hH ⊢
        rw [getD_set_ne2 (by bomega)]; exact hH
      · rw [hnode] at hF ⊢; exact bi_fieldsN_set2 w hj hF
    · have hap : g + ent.node.units ≤ h ∨ h + enth.node.units ≤ g := by
        rcases Nat.lt_or_gt_of_ne hgh with hlt | hlt
        · exact Or.inl (hwf2.apart g ent h enth hent henth hlt)
        · exact Or.inr (hwf2.apart h enth g ent henth hent hlt)
      refine ⟨?_, ?_⟩
      · unfold hdrAt at hH ⊢
        have hgu : 1 ≤ ent.node.units := by unfold Node.units; split <;> (have := two_le_words ent.node; omega)
        rw [getD_set_ne2 (by bomega)]; exact hH
      · exact bi_fieldsOK_range (fun m hm1 hm2 => getD_set_ne2 (by bomega)) hF

/-- **`NameW2` after FLAG's byte store** into unit `h + 5` of a live name node (byte 0: the flag). -/
theorem w2_flag_pf {st : Store} {us : List (BitVec 32)} {fl : List (Handle × Nat)} {h b : Nat}
    (hwf : st.WF2) (hw2 : NameW2 st us (flagT fl)) (hn : (st.decodeN h).isSome) (hlen : h + 5 < us.length)
    (hb : b < 256) (hfl : ∀ p ∈ fl, p.2 < 256) :
    NameW2 st (us.set (h + 5) (putU (us.getD (h + 5) 0#32) 0 .W8 (BitVec.ofNat 8 b)))
      (flagT ((h, b) :: fl)) := by
  intro g hg
  by_cases hgh : g = h
  · subst hgh
    have hft : flagT ((g, b) :: fl) g = b := by simp [flagT]
    rw [hft, getD_set_ne2 (i := g + 5) (j := g + 4) (by omega), getD_set_self2 hlen]
    refine ⟨(hw2 g hn).1, ?_⟩
    have h5 := (hw2 g hn).2
    have hlt := bi_flagT_lt hfl g
    apply BitVec.eq_of_toNat_eq
    rw [toNat_putU _ 0 .W8 _ (by decide), show (0#32) = (0 : BitVec 32) from rfl, h5]
    have hv : (BitVec.ofNat 32 (flagT fl g)).toNat = flagT fl g := by
      rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
    have hb8 : (BitVec.ofNat 8 b).toNat = b := by
      rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
    have hbn : (BitVec.ofNat 32 b).toNat = b := by
      rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
    rw [hv, hbn]
    simp only [Width.bytes]
    rw [hb8]
    omega
  · have hft : flagT ((h, b) :: fl) g = flagT fl g := by
      simp [flagT, Ne.symm hgh]
    rw [hft]
    obtain ⟨nvg, hnvg⟩ := bi_node_of_decodeN hg
    obtain ⟨nvh, hnvh⟩ := bi_node_of_decodeN hn
    refine ⟨?_, ?_⟩
    · rw [getD_set_ne2 ?_]
      · exact (hw2 g hg).1
      ·
        have hu1 : 4 < (Node.n nvg).units := Nat.lt_of_lt_of_le (by decide) (bi_name_units nvg)
        have hu2 : 5 < (Node.n nvh).units := Nat.lt_of_lt_of_le (by decide) (bi_name_units nvh)
        exact (gen_inside_ne2 hwf hnvg hnvh hgh hu1 hu2).symm
    · have hne : h + 5 ≠ g + 5 := fun e => hgh (by bomega)
      rw [getD_set_ne2 hne]
      exact (hw2 g hg).2

end ConLecheX86.F2.Prove.F10.BiInit
