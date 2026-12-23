import ConLecheX86.Prove.F10.BiInit.Defs
import ConLecheX86.Prove.F10.BiInit.MakerModelPf
import ConLecheX86.Prove.Store.GenAcc
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.StoreTables

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.BiInit

/-! ## FLAG's keep: no view reads word 2 of a name node -/

private theorem getD_set_ne0 {l : List (BitVec 64)} {i j : Nat} {x : BitVec 64} (h : i ≠ j) :
    (l.set i x).getD j 0#64 = l.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- **Word 2 of a name node is read by no field of `PayloadOK`**: the fixed key words are words 1 and 3, a chunk's
key words lie inside its own node, a big literal's are words 1 and 3 of a literal, the F_BIGNAT bit is a header
word; the nodes are apart (`Store.WF`). -/
theorem payloadOK_set_name2 {st : Store} {ws : List (BitVec 64)} {h : Handle} (w : BitVec 64)
    (hp : PayloadOK st ws) (hwf : st.WF) (hn : (st.decodeN h).isSome) :
    PayloadOK st (ws.set (h + 2) w) := by
  obtain ⟨nv, hnv⟩ := bi_node_of_decodeN hn
  have hwh : 3 ≤ (Node.n nv).words := bi_name_words nv
  have key : ∀ (g : Handle) (v : Node), st.node? g = some v → ∀ m : Nat, g ≤ m → m < g + v.words →
      (g = h → m ≠ h + 2) → (ws.set (h + 2) w).getD m 0#64 = ws.getD m 0#64 := by
    intro g v hv m hm1 hm2 hgm
    apply getD_set_ne0
    by_cases hgh : g = h
    · exact fun e => hgm hgh e.symm
    · obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
      obtain ⟨enth, henth, hnode⟩ := node?_eq_some hnv
      have hwh' : 3 ≤ enth.node.words := hnode ▸ hwh
      rcases Nat.lt_or_gt_of_ne hgh with hlt | hlt
      · have h1 := hwf.apart g ent h enth hent henth hlt
        simp only [Handle] at *
        omega
      · have h1 := hwf.apart h enth g ent henth hent hlt
        simp only [Handle] at *
        omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g v hv hf
    obtain ⟨h1, h3⟩ := hp.fixW g v hv hf
    have h2 := gen_two_le_words v
    refine ⟨?_, fun hk => ?_⟩
    · rw [key g v hv (g + 1) (by simp only [Handle] at *; omega) (by simp only [Handle] at *; omega)
        (fun e => by subst e; simp only [Handle] at *; omega)]
      exact h1
    · have h4 := gen_key3_words hk
      rw [key g v hv (g + 3) (by simp only [Handle] at *; omega) (by simp only [Handle] at *; omega)
        (fun e => by subst e; simp only [Handle] at *; omega)]
      exact h3 hk
  · intro g v hv hvr j hj
    have hc := gen_chunk_span hvr
    have hgh : g ≠ h := by
      rintro rfl
      rw [hnv] at hv
      have e := Option.some.inj hv
      subst e
      simp [genVar] at hvr
    rw [key g v hv (g + genOff v + 1 + j) (by simp only [Handle] at *; omega)
      (by simp only [Handle] at *; omega) (fun e => absurd e hgh)]
    exact hp.key g v hv hvr j hj
  · intro g n hv hbig
    have hgh : g ≠ h := by
      rintro rfl
      rw [hnv] at hv
      simp at hv
    have hw5 : (Node.e (.natLit n)).words = 5 + limbs n := by
      simp only [Node.words]
      have : ¬ n < 2 ^ 64 := by omega
      simp [this]
    rw [key g _ hv (g + 1) (by simp only [Handle] at *; omega) (by simp only [Handle] at *; omega)
        (fun e => absurd e hgh),
      key g _ hv (g + 3) (by simp only [Handle] at *; omega) (by simp only [Handle] at *; omega)
        (fun e => absurd e hgh)]
    exact hp.bigLink g n hv hbig
  · intro g v hv
    have h2 := gen_two_le_words v
    rw [key g v hv g (Nat.le_refl _) (by simp only [Handle] at *; omega)
      (fun e => by subst e; simp only [Handle] at *; omega)]
    exact hp.natBit g v hv

variable [XHost]

/-- FLAG keeps `storeT.ok`: the bvar table and T_GEN's image are not in the arena; `PayloadOK` does not read word 2
of a name. -/
theorem storeT_flag {st : Store} {img : StoreImg} {vi : StoreTImg} {h : Handle} {w : BitVec 64}
    (hn : (st.decodeN h).isSome) (hok : StoreImgOK st img)
    (hv : BvarOK st vi.bv ∧ GenOK st vi.gen ∧ PayloadOK st img.ws) :
    BvarOK st vi.bv ∧ GenOK st vi.gen ∧ PayloadOK st (img.ws.set (h + 2) w) :=
  ⟨hv.1, hv.2.1, payloadOK_set_name2 w hv.2.2 hok.wf hn⟩

/-- **The whole state's other tables (`storeT`), with FLAG's keep.** -/
def wholeT : BiTabs where
  V := storeT
  flag := fun hn hok hv => storeT_flag hn hok hv

/-! ## The lift of a maker's own contract to `mkVC storeT` -/

/-- T_GEN's access fact depends only on the table's base and size. -/
theorem genAcc_of_eq {g g' : GenImg} (h : GenAcc g) (hb : g'.base = g.base) (hl : g'.lg = g.lg) : GenAcc g' := by
  unfold GenAcc GenImg.n at *
  rw [hb, hl]
  exact h

/-- The bvar table's access fact depends only on its base. -/
theorem bvarAcc_of_eq {b b' : BvarImg} (h : BvarAcc b) (hb : b'.base = b.base) : BvarAcc b' := by
  unfold BvarAcc at *
  rw [hb]
  exact h

omit [XHost] in
theorem ac_gen_post (A G B E : SepProp) : ((A ∗ G) ∗ (B ∗ E)) = (A ∗ ((B ∗ G) ∗ E)) := by
  rw [sepConj_assoc A G (B ∗ E), sepConj_assoc B G E, sepConj_left_comm G B E]

omit [XHost] in
/-- The bvar maker's frame: T_GEN's cells. -/
theorem ac_pre_bv (A B C D : SepProp) : A ∗ ((B ∗ C) ∗ D) ⊢ (A ∗ B) ∗ (C ∗ D) := by
  rw [sepConj_assoc B C D, sepConj_assoc]
  exact Entails.refl _

omit [XHost] in
/-- A T_GEN maker's frame: the bvar cells. -/
theorem ac_pre_gen (A B C D : SepProp) : A ∗ ((B ∗ C) ∗ D) ⊢ (A ∗ C) ∗ (B ∗ D) := by
  rw [sepConj_assoc B C D, sepConj_left_comm B C D, sepConj_assoc]
  exact Entails.refl _

omit [XHost] in
/-- `st_intern_str`'s frame: the bvar cells (its pre ends with the caller's bytes). -/
theorem ac_pre_ext (A B C D : SepProp) : A ∗ ((B ∗ C) ∗ D) ⊢ ((A ∗ C) ∗ D) ∗ B := by
  rw [sepConj_assoc B C D, sepConj_left_comm B C D, sepConj_comm B D, sepConj_assoc (A ∗ C) D B,
    sepConj_assoc A C (D ∗ B)]
  exact Entails.refl _

omit [XHost] in
/-- `st_mk_llist`'s frame: the bvar cells (its pre is `StoreCells ∗ GenCells ∗ handles`). -/
theorem ac_pre_ll (A B C D : SepProp) : A ∗ ((B ∗ C) ∗ D) ⊢ (A ∗ (C ∗ D)) ∗ B := by
  rw [sepConj_assoc B C D, sepConj_left_comm B C D, sepConj_comm B D, sepConj_assoc A (C ∗ D) B,
    sepConj_assoc C D B]
  exact Entails.refl _

omit [XHost] in
theorem ac_post_ext (P C D : SepProp) : (P ∗ D) ∗ C ⊢ P ∗ (C ∗ D) := by
  rw [sepConj_assoc, sepConj_comm D C]
  exact Entails.refl _

end ConLecheX86.Prove.F10.BiInit
