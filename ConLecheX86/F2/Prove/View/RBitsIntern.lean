import ConLecheX86.F2.Roots.Prove.View.RBitsIntern

open Kraken.X64

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Link.Kept

namespace ConLecheX86.F2.Prove.View

/-! ## `intern2` keeps the three fields -/

theorem intern2_fields {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem internC2_fields {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-! ## The old nodes in the store with one node added at its place -/

section Pre

variable {st : Store} {v : Node} {c : Handle}

private theorem node_pre (hlt : c < placeU st.top v) : (addNode2 st v).node? c = st.node? c := by
  rw [addNode2_node?, ite_eq_right (Nat.ne_of_gt hlt)]

theorem isSome_decodeE_pre (hwf : st.WF) (hlt : c < placeU st.top v)
    (hd : ((addNode2 st v).decodeE c).isSome = true) : (st.decodeE c).isSome = true := by
  cases hv : (addNode2 st v).viewE? c with
  | none => rw [Store.decodeE.eq_def, hv] at hd; exact absurd hd (by simp)
  | some w =>
    have hn := node?_of_viewE hv
    rw [node_pre hlt] at hn
    exact decodeE_isSome_of_view hwf (viewE_of_node hn)

theorem isSome_decodeL_pre (hwf : st.WF) (hlt : c < placeU st.top v)
    (hd : ((addNode2 st v).decodeL c).isSome = true) : (st.decodeL c).isSome = true := by
  cases hv : (addNode2 st v).viewL? c with
  | none => rw [Store.decodeL.eq_def, hv] at hd; exact absurd hd (by simp)
  | some w =>
    have hn := node?_of_viewL hv
    rw [node_pre hlt] at hn
    exact decodeL_isSome_of_view hwf (viewL_of_node hn)

theorem isSome_decodeLs_pre (hwf : st.WF) (hlt : c < placeU st.top v)
    (hd : ((addNode2 st v).decodeLs c).isSome = true) : (st.decodeLs c).isSome = true := by
  cases hv : (addNode2 st v).viewLs? c with
  | none => unfold decodeLs at hd; rw [hv] at hd; exact absurd hd (by simp)
  | some w =>
    have hn := node?_of_viewLs hv
    rw [node_pre hlt] at hn
    exact decodeLs_isSome_of_view hwf (viewLs_of_node hn)

theorem isSome_decodeN_pre (hwf : st.WF) (hlt : c < placeU st.top v)
    (hd : ((addNode2 st v).decodeN c).isSome = true) : (st.decodeN c).isSome = true := by
  cases hv : (addNode2 st v).viewN? c with
  | none => rw [Store.decodeN.eq_def, hv] at hd; exact absurd hd (by simp)
  | some w =>
    have hn := node?_of_viewN hv
    rw [node_pre hlt] at hn
    exact decodeN_isSome_of_view hwf (viewN_of_node hn)

theorem isSome_decodeS_pre (hlt : c < placeU st.top v)
    (hd : ((addNode2 st v).decodeS c).isSome = true) : (st.decodeS c).isSome = true := by
  unfold decodeS viewS? at hd ⊢
  rw [node_pre hlt] at hd
  exact hd

theorem isSome_decodeB_pre (hlt : c < placeU st.top v)
    (hd : ((addNode2 st v).decodeB c).isSome = true) : (st.decodeB c).isSome = true := by
  unfold decodeB viewB? at hd ⊢
  rw [node_pre hlt] at hd
  exact hd

end Pre

theorem kidsOK_of_addNode {st : Store} {v : Node} (hwf : st.WF) (hwf' : (addNode2 st v).WF) :
    st.KidsOK v := by
  have htop : (addNode2 st v).node? (placeU st.top v) = some v := by
    rw [addNode2_node?, ite_eq_left rfl]
  have hd : (addNode2 st v).Decodes (placeU st.top v) v := hwf'.decodes_node htop
  have hlt := decodes_kids_lt htop hd
  rcases v with (w|w|us|w|x|x)
  · simp only [Decodes] at hd
    rw [Store.decodeE.eq_def, viewE_of_node htop] at hd
    cases w <;>
      simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hlt <;>
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, opt3_isSome, below_isSome,
        Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [KidsOK] <;>
      (first
        | trivial
        | exact isSome_decodeE_pre hwf hlt hd.2
        | exact isSome_decodeL_pre hwf hlt hd.2
        | exact isSome_decodeS_pre hlt hd.2
        | exact ⟨isSome_decodeE_pre hwf hlt.1 hd.2.2.1, isSome_decodeE_pre hwf hlt.2 hd.2.2.2⟩
        | exact ⟨isSome_decodeN_pre hwf hlt.1 hd.1.2, isSome_decodeLs_pre hwf hlt.2 hd.2.2⟩
        | exact ⟨isSome_decodeE_pre hwf hlt.1 hd.2.2.2.1.1, isSome_decodeE_pre hwf hlt.2.1 hd.2.2.2.1.2,
            isSome_decodeE_pre hwf hlt.2.2 hd.2.2.2.2⟩
        | exact ⟨isSome_decodeN_pre hwf hlt.1 hd.2.1.2, isSome_decodeE_pre hwf hlt.2 hd.2.2⟩
        | (split at hd
           · rename_i hw
             simp only [below_isSome, Option.isSome_map, Bool.and_eq_true, decide_eq_true_eq] at hd
             rw [if_pos hw]; exact isSome_decodeS_pre hd.1 hd.2
           · rename_i hw
             simp only [below_isSome, Option.isSome_map, Bool.and_eq_true, decide_eq_true_eq] at hd
             rw [if_neg hw]; exact isSome_decodeB_pre hd.1 hd.2))
  · simp only [Decodes] at hd
    rw [Store.decodeL.eq_def, viewL_of_node htop] at hd
    cases w <;>
      simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hlt <;>
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, below_isSome,
        Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [KidsOK] <;>
      (first
        | trivial
        | exact isSome_decodeL_pre hwf hlt hd.2
        | exact isSome_decodeN_pre hwf hlt hd.2
        | exact ⟨isSome_decodeL_pre hwf hlt.1 hd.2.2.1, isSome_decodeL_pre hwf hlt.2 hd.2.2.2⟩)
  · simp only [Decodes] at hd
    unfold decodeLs at hd
    rw [viewLs_of_node htop] at hd
    simp only [isSome_ite_none, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      decodeLList_isSome] at hd
    intro u hu
    exact isSome_decodeL_pre hwf (hlt u hu) (hd.2 u hu)
  · simp only [Decodes] at hd
    rw [Store.decodeN.eq_def, viewN_of_node htop] at hd
    cases w <;>
      simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hlt <;>
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, below_isSome,
        Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [KidsOK] <;>
      (first
        | trivial
        | exact isSome_decodeN_pre hwf hlt hd.2
        | exact ⟨isSome_decodeN_pre hwf hlt.1 hd.2.1, isSome_decodeS_pre hlt.2 hd.2.2.2⟩)
  · trivial
  · trivial

/-! ## The R clause of one intern, from the two stores' invariants -/

theorem storeStepR_intern' {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hwf' : st'.WF)
    (hi : st.intern2 v = some (h, st')) : ConLecheX86.Prove.View.StoreStepR st st' := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact ConLecheX86.Prove.View.StoreStepR.refl _
  · exact ConLecheX86.F2.Prove.View.storeStepR_intern hwf (kidsOK_of_addNode hwf hwf') hi

/-- **The R clause of one `internC2`**, from the two stores' invariants: a found fixed-kind node keeps the store; a
found chunk-kind node moves at most the top (`hitSt`: its `Grows` keeps every R bit, `ResOK.of_bits`); a missing node
is `intern2`'s (`storeStepR_intern'`). -/
theorem storeStepR_internC2' {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hwf' : st'.WF)
    (hi : st.internC2 v = some (h, st')) : ConLecheX86.Prove.View.StoreStepR st st' := by
  cases hm : st.index[v]? with
  | none =>
    rw [internC2_miss hm] at hi
    exact storeStepR_intern' hwf hwf' hi
  | some g =>
    rcases internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨hm', -⟩
    · exact ConLecheX86.Prove.View.StoreStepR.refl _
    · exact ConLecheX86.Prove.View.storeStepR_of_grows hwf hwf'
        ⟨hitSt_ext _ _, rfl, rfl, rfl, fun _ hR _ _ => ResOK.of_bits hR (hitSt_ext _ _) (fun _ hg => hg)⟩
    · rw [hm] at hm'; cases hm'

/-! ## The four store facts of a walk made of interns -/

end ConLecheX86.F2.Prove.View

/-! Axiom prints. -/
