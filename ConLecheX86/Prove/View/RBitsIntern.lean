import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.Prove.F9.PinsC.QRepStep
import ConLecheX86.M4a.PinnedLink
import ConLecheX86.M2.ResOK

open Kraken.X64

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Link.Kept

namespace ConLecheX86.Prove.View

/-! ## The R clause from M2's `Grows` -/

/-- A nonzero name word is a name node's (from `DeclRes`: it decodes to a name). -/
theorem hdn_of_declRes {st : Store} {env : Env} (hd : DeclRes st env) :
    ∀ h, st.declOf h ≠ 0 → ∃ v, st.node? h = some (.n v) := by
  intro h hn
  obtain ⟨N, hN, -⟩ := hd h hn
  obtain ⟨v, hv, -⟩ := decodeN_view hN
  refine ⟨v, ?_⟩
  unfold Store.viewN? at hv
  split at hv
  · rename_i v' hv'
    cases hv
    exact hv'
  · exact nomatch hv

theorem storeStepR_of_grows {st st' : Store} (hwf : st.WF) (hwf' : st'.WF) (g : Grows st st') :
    StoreStepR st st' :=
  fun _ _ env hv hr hd hl =>
    ⟨ConLecheX86.Prove.F9.PinsC.EnvOKV.grow' (hdn_of_declRes hd) hwf hv hwf' g.ext g.decl,
      g.res env hr hd hl⟩

/-- **An intern** (M1's `intern`, the R bit by `resOf`): its R clause. -/
theorem storeStepR_intern {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.intern v = some (h, st')) : StoreStepR st st' :=
  storeStepR_of_grows hwf (intern_spec hwf hk hi).1 (intern_grows hwf hk hi)

section Pre

variable {st : Store} {v : Node} {c : Handle}

private theorem node_pre (hlt : c < st.top) : (addNode st v).node? c = st.node? c := by
  rw [addNode_node?, ite_eq_right (Nat.ne_of_gt hlt)]

theorem isSome_decodeE_pre (hwf : st.WF) (hlt : c < st.top)
    (hd : ((addNode st v).decodeE c).isSome = true) : (st.decodeE c).isSome = true := by
  cases hv : (addNode st v).viewE? c with
  | none => rw [Store.decodeE.eq_def, hv] at hd; exact absurd hd (by simp)
  | some w =>
    have hn := node?_of_viewE hv
    rw [node_pre hlt] at hn
    exact decodeE_isSome_of_view hwf (viewE_of_node hn)

theorem isSome_decodeL_pre (hwf : st.WF) (hlt : c < st.top)
    (hd : ((addNode st v).decodeL c).isSome = true) : (st.decodeL c).isSome = true := by
  cases hv : (addNode st v).viewL? c with
  | none => rw [Store.decodeL.eq_def, hv] at hd; exact absurd hd (by simp)
  | some w =>
    have hn := node?_of_viewL hv
    rw [node_pre hlt] at hn
    exact decodeL_isSome_of_view hwf (viewL_of_node hn)

theorem isSome_decodeLs_pre (hwf : st.WF) (hlt : c < st.top)
    (hd : ((addNode st v).decodeLs c).isSome = true) : (st.decodeLs c).isSome = true := by
  cases hv : (addNode st v).viewLs? c with
  | none => unfold decodeLs at hd; rw [hv] at hd; exact absurd hd (by simp)
  | some w =>
    have hn := node?_of_viewLs hv
    rw [node_pre hlt] at hn
    exact decodeLs_isSome_of_view hwf (viewLs_of_node hn)

theorem isSome_decodeN_pre (hwf : st.WF) (hlt : c < st.top)
    (hd : ((addNode st v).decodeN c).isSome = true) : (st.decodeN c).isSome = true := by
  cases hv : (addNode st v).viewN? c with
  | none => rw [Store.decodeN.eq_def, hv] at hd; exact absurd hd (by simp)
  | some w =>
    have hn := node?_of_viewN hv
    rw [node_pre hlt] at hn
    exact decodeN_isSome_of_view hwf (viewN_of_node hn)

theorem isSome_decodeS_pre (hlt : c < st.top)
    (hd : ((addNode st v).decodeS c).isSome = true) : (st.decodeS c).isSome = true := by
  unfold decodeS viewS? at hd ⊢
  rw [node_pre hlt] at hd
  exact hd

theorem isSome_decodeB_pre (hlt : c < st.top)
    (hd : ((addNode st v).decodeB c).isSome = true) : (st.decodeB c).isSome = true := by
  unfold decodeB viewB? at hd ⊢
  rw [node_pre hlt] at hd
  exact hd

end Pre

theorem kidsOK_of_addNode {st : Store} {v : Node} (hwf : st.WF) (hwf' : (addNode st v).WF) :
    st.KidsOK v := by
  have htop := addNode_node_top st v
  have hd : (addNode st v).Decodes st.top v := hwf'.decodes_node htop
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

/-- **The R clause of one intern**, from the two stores' invariants: found, the store is unchanged;
added, the children are there (`kidsOK_of_addNode`) and `storeStepR_intern` applies. -/
theorem storeStepR_intern' {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hwf' : st'.WF)
    (hi : st.intern v = some (h, st')) : StoreStepR st st' := by
  rcases intern_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact StoreStepR.refl _
  · exact storeStepR_intern hwf (kidsOK_of_addNode hwf hwf') hi

/-! ## The four store facts of a walk made of interns -/

/-- **What a walk made of interns keeps**: the name words, the two literal bits, and the R clause. A walk's own
growth lemma (`GrowsTo`, `Re`) carries `WF` and `Ext`; this is the rest of a `StoreStep`'s store half. -/
def RStep (st st1 : Store) : Prop :=
  st1.decl = st.decl ∧ st1.natRes = st.natRes ∧ st1.strRes = st.strRes ∧ StoreStepR st st1

theorem RStep.refl (st : Store) : RStep st st := ⟨rfl, rfl, rfl, StoreStepR.refl st⟩

theorem RStep.trans {a b c : Store} (hx : Ext a b) (h₁ : RStep a b) (h₂ : RStep b c) : RStep a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    StoreStepR.trans hx h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2 h₂.2.2.2⟩

theorem RStep.intern {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.intern v = some (h, st')) : RStep st st' :=
  have hf := intern_fields hi
  ⟨hf.1, hf.2.1, hf.2.2, storeStepR_intern hwf hk hi⟩

end ConLecheX86.Prove.View
