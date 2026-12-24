-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
import ConLecheX86.Prove.F11.G2.Forms

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf

namespace ConLecheX86.Prove.F11.Blk.DecDLive

/-! ## Helpers -/

/-- A list `mapM` that succeeds succeeds at every element. -/
theorem rbl_mapM_isSome_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (l.mapM f).isSome → ∀ x ∈ l, (f x).isSome
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp [ha]
        · exact rbl_mapM_isSome_mem (by simp [hl]) x hx'

/-- A handle that decodes as a name is a node. -/
theorem rbl_liveN_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) : LiveN st h := by
  unfold LiveN
  cases hn : st.nodes[h]? with
  | some _ => rfl
  | none =>
    exfalso
    rw [Store.decodeN] at hd
    simp [Store.viewN?, Store.node?, hn] at hd

/-- A handle that decodes as an expression is an expression node. -/
theorem rbl_liveE_of_decodeE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  unfold LiveE
  cases hv : st.viewE? h with
  | some _ => rfl
  | none =>
    exfalso
    rw [Store.decodeE, hv] at hd
    simp at hd

/-- Under `WF`, an expression node's handle is below `2 ^ 32` (`span`, `top_le`, `cap_le`, `words_pos`). -/
theorem rbl_lt32_of_liveE {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : h < 2 ^ 32 := by
  unfold LiveE Store.viewE? Store.node? at hl
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hl
  | some ent =>
    have h1 := hwf.span h ent hn
    have h2 := hwf.top_le
    have h3 := hwf.cap_le
    have h4 := Node.words_pos ent.node
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h4) (Nat.le_trans h1.2 (Nat.le_trans h2 h3))

/-- `decCV` succeeds only on live common data. -/
theorem rbl_decCV_live {st : Store} {cv : CValH} (h : (st.decCV cv).isSome) : G2.CVLiveN st cv := by
  unfold Store.decCV at h
  cases hn : st.decodeN cv.name with
  | none => simp [hn] at h
  | some n =>
    cases hl : st.decNs cv.lps with
    | none => simp [hn, hl] at h
    | some ls =>
      cases he : st.decodeE cv.type with
      | none => simp [hn, hl, he] at h
      | some e =>
        refine ⟨⟨rbl_liveN_of_decodeN (by simp [hn]), rbl_liveE_of_decodeE (by simp [he])⟩,
          by simp [LiveNm, hn], ?_⟩
        intro x hx
        have hm : (cv.lps.mapM st.decodeN).isSome := by
          unfold Store.decNs at hl
          simp [hl]
        exact rbl_mapM_isSome_mem hm x hx

/-- `decCI` succeeds only where `decCV` of its common data succeeds. -/
theorem rbl_decCI_cv {st : Store} {c : CInfoH} (h : (st.decCI c).isSome) : (st.decCV c.cv).isSome := by
  cases hv : st.decCV c.cv with
  | some _ => rfl
  | none =>
    exfalso
    cases c <;> simp_all [Store.decCI, CInfoH.cv]

/-- `decCI` of a recursor succeeds only where its rules decode. -/
theorem rbl_decCI_rules {st : Store} {v : CValH} {mI rP : Nat} {isK : Bool} {rs : List RecRuleH}
    (h : (st.decCI (.recInfo v mI rP isK rs)).isSome) : (rs.mapM st.decRule).isSome := by
  cases hr : rs.mapM st.decRule with
  | some _ => rfl
  | none =>
    exfalso
    cases hv : st.decCV v with
    | none => simp [Store.decCI, hv] at h
    | some _ => simp [Store.decCI, hv, hr] at h

/-- `decRule` succeeds only where its right-hand side decodes. -/
theorem rbl_decRule_rhs {st : Store} {r : RecRuleH} (h : (st.decRule r).isSome) : (st.decodeE r.rhs).isSome := by
  cases he : st.decodeE r.rhs with
  | some _ => rfl
  | none =>
    exfalso
    unfold Store.decRule at h
    cases hn : st.decodeN r.ctor with
    | none => simp [hn] at h
    | some _ =>
      cases hf : st.decFire r.fire with
      | none => simp [hn, hf] at h
      | some _ => simp [hn, hf, he] at h

/-- The ind arm of `decD` succeeds only where every member's `decCI` succeeds. -/
theorem rbl_decD_ind_mem {st : Store} {b : List CInfoH} {nP : Nat} (h : (st.decD (.indDecl b nP)).isSome) :
    ∀ c ∈ b, (st.decCI c).isSome := by
  have hb : (b.mapM st.decCI).isSome := by
    cases hm : b.mapM st.decCI with
    | some _ => rfl
    | none =>
      exfalso
      simp [Store.decD, hm] at h
  exact rbl_mapM_isSome_mem hb

/-! ## The three facts -/

/-- **Every member of a decoded IND record has live common data.** -/
theorem decD_ind_cv {st : Store} {b : List CInfoH} {nP : Nat} (h : (st.decD (.indDecl b nP)).isSome) :
    ∀ c ∈ b, G2.CVLiveN st c.cv :=
  fun c hc => rbl_decCV_live (rbl_decCI_cv (rbl_decD_ind_mem h c hc))

/-- **Every rule right-hand side of a recursor in a decoded IND record is an expression node.** -/
theorem decD_ind_rhsLive {st : Store} {b : List CInfoH} {nP : Nat} (h : (st.decD (.indDecl b nP)).isSome) :
    ∀ c ∈ b, ∀ v mI rP isK rs, c = .recInfo v mI rP isK rs → ∀ ru ∈ rs, LiveE st ru.rhs := by
  intro c hc v mI rP isK rs hceq ru hru
  subst hceq
  exact rbl_liveE_of_decodeE
    (rbl_decRule_rhs (rbl_mapM_isSome_mem (rbl_decCI_rules (rbl_decD_ind_mem h _ hc)) ru hru))

/-- **Under `WF`, every rule right-hand side of a recursor in a decoded IND record is below `2 ^ 32`.** -/
theorem decD_ind_rhs {st : Store} (hwf : st.WF) {b : List CInfoH} {nP : Nat}
    (h : (st.decD (.indDecl b nP)).isSome) :
    ∀ c ∈ b, ∀ v mI rP isK rs, c = .recInfo v mI rP isK rs → ∀ ru ∈ rs, ru.rhs < 2 ^ 32 :=
  fun c hc v mI rP isK rs hceq ru hru =>
    rbl_lt32_of_liveE hwf (decD_ind_rhsLive h c hc v mI rP isK rs hceq ru hru)

end ConLecheX86.Prove.F11.Blk.DecDLive
