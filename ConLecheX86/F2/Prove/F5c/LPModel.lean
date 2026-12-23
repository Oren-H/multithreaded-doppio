import ConLecheX86.Prove.F5c.LPModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Link2WF2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Roots.R02Intern

open Kraken.X64

namespace ConLecheX86.F2.Prove.F5c

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (LvOK isSomeL_ext lvOK_ext lp_lookup_dec lp_hasLP_ext lp_ls_kids)

/-! ## The level walks -/

theorem lp_substLW_grows_aux {ks us : List Handle} :
    ∀ (U : Level) (h : Handle) (st : Store) (r : Handle) (st1 : Store), st.WF2 → LvOK ks us st = true →
      st.decodeL h = some U → substLWF2 st ks us h = some (r, st1) →
      st1.WF2 ∧ Ext st st1 ∧ (st1.decodeL r).isSome := by
  intro U
  induction U with
  | zero =>
    intro h st r st1 hwf _ hd hrun
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · cases hrun; exact ⟨hwf, Ext.refl _, by rw [hd]; rfl⟩
    · have hv := decodeL_inv hd
      simp only at hv
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨hwf, Ext.refl _, by rw [hd]; rfl⟩
  | succ U' ih =>
    intro h st r st1 hwf hl hd hrun
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · cases hrun; exact ⟨hwf, Ext.refl _, by rw [hd]; rfl⟩
    · obtain ⟨a, hv, hlt, ha⟩ := decodeL_inv hd
      simp only [hv, dite_eq_left hlt] at hrun
      split at hrun
      · cases hrun
      · rename_i a' st₁ hr₁
        obtain ⟨hwf₁, hx₁, ha'⟩ := ih a st a' st₁ hwf hl ha hr₁
        obtain ⟨A', hA'⟩ := Option.isSome_iff_exists.mp ha'
        obtain ⟨hwf₂, hx₂, hd₂⟩ := mkLSucc2_spec_WF2 hwf₁ hA' hrun
        exact ⟨hwf₂, hx₁.trans hx₂, by rw [hd₂]; rfl⟩
  | max U₁ U₂ ih₁ ih₂ =>
    intro h st r st1 hwf hl hd hrun
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · cases hrun; exact ⟨hwf, Ext.refl _, by rw [hd]; rfl⟩
    · obtain ⟨a, b, hv, hla, hlb, ha, hb⟩ := decodeL_inv hd
      simp only [hv, dite_eq_left hla, dite_eq_left hlb] at hrun
      split at hrun
      · cases hrun
      · rename_i a' st₁ hr₁
        obtain ⟨hwf₁, hx₁, ha'⟩ := ih₁ a st a' st₁ hwf hl ha hr₁
        split at hrun
        · cases hrun
        · rename_i b' st₂ hr₂
          obtain ⟨hwf₂, hx₂, hb'⟩ := ih₂ b st₁ b' st₂ hwf₁ (lvOK_ext hx₁ hl) (decodeL_ext hx₁ hb) hr₂
          obtain ⟨A', hA'⟩ := Option.isSome_iff_exists.mp ha'
          obtain ⟨B', hB'⟩ := Option.isSome_iff_exists.mp hb'
          obtain ⟨hwf₃, hx₃, hd₃⟩ := mkLMax2_spec_WF2 hwf₂ (decodeL_ext hx₂ hA') hB' hrun
          exact ⟨hwf₃, (hx₁.trans hx₂).trans hx₃, by rw [hd₃]; rfl⟩
  | imax U₁ U₂ ih₁ ih₂ =>
    intro h st r st1 hwf hl hd hrun
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · cases hrun; exact ⟨hwf, Ext.refl _, by rw [hd]; rfl⟩
    · obtain ⟨a, b, hv, hla, hlb, ha, hb⟩ := decodeL_inv hd
      simp only [hv, dite_eq_left hla, dite_eq_left hlb] at hrun
      split at hrun
      · cases hrun
      · rename_i a' st₁ hr₁
        obtain ⟨hwf₁, hx₁, ha'⟩ := ih₁ a st a' st₁ hwf hl ha hr₁
        split at hrun
        · cases hrun
        · rename_i b' st₂ hr₂
          obtain ⟨hwf₂, hx₂, hb'⟩ := ih₂ b st₁ b' st₂ hwf₁ (lvOK_ext hx₁ hl) (decodeL_ext hx₁ hb) hr₂
          obtain ⟨A', hA'⟩ := Option.isSome_iff_exists.mp ha'
          obtain ⟨B', hB'⟩ := Option.isSome_iff_exists.mp hb'
          obtain ⟨hwf₃, hx₃, hd₃⟩ := mkLIMax2_spec_WF2 hwf₂ (decodeL_ext hx₂ hA') hB' hrun
          exact ⟨hwf₃, (hx₁.trans hx₂).trans hx₃, by rw [hd₃]; rfl⟩
  | param N =>
    intro h st r st1 hwf hl hd hrun
    rw [substLWF2.eq_def] at hrun
    split at hrun
    · cases hrun; exact ⟨hwf, Ext.refl _, by rw [hd]; rfl⟩
    · obtain ⟨nh, hv, -, -⟩ := decodeL_inv hd
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨hwf, Ext.refl _, ?_⟩
      cases hk : lpLookupS ks us nh with
      | none => simp only [Option.getD_none]; rw [hd]; rfl
      | some u => simp only [Option.getD_some]; exact lp_lookup_dec hl hk

/-- `Level.subst` on handles keeps `WF`, grows the store, and its result decodes. -/
theorem substLW_grows {ks us : List Handle} :
    ∀ (h : Handle) (st : Store) (r : Handle) (st1 : Store), st.WF2 → LvOK ks us st = true →
      (st.decodeL h).isSome → substLWF2 st ks us h = some (r, st1) →
      st1.WF2 ∧ Ext st st1 ∧ (st1.decodeL r).isSome := by
  intro h st r st1 hwf hl hd hrun
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hd
  exact lp_substLW_grows_aux U h st r st1 hwf hl hU hrun

theorem lp_substLW_rewalk_aux {ks us : List Handle} :
    ∀ (U : Level) (h : Handle) (st : Store) (r : Handle) (st1 : Store), st.WF2 → LvOK ks us st = true →
      st.decodeL h = some U → substLWF2 st ks us h = some (r, st1) →
      ∀ st2 : Store, Ext st1 st2 → st2.WF2 → substLWF2 st2 ks us h = some (r, st2) := by
  intro U
  induction U with
  | zero =>
    intro h st r st1 hwf hl hd hrun st2 hx2 hwf2
    have hv := decodeL_inv hd
    simp only at hv
    have hx02 : Ext st st2 := (lp_substLW_grows_aux .zero h st r st1 hwf hl hd hrun).2.1.trans hx2
    rw [substLWF2.eq_def] at hrun ⊢
    rw [lp_hasLP_ext hx02 (node?_of_viewL hv)]
    split at hrun
    · rename_i hcut; cases hrun; rw [ite_eq_left hcut]
    · rename_i hcut
      rw [ite_eq_right hcut, hx02.viewL? hv]
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rfl
  | succ U' ih =>
    intro h st r st1 hwf hl hd hrun st2 hx2 hwf2
    obtain ⟨a, hv, hlt, ha⟩ := decodeL_inv hd
    have hx02 : Ext st st2 := (lp_substLW_grows_aux (.succ U') h st r st1 hwf hl hd hrun).2.1.trans hx2
    rw [substLWF2.eq_def] at hrun ⊢
    rw [lp_hasLP_ext hx02 (node?_of_viewL hv)]
    split at hrun
    · rename_i hcut; cases hrun; rw [ite_eq_left hcut]
    · rename_i hcut
      rw [ite_eq_right hcut, hx02.viewL? hv]
      simp only [hv, dite_eq_left hlt] at hrun ⊢
      split at hrun
      · cases hrun
      · rename_i a' st₁ hr₁
        have g1 := lp_substLW_grows_aux U' a st a' st₁ hwf hl ha hr₁
        have x2 := ConLecheX86.F2.Prove.F5c.lp_intern_ext g1.1.toWF hrun
        rw [ih a st a' st₁ hwf hl ha hr₁ st2 (x2.trans hx2) hwf2]
        exact ConLecheX86.F2.Prove.F5c.lp_intern_found hwf2.toWF hx2 (ConLecheX86.F2.Prove.F5c.lp_intern_node g1.1.toWF hrun)
  | max U₁ U₂ ih₁ ih₂ =>
    intro h st r st1 hwf hl hd hrun st2 hx2 hwf2
    obtain ⟨a, b, hv, hla, hlb, ha, hb⟩ := decodeL_inv hd
    have hx02 : Ext st st2 := (lp_substLW_grows_aux (.max U₁ U₂) h st r st1 hwf hl hd hrun).2.1.trans hx2
    rw [substLWF2.eq_def] at hrun ⊢
    rw [lp_hasLP_ext hx02 (node?_of_viewL hv)]
    split at hrun
    · rename_i hcut; cases hrun; rw [ite_eq_left hcut]
    · rename_i hcut
      rw [ite_eq_right hcut, hx02.viewL? hv]
      simp only [hv, dite_eq_left hla, dite_eq_left hlb] at hrun ⊢
      split at hrun
      · cases hrun
      · rename_i a' st₁ hr₁
        have g1 := lp_substLW_grows_aux U₁ a st a' st₁ hwf hl ha hr₁
        split at hrun
        · cases hrun
        · rename_i b' st₂ hr₂
          have hl1 := lvOK_ext g1.2.1 hl
          have hb1 := decodeL_ext g1.2.1 hb
          have g2 := lp_substLW_grows_aux U₂ b st₁ b' st₂ g1.1 hl1 hb1 hr₂
          have x3 := ConLecheX86.F2.Prove.F5c.lp_intern_ext g2.1.toWF hrun
          rw [ih₁ a st a' st₁ hwf hl ha hr₁ st2 ((g2.2.1.trans x3).trans hx2) hwf2]
          simp only
          rw [ih₂ b st₁ b' st₂ g1.1 hl1 hb1 hr₂ st2 (x3.trans hx2) hwf2]
          exact ConLecheX86.F2.Prove.F5c.lp_intern_found hwf2.toWF hx2 (ConLecheX86.F2.Prove.F5c.lp_intern_node g2.1.toWF hrun)
  | imax U₁ U₂ ih₁ ih₂ =>
    intro h st r st1 hwf hl hd hrun st2 hx2 hwf2
    obtain ⟨a, b, hv, hla, hlb, ha, hb⟩ := decodeL_inv hd
    have hx02 : Ext st st2 := (lp_substLW_grows_aux (.imax U₁ U₂) h st r st1 hwf hl hd hrun).2.1.trans hx2
    rw [substLWF2.eq_def] at hrun ⊢
    rw [lp_hasLP_ext hx02 (node?_of_viewL hv)]
    split at hrun
    · rename_i hcut; cases hrun; rw [ite_eq_left hcut]
    · rename_i hcut
      rw [ite_eq_right hcut, hx02.viewL? hv]
      simp only [hv, dite_eq_left hla, dite_eq_left hlb] at hrun ⊢
      split at hrun
      · cases hrun
      · rename_i a' st₁ hr₁
        have g1 := lp_substLW_grows_aux U₁ a st a' st₁ hwf hl ha hr₁
        split at hrun
        · cases hrun
        · rename_i b' st₂ hr₂
          have hl1 := lvOK_ext g1.2.1 hl
          have hb1 := decodeL_ext g1.2.1 hb
          have g2 := lp_substLW_grows_aux U₂ b st₁ b' st₂ g1.1 hl1 hb1 hr₂
          have x3 := ConLecheX86.F2.Prove.F5c.lp_intern_ext g2.1.toWF hrun
          rw [ih₁ a st a' st₁ hwf hl ha hr₁ st2 ((g2.2.1.trans x3).trans hx2) hwf2]
          simp only
          rw [ih₂ b st₁ b' st₂ g1.1 hl1 hb1 hr₂ st2 (x3.trans hx2) hwf2]
          exact ConLecheX86.F2.Prove.F5c.lp_intern_found hwf2.toWF hx2 (ConLecheX86.F2.Prove.F5c.lp_intern_node g2.1.toWF hrun)
  | param N =>
    intro h st r st1 hwf hl hd hrun st2 hx2 hwf2
    obtain ⟨nh, hv, -, -⟩ := decodeL_inv hd
    have hx02 : Ext st st2 := (lp_substLW_grows_aux (.param N) h st r st1 hwf hl hd hrun).2.1.trans hx2
    rw [substLWF2.eq_def] at hrun ⊢
    rw [lp_hasLP_ext hx02 (node?_of_viewL hv)]
    split at hrun
    · rename_i hcut; cases hrun; rw [ite_eq_left hcut]
    · rename_i hcut
      rw [ite_eq_right hcut, hx02.viewL? hv]
      simp only [hv, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rfl

/-- A run of `substLW` succeeds again, unchanged, on every larger well-formed store. -/
theorem substLW_rewalk {ks us : List Handle} :
    ∀ (h : Handle) (st : Store) (r : Handle) (st1 : Store), st.WF2 → LvOK ks us st = true →
      (st.decodeL h).isSome → substLWF2 st ks us h = some (r, st1) →
      ∀ st2 : Store, Ext st1 st2 → st2.WF2 → substLWF2 st2 ks us h = some (r, st2) := by
  intro h st r st1 hwf hl hd hrun
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hd
  exact lp_substLW_rewalk_aux U h st r st1 hwf hl hU hrun

section ListMap

variable {ks us : List Handle}

/-! The equations of `substLsW`, by `rfl` (no equation lemma of M3a's definition is generated here). -/

theorem substLsW_nil (st : Store) : substLsWF2 ks us st [] = some ([], st) := rfl

theorem lp_substLsW_cons (st : Store) (v : Handle) (vs : List Handle) :
    substLsWF2 ks us st (v :: vs) =
      (match substLWF2 st ks us v with
       | none => none
       | some (v', st) =>
         match substLsWF2 ks us st vs with
         | none => none
         | some (vs', st) => some (v' :: vs', st)) := rfl

theorem substLsW_snoc {st st1 st2 : Store} {l l' : List Handle} {v v' : Handle}
    (h1 : substLsWF2 ks us st l = some (l', st1)) (h2 : substLWF2 st1 ks us v = some (v', st2)) :
    substLsWF2 ks us st (l ++ [v]) = some (l' ++ [v'], st2) := by
  induction l generalizing st l' with
  | nil =>
    rw [substLsW_nil] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [List.nil_append, List.nil_append, lp_substLsW_cons, h2]
    simp only [substLsW_nil]
  | cons x xs ih =>
    rw [lp_substLsW_cons] at h1
    split at h1
    · cases h1
    · rename_i x' sa hx
      split at h1
      · cases h1
      · rename_i xs' sb hxs
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [List.cons_append, lp_substLsW_cons, hx]
        simp only [ih hxs, List.cons_append]

/-- The loop of the text, one element at a time: the map of the first `i + 1` from the map of the first `i`. -/
theorem substLsW_take_succ {st st1 st2 : Store} {hs l' : List Handle} {i : Nat} {v' : Handle} (hi : i < hs.length)
    (h1 : substLsWF2 ks us st (hs.take i) = some (l', st1))
    (h2 : substLWF2 st1 ks us (hs.getD i 0) = some (v', st2)) :
    substLsWF2 ks us st (hs.take (i + 1)) = some (l' ++ [v'], st2) := by
  have e : hs.take (i + 1) = hs.take i ++ [hs.getD i 0] := by
    rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  rw [e]
  exact substLsW_snoc h1 h2

/-- The map of a list grows the store and gives decodable levels, from decodable levels. -/
theorem substLsW_grows {st st1 : Store} {l l' : List Handle} (hwf : st.WF2) (hlv : LvOK ks us st = true)
    (hd : ∀ v ∈ l, (st.decodeL v).isSome) (h : substLsWF2 ks us st l = some (l', st1)) :
    st1.WF2 ∧ Ext st st1 ∧ ∀ v ∈ l', (st1.decodeL v).isSome := by
  induction l generalizing st l' with
  | nil =>
    rw [substLsW_nil] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hwf, Ext.refl _, by simp⟩
  | cons x xs ih =>
    rw [lp_substLsW_cons] at h
    split at h
    · cases h
    · rename_i x' sa hx
      split at h
      · cases h
      · rename_i xs' sb hxs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨w1, x1, d1⟩ := substLW_grows x st x' sa hwf hlv (hd x (by simp)) hx
        obtain ⟨w2, x2, d2⟩ := ih w1 (lvOK_ext x1 hlv)
          (fun u hu => isSomeL_ext x1 (hd u (by simp [hu]))) hxs
        refine ⟨w2, x1.trans x2, ?_⟩
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact isSomeL_ext x2 d1
        · exact d2 u hu

end ListMap

/-- The equation of `substLsNodeW`, by `rfl`. -/
theorem lp_lsnode_def (st : Store) (ks us : List Handle) (ush : Handle) :
    substLsNodeWMkF2 st ks us ush =
      (if !st.hasLP ush then some (ush, st) else
       match st.viewLs? ush with
       | none => none
       | some hs =>
         match substLsWF2 ks us st hs with
         | none => none
         | some (hs', st) => st.internLsC2 hs') := rfl

theorem substLsNodeW_grows {ks us : List Handle} {h : Handle} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF2) (hl : LvOK ks us st = true) (hd : (st.decodeLs h).isSome)
    (hrun : substLsNodeWMkF2 st ks us h = some (r, st1)) :
    st1.WF2 ∧ Ext st st1 ∧ (st1.decodeLs r).isSome := by
  obtain ⟨hs, hv, hall⟩ := lp_ls_kids hd
  rw [lp_lsnode_def] at hrun
  split at hrun
  · cases hrun; exact ⟨hwf, Ext.refl _, hd⟩
  · simp only [hv] at hrun
    split at hrun
    · cases hrun
    · rename_i hs' st₁ hr₁
      obtain ⟨w1, x1, d1⟩ := substLsW_grows hwf hl hall hr₁
      have hL : (st₁.decodeLList hs').isSome := by
        rw [decodeLList_isSome]; exact List.all_eq_true.mpr d1
      obtain ⟨L, hL'⟩ := Option.isSome_iff_exists.mp hL
      obtain ⟨w2, x2, d2⟩ := internLsC2_spec_WF2 w1 hL' hrun
      exact ⟨w2, x1.trans x2, by rw [d2]; rfl⟩

end ConLecheX86.F2.Prove.F5c
