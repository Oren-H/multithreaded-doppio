import ConLecheX86.F2.Prove.F7.DomMatchLv.Contract
import ConLecheX86.M3a.LevelInstLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

variable {st : Store} {ks us : List Handle} {Ks : List Name} {Us : List Level}

/-- A level by its node. -/
theorem decL_succ {v a : Handle} {V : Level} (h : st.viewL? v = some (.succ a)) (hd : st.decodeL v = some V) : ∃ A, V = .succ A ∧ st.decodeL a = some A := by
  rw [decodeL.eq_def, h] at hd
  simp only at hd
  split at hd
  · obtain ⟨A, h1, rfl⟩ := Option.map_eq_some_iff.1 hd; exact ⟨A, rfl, h1⟩
  · cases hd

theorem decL_max {v a b : Handle} {V : Level} (h : st.viewL? v = some (.max a b)) (hd : st.decodeL v = some V) :
    ∃ A B, V = .max A B ∧ st.decodeL a = some A ∧ st.decodeL b = some B := by
  rw [decodeL.eq_def, h] at hd
  simp only at hd
  split at hd
  · split at hd
    · obtain ⟨A, B, h1, h2, rfl⟩ := opt2_eq_some.1 hd; exact ⟨A, B, rfl, h1, h2⟩
    · cases hd
  · cases hd

theorem decL_imax {v a b : Handle} {V : Level} (h : st.viewL? v = some (.imax a b)) (hd : st.decodeL v = some V) :
    ∃ A B, V = .imax A B ∧ st.decodeL a = some A ∧ st.decodeL b = some B := by
  rw [decodeL.eq_def, h] at hd
  simp only at hd
  split at hd
  · split at hd
    · obtain ⟨A, B, h1, h2, rfl⟩ := opt2_eq_some.1 hd; exact ⟨A, B, rfl, h1, h2⟩
    · cases hd
  · cases hd

/-- **The match of two levels is sound.** -/
theorem lvlMatch_sound (hwf : st.WF) (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us) :
    ∀ (u v : Handle) {U V : Level}, st.decodeL u = some U → st.decodeL v = some V → lvlMatch st ks us u v = true → V = U.subst Ks Us := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro v U V hu hv hm
  rw [lvlMatch] at hm
  split at hm
  · rename_i hcut
    have he := beq_iff_eq.mp hm
    subst he
    have := substL_cut (Ks := Ks) (Us := Us) hwf hu hcut
    rw [hv] at this; exact Option.some.inj this
  · cases U with
    | zero =>
      have h1 := decodeL_inv hu
      simp only at h1
      simp only [h1] at hm; cases hm
    | succ U' =>
      obtain ⟨a, h1, h2, h3⟩ := decodeL_inv hu
      simp only [h1, h2, ite_true] at hm
      split at hm
      · rename_i a' h4
        obtain ⟨V', rfl, h5⟩ := decL_succ h4 hv
        rw [ih a h2 a' h3 h5 hm]; rfl
      · cases hm
    | max U₁ U₂ =>
      obtain ⟨a, b, h1, h2, h2', h3, h3'⟩ := decodeL_inv hu
      simp only [h1, h2, h2', ite_true] at hm
      split at hm
      · rename_i a' b' h4
        obtain ⟨V₁, V₂, rfl, h5, h5'⟩ := decL_max h4 hv
        rw [Bool.and_eq_true] at hm
        rw [ih a h2 a' h3 h5 hm.1, ih b h2' b' h3' h5' hm.2]; rfl
      · cases hm
    | imax U₁ U₂ =>
      obtain ⟨a, b, h1, h2, h2', h3, h3'⟩ := decodeL_inv hu
      simp only [h1, h2, h2', ite_true] at hm
      split at hm
      · rename_i a' b' h4
        obtain ⟨V₁, V₂, rfl, h5, h5'⟩ := decL_imax h4 hv
        rw [Bool.and_eq_true] at hm
        rw [ih a h2 a' h3 h5 hm.1, ih b h2' b' h3' h5' hm.2]; rfl
      · cases hm
    | param N =>
      obtain ⟨n, h1, -, h3⟩ := decodeL_inv hu
      simp only [h1] at hm
      have h4 := lpLookupS_spec hwf h3 hu hks hus
      rw [beq_iff_eq.mp hm, hv] at h4
      exact Option.some.inj h4

/-- The same for two lists. -/
theorem lvlsMatch_sound (hwf : st.WF) (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us) :
    ∀ (l l' : List Handle) {A B : List Level}, st.decodeLList l = some A → st.decodeLList l' = some B → lvlsMatch st ks us l l' = true →
      B = A.map (Level.subst Ks Us)
  | [], [], A, B, h1, h2, _ => by simp only [decodeLList, Option.some.injEq] at h1 h2; subst h1; subst h2; rfl
  | u :: l, v :: l', A, B, h1, h2, hm => by
    simp only [decodeLList] at h1 h2
    obtain ⟨U, A', hu, hl, rfl⟩ := opt2_eq_some.1 h1
    obtain ⟨V, B', hv, hl', rfl⟩ := opt2_eq_some.1 h2
    simp only [lvlsMatch, Bool.and_eq_true] at hm
    rw [lvlMatch_sound hwf hks hus u v hu hv hm.1, lvlsMatch_sound hwf hks hus l l' hl hl' hm.2]; rfl
  | [], _ :: _, _, _, _, _, hm => by simp [lvlsMatch] at hm
  | _ :: _, [], _, _, _, _, hm => by simp [lvlsMatch] at hm

/-- **The match is sound**: a `true` answer means that `t` is the term with its levels and its entries put in. -/
theorem domMatchLv_sound (hwf : st.WF) (hks : NamesDec st ks Ks) (hus : st.decodeLList us = some Us) {args : Array Handle} {As : Array Expr}
    (ha : ArgsDec st args As) {n k : Nat} (hkn : k ≤ n) (hn : n ≤ args.size) :
    ∀ (h : Handle) (d : Nat) (t : Handle) (E : Expr), d < satLbr → st.decodeE h = some E → domMatchLv st ks us args n k h d t = true →
      st.decodeE t = some ((E.instantiateLevelParams Ks Us).instantiateList (vsOf As n k) d) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro d t E hdl hd hm
  rw [domMatchLv] at hm
  split at hm
  · rename_i hcut
    have hp : E.hasLevelParam = false := by rw [← hasLP_spec hwf hd]; simpa using hcut
    rw [Expr.instantiateLevelParams_eq_self hp]
    exact domMatchGo_sound hwf ha hkn hn h d t E hdl hd hm
  cases E with
  | bvar i => simp only [decodeE_bvar_inv hd] at hm; cases hm
  | fvar idx T => obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd; simp only [hv] at hm; cases hm
  | lit l =>
    cases l with
    | natVal v => simp only [decodeE_natLit_inv hd] at hm; cases hm
    | strVal x => obtain ⟨sh, hv, -⟩ := decodeE_strLit_inv hd; simp only [hv] at hm; cases hm
    | byteArrayVal x => obtain ⟨sh, hv, -⟩ := decodeE_byteLit_inv hd; simp only [hv] at hm; cases hm
  | letE T X B => obtain ⟨ty, x, b, hv, -⟩ := decodeE_letE_inv hd; simp only [hv] at hm; cases hm
  | proj N i X => obtain ⟨nh, eh, hv, -⟩ := decodeE_proj_inv hd; simp only [hv] at hm; cases hm
  | sort u =>
    obtain ⟨uh, hv, -, hu⟩ := decodeE_sort_inv hd
    simp only [hv] at hm
    split at hm
    · rename_i vh hvt
      have hs := decodeE_isSome_of_view hwf hvt
      rw [decodeE_of_view hwf hvt] at hs ⊢
      simp only [Option.isSome_map] at hs
      obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp hs
      simp only [hV, Option.map_some, lvlMatch_sound hwf hks hus uh vh hu hV hm, Expr.instantiateLevelParams, Expr.instantiateList]
    · cases hm
  | const nm us' =>
    obtain ⟨nh, ush, hv, -, -, hN, hU⟩ := decodeE_const_inv hd
    simp only [hv] at hm
    split at hm
    · rename_i nh' ush' hvt
      rw [Bool.and_eq_true] at hm
      obtain ⟨h1, h2⟩ := hm
      have h1 := beq_iff_eq.mp h1
      subst h1
      obtain ⟨l, hl, -, hl'⟩ := decodeLs_inv hU
      have hs := decodeE_isSome_of_view hwf hvt
      rw [decodeE_of_view hwf hvt] at hs ⊢
      simp only [hN] at hs ⊢
      cases hB : st.decodeLs ush' with
      | none => rw [hB] at hs; cases hs
      | some B =>
        obtain ⟨m, hq, -, hq'⟩ := decodeLs_inv hB
        rw [hl, hq] at h2
        rw [lvlsMatch_sound hwf hks hus l m hl' hq' h2]
        simp only [opt2, Expr.instantiateLevelParams, Expr.instantiateList]
    · cases hm
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, ha'⟩ := decodeE_app_inv hd
    simp only [hv, hfl, hal, ↓reduceIte] at hm
    split at hm
    · rename_i f' a' hvt
      rw [Bool.and_eq_true] at hm
      have h2 := ih a hal d a' A hdl ha' hm.1
      have h1 := ih f hfl d f' F hdl hf hm.2
      rw [decodeE_of_view hwf hvt]
      simp only [h1, h2, opt2, Expr.instantiateLevelParams, Expr.instantiateList]
    · cases hm
  | lam T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_lam_inv hd
    simp only [hv, htl, hbl, ↓reduceIte] at hm
    split at hm
    · rename_i ty' b' hvt
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
      have h1 := ih ty htl d ty' T hdl ht hm.1.1
      have h2 := ih b hbl (d + 1) b' B hm.1.2 hb hm.2
      rw [decodeE_of_view hwf hvt]
      simp only [h1, h2, opt2, Expr.instantiateLevelParams, Expr.instantiateList]
    · cases hm
  | forallE T B =>
    obtain ⟨ty, b, hv, htl, hbl, ht, hb⟩ := decodeE_forallE_inv hd
    simp only [hv, htl, hbl, ↓reduceIte] at hm
    split at hm
    · rename_i ty' b' hvt
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
      have h1 := ih ty htl d ty' T hdl ht hm.1.1
      have h2 := ih b hbl (d + 1) b' B hm.1.2 hb hm.2
      rw [decodeE_of_view hwf hvt]
      simp only [h1, h2, opt2, Expr.instantiateLevelParams, Expr.instantiateList]
    · cases hm

end ConLecheX86.F2.Prove.F7.DomMatchLv
