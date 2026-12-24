import ConLecheX86.F2.Prove.Walk.LrCuts

open Kraken.X64

open ConLecheX86.Hand.Lx (Grown)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

section Model
variable {ks us : List Handle} {args : Array Handle} {n k : Nat}

theorem go_app_eq {st : Store} {h f a : Handle} {d : Nat} (hv : st.viewE? h = some (.app f a)) (hf : f < h) (ha : a < h) :
    go ks us args n k h d st = (kid ks us args n k f d st).bind fun p => (kid ks us args n k a d p.2).bind fun q => q.2.mkApp2 p.1 q.1 := by
  rw [go.eq_def]
  simp only [hv, dif_pos hf, dif_pos ha]
  show (match kid ks us args n k f d st with | none => none | some (f', st) => match kid ks us args n k a d st with | none => none | some (a', st) => st.mkApp2 f' a') = _
  rcases kid ks us args n k f d st with _ | ⟨f', st1⟩
  · rfl
  show (match kid ks us args n k a d st1 with | none => none | some (a', st) => st.mkApp2 f' a') = (kid ks us args n k a d st1).bind _
  rcases kid ks us args n k a d st1 with _ | ⟨a', st2⟩ <;> rfl

theorem go_lam_eq {st : Store} {h ty b : Handle} {d : Nat} (hv : st.viewE? h = some (.lam ty b)) (hf : ty < h) (ha : b < h) :
    go ks us args n k h d st = (kid ks us args n k ty d st).bind fun p => (kid ks us args n k b (d + 1) p.2).bind fun q => q.2.mkLam2 p.1 q.1 := by
  rw [go.eq_def]
  simp only [hv, dif_pos hf, dif_pos ha]
  show (match kid ks us args n k ty d st with | none => none | some (f', st) => match kid ks us args n k b (d + 1) st with | none => none | some (a', st) => st.mkLam2 f' a') = _
  rcases kid ks us args n k ty d st with _ | ⟨f', st1⟩
  · rfl
  show (match kid ks us args n k b (d + 1) st1 with | none => none | some (a', st) => st.mkLam2 f' a') = (kid ks us args n k b (d + 1) st1).bind _
  rcases kid ks us args n k b (d + 1) st1 with _ | ⟨a', st2⟩ <;> rfl

theorem go_pi_eq {st : Store} {h ty b : Handle} {d : Nat} (hv : st.viewE? h = some (.forallE ty b)) (hf : ty < h) (ha : b < h) :
    go ks us args n k h d st = (kid ks us args n k ty d st).bind fun p => (kid ks us args n k b (d + 1) p.2).bind fun q => q.2.mkForallE2 p.1 q.1 := by
  rw [go.eq_def]
  simp only [hv, dif_pos hf, dif_pos ha]
  show (match kid ks us args n k ty d st with | none => none | some (f', st) => match kid ks us args n k b (d + 1) st with | none => none | some (a', st) => st.mkForallE2 f' a') = _
  rcases kid ks us args n k ty d st with _ | ⟨f', st1⟩
  · rfl
  show (match kid ks us args n k b (d + 1) st1 with | none => none | some (a', st) => st.mkForallE2 f' a') = (kid ks us args n k b (d + 1) st1).bind _
  rcases kid ks us args n k b (d + 1) st1 with _ | ⟨a', st2⟩ <;> rfl

theorem go_letE_eq {st : Store} {h ty x b : Handle} {d : Nat} (hv : st.viewE? h = some (.letE ty x b)) (ht : ty < h) (hx : x < h) (hb : b < h) :
    go ks us args n k h d st = (kid ks us args n k ty d st).bind fun p => (kid ks us args n k x d p.2).bind fun q =>
      (kid ks us args n k b (d + 1) q.2).bind fun r => r.2.mkLetE2 p.1 q.1 r.1 := by
  rw [go.eq_def]
  simp only [hv, dif_pos ht, dif_pos hx, dif_pos hb]
  rcases h1 : kid ks us args n k ty d st with _ | ⟨f', st1⟩
  · unfold kid at h1; rw [h1]; rfl
  show _ = (kid ks us args n k x d st1).bind _
  rcases h2 : kid ks us args n k x d st1 with _ | ⟨a', st2⟩
  · unfold kid at h1 h2; rw [h1]; dsimp only; rw [h2]; rfl
  show _ = (kid ks us args n k b (d + 1) st2).bind _
  rcases h3 : kid ks us args n k b (d + 1) st2 with _ | ⟨b', st3⟩
  · unfold kid at h1 h2 h3; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; rfl
  · unfold kid at h1 h2 h3; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; rfl

theorem go_proj_eq {st : Store} {h sn e : Handle} {i d : Nat} (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) :
    go ks us args n k h d st = (kid ks us args n k e d st).bind fun p => p.2.mkProj2 sn i p.1 := by
  rw [go.eq_def]
  simp only [hv, dif_pos he]
  show (match kid ks us args n k e d st with | none => none | some (e', st) => st.mkProj2 sn i e') = _
  rcases kid ks us args n k e d st with _ | ⟨e', st1⟩ <;> rfl

theorem kid_same_open {st st' : Store} {c : Handle} {d : Nat} {C : Expr} (hd : st.decodeE c = some C) (hc : st.hasLP c = true) (hl : lbrCut st c d = false) (hx : Ext st st')
    (h : go ks us args n k c d st' = go ks us args n k c d st) : kid ks us args n k c d st' = kid ks us args n k c d st := by
  rw [kid_open hc hl, kid_open (by rw [← hc]; exact ConLecheX86.Hand.Lx.hasLP_ext_dec hx (by rw [hd]; rfl)) (by rw [lbrCut_ext hx hd]; exact hl)]
  exact h

theorem kid_same_free {st st' : Store} {c : Handle} {d : Nat} {C : Expr} (hd : st.decodeE c = some C) (hc : st.hasLP c = false) (hx : Ext st st')
    (h : revEnter args n k c d st' = revEnter args n k c d st) : kid ks us args n k c d st' = kid ks us args n k c d st := by
  rw [kid_free hc, kid_free (by rw [← hc]; exact ConLecheX86.Hand.Lx.hasLP_ext_dec hx (by rw [hd]; rfl))]
  exact h

end Model

variable {V : Tables2} {Λ : LvSide}

open ConLecheX86.F2.Prove.F5.HLB (kids_of_decodeE) in
theorem left_site {x : LrArgs V Λ} {t : MachineData} (hE : (x.st.decodeE (hOf t)).isSome) {st : Store} {κ : Kd} {σ : Site} (hD : Done x t st κ σ) (hx : Ext x.st st) {st' : Store} (hg : Grown st st')
    (hk : kidF x κ.c κ.d st' = kidF x κ.c κ.d st) :
    go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t) st' = go Λ.ks Λ.us x.args x.vs.length x.k (hOf t) (dOf t) x.st := by
  have hx' : Ext x.st st' := Ext.trans hx hg.2.2
  have up : ∀ {v : NodeE}, x.st.viewE? (hOf t) = some v → st'.viewE? (hOf t) = some v := fun h => hx'.viewE? h
  cases σ with
  | f =>
    obtain ⟨a, hv, -, hd, rfl⟩ := hD
    have K := kids_of_decodeE hE hv
    rw [hd] at hk; dsimp only [kidF] at hk
    rw [go_app_eq (up hv) K.1 K.2.1, go_app_eq hv K.1 K.2.1]; exact congrArg (fun z => Option.bind z _) hk
  | a =>
    obtain ⟨f, f', hv, -, hd, h1, h2, -⟩ := hD; dsimp only [kidF] at h1 h2
    have K := kids_of_decodeE hE hv
    rw [hd] at hk; dsimp only [kidF] at hk
    rw [go_app_eq (up hv) K.1 K.2.1, go_app_eq hv K.1 K.2.1, h1, h2 st' hg]; simp only [Option.bind_some, hk]
  | t =>
    obtain ⟨lam, b, hv, -, hd, -, rfl⟩ := hD
    rw [hd] at hk; dsimp only [kidF] at hk
    cases lam
    · have K := kids_of_decodeE hE hv
      rw [go_pi_eq (up hv) K.1 K.2.1, go_pi_eq hv K.1 K.2.1]; exact congrArg (fun z => Option.bind z _) hk
    · have K := kids_of_decodeE hE hv
      rw [go_lam_eq (up hv) K.1 K.2.1, go_lam_eq hv K.1 K.2.1]; exact congrArg (fun z => Option.bind z _) hk
  | b =>
    obtain ⟨lam, ty, ty', hv, -, hd, -, -, h1, h2, -⟩ := hD; dsimp only [kidF] at h1 h2
    rw [hd] at hk; dsimp only [kidF] at hk
    cases lam
    · have K := kids_of_decodeE hE hv
      rw [go_pi_eq (up hv) K.1 K.2.1, go_pi_eq hv K.1 K.2.1, h1, h2 st' hg]; simp only [Option.bind_some, hk]
    · have K := kids_of_decodeE hE hv
      rw [go_lam_eq (up hv) K.1 K.2.1, go_lam_eq hv K.1 K.2.1, h1, h2 st' hg]; simp only [Option.bind_some, hk]
  | u =>
    obtain ⟨v, b, hv, -, hd, -, rfl⟩ := hD
    have K := kids_of_decodeE hE hv
    rw [hd] at hk; dsimp only [kidF] at hk
    rw [go_letE_eq (up hv) K.1 K.2.1 K.2.2.1, go_letE_eq hv K.1 K.2.1 K.2.2.1]; exact congrArg (fun z => Option.bind z _) hk
  | v =>
    obtain ⟨u, b, u', hv, -, hd, -, -, h1, h2, -⟩ := hD; dsimp only [kidF] at h1 h2
    have K := kids_of_decodeE hE hv
    rw [hd] at hk; dsimp only [kidF] at hk
    rw [go_letE_eq (up hv) K.1 K.2.1 K.2.2.1, go_letE_eq hv K.1 K.2.1 K.2.2.1, h1, h2 st' hg]; simp only [Option.bind_some, hk]
  | w =>
    obtain ⟨u, v, u', v', st1, hv, -, hd, -, -, -, ⟨h1, h2, -⟩, h3, h4, -⟩ := hD; dsimp only [kidF] at h1 h2 h3 h4
    have K := kids_of_decodeE hE hv
    rw [hd] at hk; dsimp only [kidF] at hk
    rw [go_letE_eq (up hv) K.1 K.2.1 K.2.2.1, go_letE_eq hv K.1 K.2.1 K.2.2.1, h1, h2 st' hg]
    show Option.bind (kid Λ.ks Λ.us x.args x.vs.length x.k v (dOf t) st') _ = Option.bind (kid Λ.ks Λ.us x.args x.vs.length x.k v (dOf t) st1) _
    rw [h3, h4 st' hg]; simp only [Option.bind_some, hk]
  | x =>
    obtain ⟨sn, i, hv, -, hd, rfl⟩ := hD
    have K := kids_of_decodeE hE hv
    rw [hd] at hk; dsimp only [kidF] at hk
    rw [go_proj_eq (up hv) K.2.1, go_proj_eq hv K.2.1]; exact congrArg (fun z => Option.bind z _) hk

end ConLecheX86.F2.Prove.Walk.Lr
