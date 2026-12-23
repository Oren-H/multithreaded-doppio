import ConLecheX86.F2.Prove.Kept.PwOut
import ConLecheX86.Hand.Kept.PwRun
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.Prove.Env.FactsLemmas
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.M1.LinkBase

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Kept.PwOut (u tagAt crIx crTy walkPi walkApp headOf OutPut)
open ConLecheX86.Hand.Kept.PwRun (PwGuard piBodyH appFnH walkHeadH)
open ConLecheX86.F2.Prove.Env (nw)

namespace ConLecheX86.F2.Prove.Kept.PwGuardImg

/-! ## Nodes and their units -/

theorem opt2_isSome {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β}
    (h : (opt2 f a b).isSome = true) : a.isSome = true ∧ b.isSome = true := by
  cases a <;> cases b <;> simp_all [opt2]

/-- A decoding expression handle is viewed as an expression node. -/
theorem view_of_decode {st : Store} {t : Nat} (hd : (st.decodeE t).isSome = true) :
    ∃ v, st.viewE? t = some v := by
  cases hv : st.viewE? t with
  | none => unfold Store.decodeE at hd; rw [hv] at hd; simp at hd
  | some v => exact ⟨v, rfl⟩

/-- A viewed expression node's header unit and field units. -/
theorem hdr_of_view {st : Store} {img : StoreImg2} (hI : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    ∃ hd, HdrOK (hdrAt img.us h) (.e v) hd (st.resBit h) ∧ FieldsOK2 img.us h (.e v) := by
  obtain ⟨ent, he, hn⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  obtain ⟨h1, h2⟩ := hI.arena.node h ent he
  rw [hn] at h1 h2
  exact ⟨ent.hdr, h1, h2⟩

/-- A viewed expression node lies below `2 ^ 32`. -/
theorem view_lt {st : Store} (hwf : st.WF) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) : h < 2 ^ 32 :=
  (handle_bounds hwf (ConLecheX86.Link.node?_of_viewE hv)).2

/-- The tag the rule reads is the node's kind. -/
theorem tag_of_view {st : Store} {img : StoreImg2} (hI : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : tagAt img.us h = tagOf (.e v) := by
  obtain ⟨hd, hh, -⟩ := hdr_of_view hI hv
  rw [← hh.tag]
  show (img.us.getD h 0).toNat % 256 = (BitVec.setWidth 64 (img.us.getD h 0)).toNat / 2 ^ 0 % 2 ^ 8
  rw [BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  have := (img.us.getD h 0).isLt
  omega

/-- The `F_NRES` bit clear gives the R bit. -/
theorem res_of_nres {st : Store} {img : StoreImg2} (hI : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) (hn : nres img.us h = false) : st.resBit h = true := by
  obtain ⟨hd, hh, -⟩ := hdr_of_view hI hv
  have e := hh.nres
  have hx : ¬ ((img.us.getD h 0).toNat / 1024 % 2 = 1) := by
    intro h1
    have : nres img.us h = true := by
      show ((img.us.getD h 0).toNat / 1024 % 2 == 1) = true
      rw [h1]; rfl
    rw [hn] at this; exact Bool.false_ne_true this
  have hf : ¬ (fld (hdrAt img.us h) 10 1 = 1) := by
    show ¬ ((BitVec.setWidth 64 (img.us.getD h 0)).toNat / 2 ^ 10 % 2 ^ 1 = 1)
    rw [BitVec.toNat_setWidth]
    have := (img.us.getD h 0).isLt
    omega
  rw [e] at hf
  cases hr : st.resBit h
  · exact absurd hr hf
  · rfl

/-- A unit that holds a handle below `2 ^ 32`, read as a number. -/
theorem u_of_unit {us : List (BitVec 32)} {j n : Nat} (h : us.getD j 0 = BitVec.ofNat 32 n) (hn : n < 2 ^ 32) :
    u us j = n := by
  show (us.getD j 0).toNat = n
  rw [h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hn

/-- A decoding child lies below `2 ^ 32`. -/
theorem decode_lt {st : Store} (hwf : st.WF) {t : Nat} (hd : (st.decodeE t).isSome = true) : t < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := view_of_decode hd
  exact view_lt hwf hv

/-! ## A const node's name and its record -/

/-- A const node's name: unit 2 of the node, a live name node below `2 ^ 32`. -/
theorem const_name {st : Store} {img : StoreImg2} (hI : StoreImgOK2 st img) {h c us' : Nat}
    (hv : st.viewE? h = some (.const c us')) :
    u img.us (h + 2) = c ∧ (∃ w, st.node? c = some (.n w)) ∧ c < 2 ^ 32 := by
  have hwf := hI.wf
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  simp only at hs
  obtain ⟨hn, -⟩ := opt2_isSome hs
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨w, hw⟩ := ConLecheX86.Prove.Env.FactsOk.isN_of_decodeN hN
  have hc := (handle_bounds hwf hw).2
  obtain ⟨-, -, hF⟩ := hdr_of_view hI hv
  refine ⟨?_, ⟨w, hw⟩, hc⟩
  have hl := u64At_low img.us (h + 2)
  have hF' : u64At img.us (h + 2) = pack c us' := hF
  rw [hF'] at hl
  show (img.us.getD (h + 2) 0).toNat = c
  rw [← hl]
  unfold pack
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hc

/-- The CREC index the rule reads for a const node is its name's word. -/
theorem crIx_eq_nw {st : Store} {img : StoreImg2} (hI : StoreImgOK2 st img) {h c us' : Nat}
    (hv : st.viewE? h = some (.const c us')) : crIx img.us h = nw img.us c := by
  obtain ⟨hu, -, -⟩ := const_name hI hv
  show u img.us (u img.us (h + 2) + 4) = fld (u64At img.us (c + 4)) 0 32
  rw [hu]
  show (img.us.getD (c + 4) 0).toNat = (u64At img.us (c + 4)).toNat / 2 ^ 0 % 2 ^ 32
  rw [Nat.pow_zero, Nat.div_one, u64At_low]

theorem base_rec {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hE : ConLecheX86.F2.Prove.F7.EnvOKW fe st img e) {c : Nat} {w : NodeN} (hn : st.node? c = some (.n w))
    (hw : nw img.us c ≠ 0) :
    st.declOf c ≠ 0 ∧ ∃ ci, (EnvV.ofT fe.base fe.wk).findV st c = some ci ∧
      ci.cv.type = crTy e.ews (nw img.us c) ∧ (st.decodeE ci.cv.type).isSome = true := by
  obtain ⟨hiff, hk⟩ := hE.rep.word c w hn
  have hd : st.declOf c ≠ 0 := fun h => hw (hiff.mp h)
  obtain ⟨k, hk1⟩ : ∃ k, st.declOf c = k + 1 := ⟨st.declOf c - 1, by omega⟩
  have hoff := hk k hk1
  have hklt : k < fe.base.consts.size := by
    have := (List.getElem?_eq_some_iff.mp hoff).1
    rw [hE.rep.off_len] at this
    exact this
  obtain ⟨ci, hci⟩ : ∃ ci, fe.base.consts[k]? = some ci := ⟨_, Array.getElem?_eq_getElem hklt⟩
  have hcr := hE.rep.crec k ci _ hci hoff
  have hf : (EnvV.ofT fe.base fe.wk).findV st c = some ci := by
    show (match ([] : List CInfoH).find? (fun c' => c'.cv.name == c) with
      | some c' => some c' | none => fe.base.findH st c) = some ci
    simp only [List.find?_nil]
    unfold EnvT.findH
    rw [hk1]
    exact hci
  obtain ⟨c', hf', hcr'⟩ := ConLecheX86.F2.Prove.Env.findV_P hE.rep hn hw
  have hty : ci.cv.type = crTy e.ews (nw img.us c) := by
    rw [← hcr.2.2.2.1]
    show (e.ews.getD (nw img.us c + 2) 0).toNat / 2 ^ 0 % 2 ^ 32 = (e.ews.getD (nw img.us c + 2) 0).toNat % 2 ^ 32
    rw [Nat.pow_zero, Nat.div_one]
  have hty' : c'.cv.type = ci.cv.type := by rw [← hcr'.2.2.2.1, ← hcr.2.2.2.1]
  refine ⟨hd, ci, hf, hty, ?_⟩
  rw [← hty']
  exact hE.types c c' hf'

/-! ## The walks on decoding nodes -/

/-- On a decoding node the `forallE` walk of the image is the model's, and it ends on a decoding node. -/
theorem pi_eq {st : Store} {img : StoreImg2} (hI : StoreImgOK2 st img) :
    ∀ f t, (st.decodeE t).isSome = true →
      piBodyH st f t = walkPi img.us f t ∧ (st.decodeE (piBodyH st f t)).isSome = true
  | 0, _, hd => ⟨rfl, hd⟩
  | f + 1, t, hd => by
    have hwf := hI.wf
    obtain ⟨v, hv⟩ := view_of_decode hd
    have htag := tag_of_view hI hv
    cases v
    case forallE ty b =>
      obtain ⟨-, -, hF⟩ := hdr_of_view hI hv
      have hs := hd
      rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
      simp only at hs
      have hdb := (opt2_isSome hs).2
      have hu : u img.us (t + 2) = b := u_of_unit hF.2 (decode_lt hwf hdb)
      have h7 : tagAt img.us t = 7 := htag
      have ih := pi_eq hI f b hdb
      simp only [piBodyH, hv, walkPi, h7, ↓reduceIte, hu]
      exact ih
    all_goals
      have h7 : tagAt img.us t ≠ 7 := by rw [htag]; simp [tagOf]
      have e1 : piBodyH st (f + 1) t = t := by simp only [piBodyH, hv]
      have e2 : walkPi img.us (f + 1) t = t := by simp only [walkPi, h7, ↓reduceIte]
      rw [e1, e2]
      exact ⟨rfl, hd⟩

/-- On a decoding node the `app` walk of the image is the model's, and it ends on a decoding node. -/
theorem app_eq {st : Store} {img : StoreImg2} (hI : StoreImgOK2 st img) :
    ∀ f t, (st.decodeE t).isSome = true →
      appFnH st f t = walkApp img.us f t ∧ (st.decodeE (appFnH st f t)).isSome = true
  | 0, _, hd => ⟨rfl, hd⟩
  | f + 1, t, hd => by
    have hwf := hI.wf
    obtain ⟨v, hv⟩ := view_of_decode hd
    have htag := tag_of_view hI hv
    cases v
    case app g a =>
      obtain ⟨-, -, hF⟩ := hdr_of_view hI hv
      have hs := hd
      rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
      simp only at hs
      have hdg := (opt2_isSome hs).1
      have hu : u img.us (t + 1) = g := u_of_unit hF.1 (decode_lt hwf hdg)
      have h5 : tagAt img.us t = 5 := htag
      have ih := app_eq hI f g hdg
      simp only [appFnH, hv, walkApp, h5, ↓reduceIte, hu]
      exact ih
    all_goals
      have h5 : tagAt img.us t ≠ 5 := by rw [htag]; simp [tagOf]
      have e1 : appFnH st (f + 1) t = t := by simp only [appFnH, hv]
      have e2 : walkApp img.us (f + 1) t = t := by simp only [walkApp, h5, ↓reduceIte]
      rw [e1, e2]
      exact ⟨rfl, hd⟩

/-- On a decoding type node the head the rule tests is the model's walked head, a decoding node. -/
theorem head_eq {st : Store} {img : StoreImg2} (hI : StoreImgOK2 st img) {T : Nat}
    (hd : (st.decodeE T).isSome = true) :
    walkHeadH st T = headOf img.us T ∧ (st.decodeE (walkHeadH st T)).isSome = true := by
  obtain ⟨h1, h2⟩ := pi_eq hI (T + 1) T hd
  obtain ⟨h3, h4⟩ := app_eq hI (piBodyH st (T + 1) T + 1) _ h2
  refine ⟨?_, h4⟩
  show appFnH st (piBodyH st (T + 1) T + 1) (piBodyH st (T + 1) T) =
    walkApp img.us (walkPi img.us (T + 1) T + 1) (walkPi img.us (T + 1) T)
  rw [h3, h1]

/-! ## The guard -/

/-- **The rule of `prop_pw__out` gives the guard of a put in the model's terms.** -/
theorem guard_of_put {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    {h c us' : Nat}
    (hI : StoreImgOK2 st img) (hE : ConLecheX86.F2.Prove.F7.EnvOKW fe st img e)
    (hv : st.viewE? h = some (.const c us'))
    (hp : OutPut img.us e.ews h) (hn : nres img.us h = false) :
    PwGuard fe st h := by
  obtain ⟨-, hix, hTn, hhd⟩ := hp
  obtain ⟨-, ⟨w, hw⟩, -⟩ := const_name hI hv
  have hix' := crIx_eq_nw hI hv
  obtain ⟨hdc, ci, hf, hty, hdT⟩ := base_rec hE hw (hix' ▸ hix)
  have hTeq : crTy e.ews (crIx img.us h) = ci.cv.type := by rw [hix', hty]
  rw [hTeq] at hTn hhd
  obtain ⟨vT, hvT⟩ := view_of_decode hdT
  refine ⟨res_of_nres hI hv hn, c, us', ci, hv, hdc, hf, res_of_nres hI hvT hTn, ?_⟩
  intro I us'' hH
  obtain ⟨hW, -⟩ := head_eq hI hdT
  rw [hW] at hH
  have h4 : tagAt img.us (headOf img.us ci.cv.type) = 4 := tag_of_view hI hH
  obtain ⟨hixH, hnH⟩ := hhd h4
  obtain ⟨-, ⟨wI, hwI⟩, -⟩ := const_name hI hH
  have hixH' := crIx_eq_nw hI hH
  obtain ⟨hdI, ciI, hfI, htyI, hdTI⟩ := base_rec hE hwI (hixH' ▸ hixH)
  have hTeqI : crTy e.ews (crIx img.us (headOf img.us ci.cv.type)) = ciI.cv.type := by rw [hixH', htyI]
  rw [hTeqI] at hnH
  obtain ⟨vTI, hvTI⟩ := view_of_decode hdTI
  exact ⟨hdI, ciI, hfI, res_of_nres hI hvTI hnH⟩

end ConLecheX86.F2.Prove.Kept.PwGuardImg
