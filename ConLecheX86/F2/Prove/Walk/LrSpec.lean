import ConLecheX86.F2.Prove.Walk.LrStays
import ConLecheX86.F2.Model2.Base
import ConLecheX86.F2.Roots.Prove.View.RBitsIntern

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (LvOK)
open ConLecheX86.Link.Kept (Grows)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-- What a run says: the store grew, the answer decodes to `X`. -/
structure Says (st : Store) (r : Handle) (st' : Store) (X : Expr) : Prop where
  wf : st'.WF
  grows : Grows st st'
  dec : st'.decodeE r = some X

variable {ks us : List Handle} {Ks : List Name} {Us : List Level} {args : Array Handle} {As : Array Expr} {n k : Nat}

theorem revEnter_says (hn : n ≤ args.size) (hkn : k ≤ n) {c r : Handle} {d : Nat} {st st' : Store} {C : Expr} (hwf : st.WF)
    (ha : ArgsDec st args As) (hd : st.decodeE c = some C) (h : revEnter args n k c d st = some (r, st')) :
    Says st r st' (C.instantiateList (vsOf As n k) d) := by
  unfold revEnter at h
  split at h
  · rename_i r0 s hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hi, hx, hr⟩ := enter_specF2 (instRevGo_specF2 (As := As) hn k hkn c) (d := d) (s := { st := st }) ⟨hwf, ha, MemoOK.empty _ _⟩ hd hs
    exact ⟨hi.wf, hx, hr⟩
  · cases h

theorem lpGo_says {c r : Handle} {st st' : Store} {C : Expr} (hwf : st.WF) (hk : NamesDec st ks Ks) (hu : st.decodeLList us = some Us)
    (hd : st.decodeE c = some C) (h : lpGo ks us c st = some (r, st')) : Says st r st' (C.instantiateLevelParams Ks Us) := by
  unfold lpGo at h
  split at h
  · rename_i r0 s hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hi, hx, hr⟩ := instLPGoT_specF2 C c { st := st } r0 s ⟨hwf, hk, hu, TabOK.empty _ _ _⟩ hd hs
    exact ⟨hi.wf, hx, hr⟩
  · cases h

/-- The walk's runs at the node `h` say what they should. -/
def GoSays (ks us : List Handle) (Ks : List Name) (Us : List Level) (args : Array Handle) (As : Array Expr) (n k : Nat) (h : Handle) : Prop :=
  ∀ (d : Nat) (st : Store) (r : Handle) (st' : Store) (H : Expr), st.WF → ArgsDec st args As → NamesDec st ks Ks → st.decodeLList us = some Us →
    st.decodeE h = some H → go ks us args n k h d st = some (r, st') →
    Says st r st' ((H.instantiateLevelParams Ks Us).instantiateList (vsOf As n k) d)

/-- A term cut at `d` is left as it is by the values, also at its levels. -/
theorem lp_cut {st : Store} (hwf : st.WF) {c : Handle} {C : Expr} {d : Nat} {vs : List Expr} (hc : st.decodeE c = some C)
    (hcut : lbrCut st c d = true) : (C.instantiateLevelParams Ks Us).instantiateList vs d = C.instantiateLevelParams Ks Us :=
  Expr.instantiateList_eq_self (by
    rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact Expr.bvarB_le (lbrCut_bvarB hwf hc hcut))

theorem kid_says (hn : n ≤ args.size) (hkn : k ≤ n) {c r : Handle} (hgo : GoSays ks us Ks Us args As n k c) {d : Nat} {st st' : Store} {C : Expr}
    (hwf : st.WF) (ha : ArgsDec st args As) (hk : NamesDec st ks Ks) (hu : st.decodeLList us = some Us) (hd : st.decodeE c = some C)
    (h : kid ks us args n k c d st = some (r, st')) : Says st r st' ((C.instantiateLevelParams Ks Us).instantiateList (vsOf As n k) d) := by
  cases hp : st.hasLP c with
  | false =>
    rw [kid_free hp] at h
    rw [Expr.instantiateLevelParams_eq_self (by rw [← hasLP_spec hwf hd]; exact hp)]
    exact revEnter_says hn hkn hwf ha hd h
  | true =>
    cases hq : lbrCut st c d with
    | true =>
      rw [kid_closed hp hq] at h
      rw [lp_cut hwf hd hq]
      exact lpGo_says hwf hk hu hd h
    | false =>
      rw [kid_open hp hq] at h
      exact hgo d st r st' C hwf ha hk hu hd h

theorem make_grows {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF) (hk : st.KidsOK (.e v)) (h : st.internE2 v = some (r, st')) :
    Grows st st' := ConLecheX86.F2.Prove.View.intern2_grows (v := .e v) hwf hk h

theorem go_says_at (hn : n ≤ args.size) (hkn : k ≤ n) : ∀ h, GoSays ks us Ks Us args As n k h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro d st r st' E hwf ha hk hu hE hrun
  have leaf : ∀ v, st.viewE? h = some v → (∀ x y, v ≠ .app x y) → (∀ x y, v ≠ .lam x y) → (∀ x y, v ≠ .forallE x y) →
      (∀ x y z, v ≠ .letE x y z) → (∀ x y z, v ≠ .proj x y z) → False := by
    intro v hv h1 h2 h3 h4 h5
    rw [go.eq_def] at hrun
    simp only [hv] at hrun
    cases v <;> first
      | exact absurd rfl (h1 _ _)
      | exact absurd rfl (h2 _ _)
      | exact absurd rfl (h3 _ _)
      | exact absurd rfl (h4 _ _ _)
      | exact absurd rfl (h5 _ _ _)
      | cases hrun
  cases E with
  | bvar i => exact (leaf _ (decodeE_bvar_inv hE) (by simp) (by simp) (by simp) (by simp) (by simp)).elim
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hE
    exact (leaf _ hv (by simp) (by simp) (by simp) (by simp) (by simp)).elim
  | sort u =>
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hE
    exact (leaf _ hv (by simp) (by simp) (by simp) (by simp) (by simp)).elim
  | const nm us =>
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hE
    exact (leaf _ hv (by simp) (by simp) (by simp) (by simp) (by simp)).elim
  | lit l =>
    cases l with
    | natVal v => exact (leaf _ (decodeE_natLit_inv hE) (by simp) (by simp) (by simp) (by simp) (by simp)).elim
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hE
      exact (leaf _ hv (by simp) (by simp) (by simp) (by simp) (by simp)).elim
    | byteArrayVal x =>
      obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hE
      exact (leaf _ hv (by simp) (by simp) (by simp) (by simp) (by simp)).elim
  | app F A =>
    obtain ⟨f, a, hv, hfl, hal, hf, haa⟩ := decodeE_app_inv hE
    obtain ⟨f', st1, a', st2, h1, h2, h3⟩ := go_app_inv hv hfl hal hrun
    have R1 := kid_says hn hkn (ih f hfl) hwf ha hk hu hf h1
    have x1 := R1.grows.ext
    have R2 := kid_says hn hkn (ih a hal) R1.wf (ha.ext x1) (hk.ext x1) (decodeLList_ext x1 hu) (decodeE_ext x1 haa) h2
    have hf2 := decodeE_ext R2.grows.ext R1.dec
    obtain ⟨w, -, hr⟩ := mkApp2_spec R2.wf hf2 R2.dec h3
    refine ⟨w, (R1.grows.trans R2.grows).trans (make_grows (v := .app f' a') R2.wf ⟨by rw [hf2]; rfl, by rw [R2.dec]; rfl⟩ h3), ?_⟩
    simp only [Expr.instantiateLevelParams, Expr.instantiateList]; exact hr
  | lam T B =>
    obtain ⟨ty, b, hv, htl, hbl, hty, hb⟩ := decodeE_lam_inv hE
    obtain ⟨ty', st1, b', st2, h1, h2, h3⟩ := go_lam_inv hv htl hbl hrun
    have R1 := kid_says hn hkn (ih ty htl) hwf ha hk hu hty h1
    have x1 := R1.grows.ext
    have R2 := kid_says hn hkn (ih b hbl) R1.wf (ha.ext x1) (hk.ext x1) (decodeLList_ext x1 hu) (decodeE_ext x1 hb) h2
    have hf2 := decodeE_ext R2.grows.ext R1.dec
    obtain ⟨w, -, hr⟩ := mkLam2_spec R2.wf hf2 R2.dec h3
    refine ⟨w, (R1.grows.trans R2.grows).trans (make_grows (v := .lam ty' b') R2.wf ⟨by rw [hf2]; rfl, by rw [R2.dec]; rfl⟩ h3), ?_⟩
    simp only [Expr.instantiateLevelParams, Expr.instantiateList]; exact hr
  | forallE T B =>
    obtain ⟨ty, b, hv, htl, hbl, hty, hb⟩ := decodeE_forallE_inv hE
    obtain ⟨ty', st1, b', st2, h1, h2, h3⟩ := go_pi_inv hv htl hbl hrun
    have R1 := kid_says hn hkn (ih ty htl) hwf ha hk hu hty h1
    have x1 := R1.grows.ext
    have R2 := kid_says hn hkn (ih b hbl) R1.wf (ha.ext x1) (hk.ext x1) (decodeLList_ext x1 hu) (decodeE_ext x1 hb) h2
    have hf2 := decodeE_ext R2.grows.ext R1.dec
    obtain ⟨w, -, hr⟩ := mkForallE2_spec R2.wf hf2 R2.dec h3
    refine ⟨w, (R1.grows.trans R2.grows).trans (make_grows (v := .forallE ty' b') R2.wf ⟨by rw [hf2]; rfl, by rw [R2.dec]; rfl⟩ h3), ?_⟩
    simp only [Expr.instantiateLevelParams, Expr.instantiateList]; exact hr
  | letE T X B =>
    obtain ⟨ty, x, b, hv, htl, hxl, hbl, hty, hxx, hb⟩ := decodeE_letE_inv hE
    obtain ⟨ty', st1, x', st2, b', st3, h1, h2, h3, h4⟩ := go_letE_inv hv htl hxl hbl hrun
    have R1 := kid_says hn hkn (ih ty htl) hwf ha hk hu hty h1
    have x1 := R1.grows.ext
    have R2 := kid_says hn hkn (ih x hxl) R1.wf (ha.ext x1) (hk.ext x1) (decodeLList_ext x1 hu) (decodeE_ext x1 hxx) h2
    have x2 := x1.trans R2.grows.ext
    have R3 := kid_says hn hkn (ih b hbl) R2.wf (ha.ext x2) (hk.ext x2) (decodeLList_ext x2 hu) (decodeE_ext x2 hb) h3
    have ht3 := decodeE_ext (R2.grows.ext.trans R3.grows.ext) R1.dec
    have hx3 := decodeE_ext R3.grows.ext R2.dec
    obtain ⟨w, -, hr⟩ := mkLetE2_spec R3.wf ht3 hx3 R3.dec h4
    refine ⟨w, ((R1.grows.trans R2.grows).trans R3.grows).trans (make_grows (v := .letE ty' x' b') R3.wf
      ⟨by rw [ht3]; rfl, by rw [hx3]; rfl, by rw [R3.dec]; rfl⟩ h4), ?_⟩
    simp only [Expr.instantiateLevelParams, Expr.instantiateList]; exact hr
  | proj N i X =>
    obtain ⟨nh, eh, hv, -, hel, hn', he⟩ := decodeE_proj_inv hE
    obtain ⟨e', st1, h1, h2⟩ := go_proj_inv hv hel hrun
    have R1 := kid_says hn hkn (ih eh hel) hwf ha hk hu he h1
    have hn1 := decodeN_ext R1.grows.ext hn'
    obtain ⟨w, -, hr⟩ := mkProj2_spec R1.wf hn1 R1.dec h2
    refine ⟨w, R1.grows.trans (make_grows (v := .proj nh i e') R1.wf ⟨by rw [hn1]; rfl, by rw [R1.dec]; rfl⟩ h2), ?_⟩
    simp only [Expr.instantiateLevelParams, Expr.instantiateList]; exact hr

/-! ## At the top -/

/-- All the values. -/
abbrev valsOf (As : Array Expr) (n : Nat) : List Expr := (As.extract 0 n).toList.reverse

theorem vsOf_all (As : Array Expr) (n : Nat) : vsOf As n n = valsOf As n := by unfold vsOf; rw [Nat.sub_self]

theorem revTop_says {h r : Handle} {st st' : Store} {E : Expr} (hwf : st.WF) (ha : ArgsDec st args As) (hd : st.decodeE h = some E)
    (hrun : revTop args h st = some (r, st')) : Says st r st' (E.instantiateList (valsOf As args.size) 0) := by
  obtain ⟨h1, h2, h3⟩ := instRevRangeW_specF2 hwf hd ha hrun
  exact ⟨h1, h2, h3⟩

theorem lpTop_says {h r : Handle} {st st' : Store} {E : Expr} (hwf : st.WF) (hk : NamesDec st ks Ks) (hu : st.decodeLList us = some Us)
    (hd : st.decodeE h = some E) (hrun : instLPWTF2 memoAlways st ks us h = some (r, st')) : Says st r st' (E.instantiateLevelParams Ks Us) := by
  obtain ⟨h1, h2, h3⟩ := instLPWT_spec'F2 hwf hd hk hu hrun
  exact ⟨h1, h2, h3⟩

theorem idle_lpId {st : Store} : ∀ {ks us : List Handle}, idle ks us st = true → lpIdPairs st ks us = true
  | [], _, _ => by unfold lpIdPairs; rfl
  | _ :: _, [], _ => by unfold lpIdPairs; rfl
  | k :: ks, u :: us, h => by
    simp only [idle, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold lpIdPairs
    rw [h.1]
    simp only [beq_self_eq_true, Bool.true_and]
    exact idle_lpId h.2

/-- Names that all stand for themselves change nothing. -/
theorem idle_same {st : Store} {E : Expr} (hk : NamesDec st ks Ks) (hu : st.decodeLList us = some Us) (hid : idle ks us st = true) :
    E.instantiateLevelParams Ks Us = E :=
  instantiateLevelParams_idPairs (lIdPairs_of_lpIdPairs hk hu (idle_lpId hid)) E

/-- **What `inst_lr` gives**: the term at its levels, with the values put in. -/
theorem topF_says {ph : Bool} {h r : Handle} {st st' : Store} {E : Expr} (hwf : st.WF) (ha : ArgsDec st args As) (hk : NamesDec st ks Ks)
    (hu : st.decodeLList us = some Us) (hd : st.decodeE h = some E) (hrun : topF ph ks us args h st = some (r, st')) :
    Says st r st' ((E.instantiateLevelParams Ks Us).instantiateList (valsOf As args.size) 0) := by
  unfold topF at hrun
  split at hrun
  · rename_i hp
    rw [Expr.instantiateLevelParams_eq_self (by rw [← hasLP_spec hwf hd]; exact hp)]
    exact revTop_says hwf ha hd hrun
  · split at hrun
    · rename_i hc
      rw [lp_cut hwf hd hc]
      exact lpTop_says hwf hk hu hd hrun
    · split at hrun
      · unfold twoTop at hrun
        split at hrun
        · rename_i r1 st1 h1
          have R1 := lpTop_says hwf hk hu hd h1
          have R2 := revTop_says R1.wf (ha.ext R1.grows.ext) R1.dec hrun
          exact ⟨R2.wf, R1.grows.trans R2.grows, R2.dec⟩
        · cases hrun
      · split at hrun
        · rename_i hid
          rw [idle_same hk hu hid]
          exact revTop_says hwf ha hd hrun
        · rw [← vsOf_all]
          exact go_says_at (Nat.le_refl _) (Nat.le_refl _) h 0 st r st' E hwf ha hk hu hd hrun

end ConLecheX86.F2.Prove.Walk.Lr
