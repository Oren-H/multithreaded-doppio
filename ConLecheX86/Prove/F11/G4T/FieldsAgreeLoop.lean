import ConLecheX86.Prove.F11.G4T.FieldsAgree
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Loop.Tactic

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.FieldsAgree

open ConLecheX86.Prove.F11

section Readers

variable (T : TierI)

open ConLecheX86.Prove.F5.Spine (appFnS_app appFnS_other appArgsAccS_app appArgsAccS_other numArgsS_app
  numArgsS_other app_kids node_of_viewE)

/-- An app node's function lies at least two words below it (the entries are apart, each takes two words). -/
theorem app_fn_gap {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) : f + 2 ≤ h := by
  obtain ⟨hf, -, hfv, -⟩ := app_kids hwf hv
  obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hfv
  obtain ⟨e1, he1, hw1⟩ := ConLecheX86.Prove.Store.node?_eq_some (node_of_viewE hv')
  obtain ⟨e2, he2, -⟩ := ConLecheX86.Prove.Store.node?_eq_some (node_of_viewE hv)
  have := hwf.apart f e1 h e2 he1 he2 hf
  have := ConLecheX86.Prove.Store.two_le_words e1.node
  simp only [Handle] at *
  omega

end Readers

/-! ## The model: one field of `classFieldsAgree` -/

section FModel

variable (T : TierI)

/-- A strip of `k` pis from a live node: `k` domains, each live, and a live body. -/
theorem stripP_facts {st : Store} (hwf : st.WF) :
    ∀ (k : Nat) {h : Handle}, (st.viewE? h).isSome = true → ∀ {ds : List Handle} {b : Handle},
      G0.StripModel.stripP st 7 k h = some (ds, b) → ds.length = k ∧ (∀ d ∈ ds, (st.viewE? d).isSome = true)
  | 0, h, _, ds, b, hp => by
    simp only [G0.StripModel.stripP, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, -⟩ := hp
    exact ⟨rfl, fun d hd => absurd hd (List.not_mem_nil)⟩
  | k + 1, h, hh, ds, b, hp => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hh
    cases hb : G0.StripModel.bindT 7 v with
    | none => rw [G0.StripModel.stripP_ne hv hb] at hp; cases hp
    | some tb =>
      obtain ⟨t, b'⟩ := tb
      rw [G0.StripModel.stripP_bind hv hb] at hp
      have hpi : v = .forallE t b' := by
        rcases G0.StripModel.bindT_some hb with rfl | rfl
        · simp [G0.StripModel.bindT] at hb
        · rfl
      subst hpi
      have hk := ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inr rfl))
      cases hq : G0.StripModel.stripP st 7 k b' with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp
        simp only [Option.map_some, Option.some.injEq] at hp
        obtain ⟨hl, hlive⟩ := stripP_facts hwf k hk.2.1 (ds := q.1) (b := q.2) (by rw [hq])
        simp only [Prod.mk.injEq] at hp
        obtain ⟨rfl, -⟩ := hp
        refine ⟨by simp [hl], ?_⟩
        intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hk.1
        · exact hlive d hd

end FModel

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

/-! ## The arena's words of an fvar node -/

theorem fvar_idx_lt' {st : Store} (hwf : st.WF) {h i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    i < 2 ^ 32 := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have := hwf.fits h ent he
  rw [hn] at this
  simpa [Node.fits] using this

theorem tag_fvar_iff (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) = 2 ↔ ∃ j ty, v = .fvar j ty := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

theorem tag_const_iff (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) = 4 ↔ ∃ n us, v = .const n us := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

/-! ## The read-only views are plain -/

variable [XHost]

theorem ro_ShapeRO (pA : BitVec 64) (hdr mw : List (BitVec 64)) : ROPlain (ShapeRO pA hdr mw) :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.pointsToWords64RO _ _))

theorem ro_CsRO (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (CsRO C cs Loc) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.pointsToWords64RO _ _)

theorem ro_TmajROw (a : BitVec 64) (M : TargetMajor) (tm : List (BitVec 64))
    (Loc : BitVec 64 → List Handle → Prop) : ROPlain (TmajROw a M tm Loc) :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj ((ro_HsRO _ _).sepConj
    ((ro_HsRO _ _).sepConj ((ro_CsRO _ _ _).sepConj (ro_NfsTblRO _ _)))))

theorem ro_TmajRO (a : BitVec 64) (M : TargetMajor) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (TmajRO a M Loc) :=
  ROPlain.sepExists fun _ => ro_TmajROw _ _ _ _

theorem ro_msRO (Loc : BitVec 64 → List Handle → Prop) : ∀ (a : BitVec 64) (ms : List TargetMajor),
    ROPlain (msRO a ms Loc)
  | _, [] => by simp only [msRO]; exact ROPlain.emp
  | a, M :: ms => by simp only [msRO]; exact (ro_TmajRO _ _ _).sepConj (ro_msRO Loc _ ms)

theorem ro_cells (c : Cx) : ROPlain c.cells :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj ((ro_ShapeRO _ _ _).sepConj
    ((ro_HsRO _ _).sepConj ((ro_msRO _ _ _).sepConj ((ro_HsRO _ _).sepConj ((ro_NfsTblRO _ _).sepConj
      (ROPlain.pointsToWords64RO _ _)))))))

/-- **The TMAJ of class `t` in an MS**, at `a + 64 t` (the rest of the MS beside it). -/
theorem msRO_at (Loc : BitVec 64 → List Handle → Prop) : ∀ (ms : List TargetMajor) (a : BitVec 64) (t : Nat)
    (ht : t < ms.length), ∃ X, msRO a ms Loc ⊢ TmajRO (a + BitVec.ofNat 64 (64 * t)) ms[t] Loc ∗ X
  | [], _, _, ht => absurd ht (Nat.not_lt_zero _)
  | M :: ms, a, 0, _ => ⟨msRO (a + 64#64) ms Loc, by
      simp only [msRO, List.getElem_cons_zero, Nat.mul_zero]
      rw [show a + BitVec.ofNat 64 0 = a by simp]
      exact entails_refl _⟩
  | M :: ms, a, t + 1, ht => by
      obtain ⟨X, hX⟩ := msRO_at Loc ms (a + 64#64) t (by simpa using ht)
      refine ⟨TmajRO a M Loc ∗ X, ?_⟩
      simp only [msRO, List.getElem_cons_succ]
      rw [show a + 64#64 + BitVec.ofNat 64 (64 * t) = a + BitVec.ofNat 64 (64 * (t + 1)) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at hX
      refine entails_trans (sepConj_mono_right hX) ?_
      xent

/-- The read copies of the CX words, the KIND words and the fvs cells (opened). -/
theorem fa_reads {c : Cx} {F : SepProp} {m : Mem 64} (h : m ⊨ c.cells ∗ F) :
    ∃ vs : List (BitVec 32), (vs.map BitVec.toNat = c.fvs ∧ RdOK (cxFvs c.cw) (4 * vs.length) ∧
      RdOK c.cx (8 * c.cw.length) ∧ RdOK (cxKinds c.cw) (8 * c.kinds.length)) ∧
      m ⊨ ((c.cx ↦₆₄ᵣ* c.cw) ∗ (cxKinds c.cw ↦₆₄ᵣ* c.kinds.map kindWord) ∗ (cxFvs c.cw ↦₃₂ᵣ* vs)) ∗
        (c.cells ∗ F) := by
  have h1 : m ⊨ c.cells ∗ (c.cells ∗ F) := sat_dup (ro_cells c) h
  have h2 : m ⊨ (⌜RdOK c.cx (8 * c.cw.length) ∧ RdOK (cxKinds c.cw) (8 * c.kinds.length)⌝ ∗
      ((c.cx ↦₆₄ᵣ* c.cw) ∗ (cxKinds c.cw ↦₆₄ᵣ* c.kinds.map kindWord) ∗ HsRO (cxFvs c.cw) c.fvs)) ∗
      ((ShapeRO (cxP c.cw) c.hdr c.mws ∗ HsRO (cxFT c.cw) c.formerTys ∗ msRO (cxMS c.cw) c.ms ∗
        NfsTblRO (cxEs c.cw) c.es) ∗ (c.cells ∗ F)) :=
    Satisfies.mono (by simp only [Cx.cells]; xent) h1
  have h3 := sat_drop (ShapeRO (cxP c.cw) c.hdr c.mws ∗ HsRO (cxFT c.cw) c.formerTys ∗ msRO (cxMS c.cw) c.ms ∗
    NfsTblRO (cxEs c.cw) c.es) h2 (by xent)
  rw [sepConj_assoc] at h3
  obtain ⟨⟨hrc, hrk⟩, h3⟩ := sat_pure_l h3
  have h4 : m ⊨ HsRO (cxFvs c.cw) c.fvs ∗ (((c.cx ↦₆₄ᵣ* c.cw) ∗ (cxKinds c.cw ↦₆₄ᵣ* c.kinds.map kindWord)) ∗
      (c.cells ∗ F)) := Satisfies.mono (by xent) h3
  simp only [HsRO] at h4
  obtain ⟨vs, h5⟩ := sat_ex_l h4
  rw [sepConj_assoc] at h5
  obtain ⟨⟨hvs, hrf⟩, h5⟩ := sat_pure_l h5
  exact ⟨vs, ⟨hvs, hrf, hrc, hrk⟩, Satisfies.mono (by xent) h5⟩

/-- **A read copy of the TMAJ of class `t`** from the CX's MS (its words besides, read-only). -/
theorem tmaj_copy {c : Cx} {F : SepProp} {m : Mem 64} {t : Nat} (ht : t < c.ms.length) (h : m ⊨ c.cells ∗ F) :
    ∃ tm : List (BitVec 64), (TmOK c.ms[t] tm ∧ RdOK (cxMS c.cw + BitVec.ofNat 64 (64 * t)) 64) ∧
      m ⊨ ((cxMS c.cw + BitVec.ofNat 64 (64 * t)) ↦₆₄ᵣ* tm) ∗
        (TmajROw (cxMS c.cw + BitVec.ofNat 64 (64 * t)) c.ms[t] tm ∗ (c.cells ∗ F)) := by
  have h1 : m ⊨ c.cells ∗ (c.cells ∗ F) := sat_dup (ro_cells c) h
  obtain ⟨X, hX⟩ := msRO_at (fun _ _ => True) c.ms (cxMS c.cw) t ht
  have hsplit : c.cells ⊢ msRO (cxMS c.cw) c.ms ∗
      (⌜RdOK c.cx (8 * c.cw.length) ∧ RdOK (cxKinds c.cw) (8 * c.kinds.length)⌝ ∗
        (c.cx ↦₆₄ᵣ* c.cw) ∗ ShapeRO (cxP c.cw) c.hdr c.mws ∗ HsRO (cxFT c.cw) c.formerTys ∗
        HsRO (cxFvs c.cw) c.fvs ∗ NfsTblRO (cxEs c.cw) c.es ∗ (cxKinds c.cw ↦₆₄ᵣ* c.kinds.map kindWord)) := by
    simp only [Cx.cells]; xent
  have h2 := Satisfies.mono (sepConj_mono_left (entails_trans hsplit (sepConj_mono_left hX))) h1
  have h3 := sat_drop (X ∗ (⌜RdOK c.cx (8 * c.cw.length) ∧ RdOK (cxKinds c.cw) (8 * c.kinds.length)⌝ ∗
        (c.cx ↦₆₄ᵣ* c.cw) ∗ ShapeRO (cxP c.cw) c.hdr c.mws ∗ HsRO (cxFT c.cw) c.formerTys ∗
        HsRO (cxFvs c.cw) c.fvs ∗ NfsTblRO (cxEs c.cw) c.es ∗ (cxKinds c.cw ↦₆₄ᵣ* c.kinds.map kindWord))) h2
    (show _ ⊢ _ ∗ (TmajRO (cxMS c.cw + BitVec.ofNat 64 (64 * t)) c.ms[t] (fun _ _ => True) ∗ (c.cells ∗ F)) by xent)
  simp only [TmajRO] at h3
  obtain ⟨tm, h4⟩ := sat_ex_l h3
  have h5 := sat_dup (ro_TmajROw _ _ _ _) h4
  have h6 : m ⊨ ⌜TmOK c.ms[t] tm ∧ RdOK (cxMS c.cw + BitVec.ofNat 64 (64 * t)) 64⌝ ∗
      (((cxMS c.cw + BitVec.ofNat 64 (64 * t)) ↦₆₄ᵣ* tm) ∗
        ((HsRO (tmDs tm) c.ms[t].ds ∗ HsRO (tmPfvs tm) c.ms[t].pfvs ∗ CsRO (tmCtors tm) c.ms[t].ctors ∗
          NfsTblRO (tmNfs tm) c.ms[t].nfs) ∗
        (TmajROw (cxMS c.cw + BitVec.ofNat 64 (64 * t)) c.ms[t] tm ∗ (c.cells ∗ F)))) :=
    Satisfies.mono (sepConj_mono_left (show TmajROw _ _ tm _ ⊢ _ by simp only [TmajROw]; xent)) h5 |>.mono
      (by xent)
  obtain ⟨hφ, h7⟩ := sat_pure_l h6
  refine ⟨tm, hφ, ?_⟩
  exact sat_drop (HsRO (tmDs tm) c.ms[t].ds ∗ HsRO (tmPfvs tm) c.ms[t].pfvs ∗ CsRO (tmCtors tm) c.ms[t].ctors ∗
          NfsTblRO (tmNfs tm) c.ms[t].nfs) h7 (by xent)

/-- A read-only u64 list split after `i` words. -/
theorem words64RO_append (a : BitVec 64) (xs ys : List (BitVec 64)) :
    (a ↦₆₄ᵣ* (xs ++ ys)) = (a ↦₆₄ᵣ* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄ᵣ* ys) := by
  induction xs generalizing a with
  | nil => simp [emp_sepConj]
  | cons v xs ih =>
    simp only [List.cons_append, pointsToWords64RO_cons, List.length_cons, ih (a + 8#64), sepConj_assoc]
    rw [show a + 8#64 + BitVec.ofNat 64 (8 * xs.length) = a + BitVec.ofNat 64 (8 * (xs.length + 1)) by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]

theorem words64RO_drop (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i ≤ ws.length) :
    (a ↦₆₄ᵣ* ws) = (a ↦₆₄ᵣ* ws.take i) ∗ ((a + BitVec.ofNat 64 (8 * i)) ↦₆₄ᵣ* ws.drop i) := by
  conv => lhs; rw [← List.take_append_drop i ws]
  rw [words64RO_append, List.length_take, Nat.min_eq_left hi]

/-- Two owned regions never share a byte. -/
theorem region_share {m : Mem 64} {a b x : BitVec 64} {n k : Nat} {F : SepProp}
    (hm : m ⊨ memRegion a n ∗ (memRegion b k ∗ F)) (ha : InRegion a n x) (hb : InRegion b k x) : False := by
  obtain ⟨h, ⟨h1, h2, hd, rfl, ⟨f, hf⟩, ⟨h21, h22, -, rfl, ⟨g, hg⟩, -⟩⟩, -⟩ := hm
  have hf' : h1 = regionHeap a n f := hf
  have hg' : h21 = regionHeap b k g := hg
  subst hf' hg'
  have := hd.1 x
  simp only [Heap.CellDisjoint, regionHeap, Heap.union, ha, hb, ↓reduceIte, Option.some_or] at this
  rcases this with h | h | ⟨_, h, _⟩ <;> cases h

/-- **A strip's new top did not wrap**: the list's `r` bytes at `top`, the free room above the new top up to `lim`,
and any other 8 owned bytes at `x` cannot all be disjoint when `top + r` wraps past `2^64`. -/
theorem no_wrap {m : Mem 64} {top lim x : BitVec 64} {r : Nat} {F1 F2 F3 : SepProp} (hr : r < 2 ^ 64)
    (htl : top.toNat ≤ lim.toNat)
    (h12 : m ⊨ memRegion top r ∗ (memRegion (top + BitVec.ofNat 64 r)
      (lim.toNat - (top + BitVec.ofNat 64 r).toNat) ∗ F1))
    (h13 : m ⊨ memRegion top r ∗ (memRegion x 8 ∗ F2))
    (h23 : m ⊨ memRegion (top + BitVec.ofNat 64 r) (lim.toNat - (top + BitVec.ofNat 64 r).toNat) ∗
      (memRegion x 8 ∗ F3)) :
    top.toNat + r < 2 ^ 64 := by
  have ht := top.isLt
  have hl := lim.isLt
  have hx := x.isLt
  rcases Nat.lt_or_ge (top.toNat + r) (2 ^ 64) with hok | hw
  · exact hok
  exfalso
  have ht' : (top + BitVec.ofNat 64 r).toNat = top.toNat + r - 2 ^ 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases Nat.lt_or_ge top.toNat lim.toNat with hlt | hge
  · refine region_share h12 (x := top) ?_ ?_
    · simp only [InRegion, BitVec.sub_self, BitVec.toNat_zero]; omega
    · simp only [InRegion, BitVec.toNat_sub, ht']; omega
  · by_cases hd : (x - top).toNat < r
    · exact region_share h13 hd (by simp only [InRegion, BitVec.sub_self, BitVec.toNat_zero]; omega)
    · refine region_share h23 ?_ (x := x) (by simp only [InRegion, BitVec.sub_self, BitVec.toNat_zero]; omega)
      simp only [InRegion, BitVec.toNat_sub, ht'] at hd ⊢
      omega

end ConLecheX86.Prove.F11.G4T.FieldsAgree
