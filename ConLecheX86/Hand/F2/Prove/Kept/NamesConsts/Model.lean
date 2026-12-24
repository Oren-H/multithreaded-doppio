import ConLecheX86.Prove.Kept.ResWalkLemmas
import ConLecheX86.Hand.F2.Prove.F9.NamesConstsC
import ConLecheX86.Hand.F2.Compose.Bridge.KeptMark
import ConLecheX86.Hand.Lp.Walk

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.Kept.Fresh

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

variable {st : Store} {V : EnvV} {lN : Bool} {lS : Bool × Bool}

/-- What a walk from `vis` that ends at `vis1` with the answer `b` leaves. -/
structure CrLeft (st : Store) (V : EnvV) (lN : Bool) (lS : Bool × Bool) (h : Handle) (vis : HSet) (b : Bool) (vis1 : HSet) : Prop where
  mono : ∀ y : Handle, vis.contains y = true → vis1.contains y = true
  low : ∀ y : Handle, vis1.contains y = true → vis.contains y = true ∨ y ≤ h
  yes : b = true → vis1.contains h = true
  no : b = false → vis.contains h = false ∧ crGo st V lN lS {} h vis1 = some (false, vis1)

/-- **A part of a walk** over nodes below `n`: what it leaves, and what it says when it is begun again. -/
structure SeqOK (n : Handle) (k : HSet → Option (Bool × HSet)) : Prop where
  mono : ∀ {vis b vis1}, k vis = some (b, vis1) → ∀ y : Handle, vis.contains y = true → vis1.contains y = true
  low : ∀ {vis b vis1}, k vis = some (b, vis1) → ∀ y : Handle, vis1.contains y = true → vis.contains y = true ∨ y < n
  no : ∀ {vis vis1}, k vis = some (false, vis1) → k vis1 = some (false, vis1)
  yes : ∀ {vis vis1}, k vis = some (true, vis1) → ∀ vis2 : HSet, (∀ y : Handle, vis1.contains y = true → vis2.contains y = true) → k vis2 = some (true, vis2)

/-- A part that asks no node. -/
theorem SeqOK.leaf (n : Handle) (p : Bool) : SeqOK n fun vis => if p then some (true, vis) else some (false, vis) := by
  cases p
  · refine ⟨fun h y hy => ?_, fun h y hy => ?_, fun h => ?_, fun h => ?_⟩ <;> simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
    · obtain ⟨-, rfl⟩ := h; exact hy
    · obtain ⟨-, rfl⟩ := h; exact .inl hy
    · rfl
    · exact h.1.elim
  · refine ⟨fun h y hy => ?_, fun h y hy => ?_, fun h => ?_, fun h vis2 _ => rfl⟩ <;> simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
    · obtain ⟨-, rfl⟩ := h; exact hy
    · obtain ⟨-, rfl⟩ := h; exact .inl hy
    · cases h.1

/-- One child. -/
theorem SeqOK.kid {n c : Handle} (hc : c < n) (h : ∀ vis b vis1, crGo st V lN lS {} c vis = some (b, vis1) → CrLeft st V lN lS c vis b vis1) : SeqOK n (crGo st V lN lS {} c) :=
  ⟨fun hr => (h _ _ _ hr).mono, fun hr y hy => ((h _ _ _ hr).low y hy).imp id fun hle => Nat.lt_of_le_of_lt hle hc, fun hr => ((h _ _ _ hr).no rfl).2,
    fun hr _ hsub => crGo_vis (hsub _ ((h _ _ _ hr).yes rfl))⟩

/-- Two parts, one after the other. -/
theorem SeqOK.seq {n : Handle} {k1 k2 : HSet → Option (Bool × HSet)} (h1 : SeqOK n k1) (h2 : SeqOK n k2) : SeqOK n fun vis => seqW (k1 vis) k2 := by
  have split : ∀ {vis b vis1}, seqW (k1 vis) k2 = some (b, vis1) → (k1 vis = some (false, vis1) ∧ b = false) ∨ ∃ v1, k1 vis = some (true, v1) ∧ k2 v1 = some (b, vis1) := by
    intro vis b vis1 h
    cases hr : k1 vis with
    | none => rw [hr] at h; cases h
    | some p =>
      obtain ⟨b1, v1⟩ := p
      rw [hr] at h
      cases b1
      · rw [seqW_false] at h
        cases h
        exact .inl ⟨rfl, rfl⟩
      · rw [seqW_true] at h
        exact .inr ⟨v1, rfl, h⟩
  refine ⟨fun h y hy => ?_, fun h y hy => ?_, fun h => ?_, fun h vis2 hsub => ?_⟩
  · rcases split h with ⟨g, -⟩ | ⟨v1, g1, g2⟩
    · exact h1.mono g y hy
    · exact h2.mono g2 y (h1.mono g1 y hy)
  · rcases split h with ⟨g, -⟩ | ⟨v1, g1, g2⟩
    · exact h1.low g y hy
    · rcases h2.low g2 y hy with hy' | hy'
      · exact h1.low g1 y hy'
      · exact .inr hy'
  · rcases split h with ⟨g, -⟩ | ⟨v1, g1, g2⟩
    · show seqW (k1 _) k2 = _
      rw [h1.no g, seqW_false]
    · show seqW (k1 _) k2 = _
      rw [h1.yes g1 _ (h2.mono g2), seqW_true]
      exact h2.no g2
  · rcases split h with ⟨-, hb⟩ | ⟨v1, g1, g2⟩
    · cases hb
    · show seqW (k1 vis2) k2 = _
      rw [h1.yes g1 vis2 fun y hy => hsub y (h2.mono g2 y hy), seqW_true]
      exact h2.yes g2 vis2 hsub

/-- **A node** whose parts are walked and which is then marked. -/
theorem CrLeft.node {h : Handle} {k : HSet → Option (Bool × HSet)} (hk : SeqOK h k)
    (he : ∀ vis : HSet, vis.contains h = false → crGo st V lN lS {} h vis = seqW (k vis) fun vis => some (true, vis.insert h)) {vis : HSet} {b : Bool} {vis1 : HSet}
    (hr : crGo st V lN lS {} h vis = some (b, vis1)) : CrLeft st V lN lS h vis b vis1 := by
  cases hn : vis.contains h
  · rw [he vis hn] at hr
    cases hkv : k vis with
    | none => rw [hkv] at hr; cases hr
    | some p =>
      obtain ⟨b1, v1⟩ := p
      rw [hkv] at hr
      cases b1
      · rw [seqW_false] at hr
        cases hr
        have hn1 : vis1.contains h = false := by
          cases hc : vis1.contains h
          · rfl
          · rcases hk.low hkv h hc with h1 | h1
            · rw [hn] at h1; cases h1
            · exact absurd h1 (Nat.lt_irrefl _)
        exact ⟨hk.mono hkv, fun y hy => (hk.low hkv y hy).imp id Nat.le_of_lt, fun h => (by cases h), fun _ => ⟨hn, by rw [he vis1 hn1, hk.no hkv, seqW_false]⟩⟩
      · rw [seqW_true] at hr
        cases hr
        refine ⟨fun y hy => ?_, fun y hy => ?_, fun _ => ?_, fun h => (by cases h)⟩
        · rw [Std.HashSet.contains_insert, hk.mono hkv y hy, Bool.or_true]
        · rw [Std.HashSet.contains_insert, Bool.or_eq_true] at hy
          rcases hy with hy | hy
          · exact .inr (Nat.le_of_eq (beq_iff_eq.mp hy).symm)
          · exact (hk.low hkv y hy).imp id Nat.le_of_lt
        · rw [Std.HashSet.contains_insert_self]
  · rw [crGo_vis hn] at hr
    cases hr
    exact ⟨fun y hy => hy, fun y hy => .inl hy, fun _ => hn, fun h => (by cases h)⟩

theorem seqW_assoc {σ : Type} (r : Option (Bool × σ)) (k1 k2 : σ → Option (Bool × σ)) : seqW (seqW r k1) k2 = seqW r fun v => seqW (k1 v) k2 := by
  rcases r with _ | ⟨_ | _, _⟩ <;> rfl

/-- **What a walk leaves**, at an expression. -/
theorem crGo_left : ∀ (h : Handle), (st.decodeE h).isSome = true → ∀ (vis : HSet) (b : Bool) (vis1 : HSet), crGo st V lN lS {} h vis = some (b, vis1) → CrLeft st V lN lS h vis b vis1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro hd vis b vis1 hr
    obtain ⟨v, hv⟩ := viewE_of_decodeE hd
    have kid : ∀ {c : Handle}, c < h → (st.decodeE c).isSome = true → SeqOK h (crGo st V lN lS {} c) := fun hc hdc => SeqOK.kid hc (ih _ hc hdc)
    have leaf : ∀ (p : Bool), (∀ vis : HSet, vis.contains h = false → crGo st V lN lS {} h vis = if p then some (true, vis.insert h) else some (false, vis)) → CrLeft st V lN lS h vis b vis1 := by
      intro p hp
      refine CrLeft.node (SeqOK.leaf h p) (fun vis hn => ?_) hr
      rw [hp vis hn]
      cases p <;> rfl
    have two : ∀ f a, Bin v f a → CrLeft st V lN lS h vis b vis1 := by
      intro f a hb
      obtain ⟨hf, ha, hdf, hda⟩ := dec_bin hv hb hd
      exact CrLeft.node ((kid hf hdf).seq (kid ha hda)) (fun vis hn => by rw [crGo_bin hn hv hb hf ha, seqW_assoc]) hr
    cases v with
    | bvar i => exact leaf true fun vis hn => crGo_bvar hn hv
    | sort u => exact leaf true fun vis hn => crGo_sort hn hv
    | natLit w => exact leaf lN fun vis hn => crGo_nat hn hv
    | strLit w => exact leaf (litFlagAt lS w) fun vis hn => crGo_str hn hv
    | const c us => exact leaf (V.findV st c).isSome fun vis hn => crGo_const hn hv
    | fvar i ty =>
      obtain ⟨hty, hdt⟩ := dec_fvar hv hd
      exact CrLeft.node (kid hty hdt) (fun vis hn => crGo_fvar hn hv hty) hr
    | app f a => exact two f a (.inl rfl)
    | lam f a => exact two f a (.inr (.inl rfl))
    | forallE f a => exact two f a (.inr (.inr rfl))
    | letE ty w b =>
      obtain ⟨h1, h2, h3, d1, d2, d3⟩ := dec_let hv hd
      exact CrLeft.node ((kid h1 d1).seq ((kid h2 d2).seq (kid h3 d3))) (fun vis hn => by rw [crGo_let hn hv h1 h2 h3, seqW_assoc]; simp only [seqW_assoc]) hr
    | proj sn i e =>
      obtain ⟨he, hsn, hdn, hde⟩ := dec_proj hv hd
      refine CrLeft.node ((SeqOK.leaf h (V.findV st sn).isSome).seq (kid he hde)) (fun vis hn => ?_) hr
      rw [crGo_proj hn hv he, seqW_assoc]
      cases (V.findV st sn).isSome <;> rfl

/-- **The walk begun again from its own marks**: the same answer, no further mark. -/
theorem crGo_again {h : Handle} (hd : (st.decodeE h).isSome = true) {vis : HSet} {b : Bool} {vis1 : HSet} (hr : crGo st V lN lS {} h vis = some (b, vis1)) :
    crGo st V lN lS {} h vis1 = some (b, vis1) := by
  have hl := crGo_left h hd vis b vis1 hr
  cases b
  · exact (hl.no rfl).2
  · exact crGo_vis (hl.yes rfl)

/-! ## The questions behind the walk read no mark -/

theorem natLitH_res (r : HSet) (wk : Wk) : natLitH { st with res := r } V wk = natLitH st V wk := by
  with_unfolding_all rfl

theorem litFlagsH_res (r : HSet) (wk : Wk) : litFlagsH { st with res := r } V wk = litFlagsH st V wk := by
  with_unfolding_all rfl

theorem lpGoL_res (r : HSet) (ps : List Handle) : ∀ (h : Handle) (vis : HSet), lpGoL { st with res := r } ps h vis = lpGoL st ps h vis := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro vis
    rw [lpGoL, lpGoL]
    simp only [show Store.viewL? { st with res := r } h = st.viewL? h from rfl, show Store.hasLP { st with res := r } h = st.hasLP h from rfl]
    split
    · rfl
    · split
      · rfl
      · cases st.viewL? h with
        | none => rfl
        | some v => cases v <;> simp only [] <;> (repeat' split) <;> first | rfl | (simp (discharger := assumption) only [ih])

theorem lpGoLL_res (r : HSet) (ps : List Handle) : ∀ (us : List Handle) (vis : HSet), lpGoLL { st with res := r } ps us vis = lpGoLL st ps us vis
  | [], _ => rfl
  | u :: us, vis => by rw [lpGoLL, lpGoLL, lpGoL_res]; congr 1; funext v; exact lpGoLL_res r ps us v

theorem lpGoLs_res (r : HSet) (ps : List Handle) (h : Handle) (vis : HSet) : lpGoLs { st with res := r } ps h vis = lpGoLs st ps h vis := by
  unfold lpGoLs
  simp only [show Store.viewLs? { st with res := r } h = st.viewLs? h from rfl, show Store.hasLP { st with res := r } h = st.hasLP h from rfl, lpGoLL_res]

theorem lpGoE_res (r : HSet) (ps : List Handle) : ∀ (h : Handle) (vis : HSet), lpGoE { st with res := r } ps h vis = lpGoE st ps h vis := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro vis
    rw [lpGoE, lpGoE]
    simp only [show Store.viewE? { st with res := r } h = st.viewE? h from rfl, show Store.hasLP { st with res := r } h = st.hasLP h from rfl]
    split
    · rfl
    · split
      · rfl
      · cases st.viewE? h with
        | none => rfl
        | some v => cases v <;> simp only [lpGoL_res, lpGoLs_res] <;> (repeat' split) <;> first | rfl | (simp (discharger := assumption) only [ih])

theorem allLPDefinedH_res (r : HSet) (ps : List Handle) (h : Handle) : allLPDefinedH { st with res := r } ps h = allLPDefinedH st ps h := by
  unfold allLPDefinedH
  rw [lpGoE_res]
  rfl

/-- The constants' walk at the view `fe`, with its marks. -/
abbrev markAt (st : Store) (fe : EnvV) (h : Handle) : Option (Bool × Store) := resMarkH st fe (natLitH st fe fe.wk) (litFlagsH st fe fe.wk) h

/-- **What the answer `b` of `names_consts` says of the store `st'`** that it leaves. -/
structure NcStore (fe : EnvV) (st : Store) (lps : List Handle) (h : Handle) (b : Bool) (st' : Store) : Prop where
  yes : b = true → allLPDefinedH st lps h = some true ∧ markAt st fe h = some (true, st')
  no : b = false → st' = st ∨ (fe.ovl = [] ∧ ∃ r, markAt st fe h = some (r, st'))

/-- The marks of a run of `crGo` over the store without its marks. -/
theorem markAt_of {st : Store} {fe : EnvV} {h : Handle} (hV : fe.ovl = []) {b : Bool} {vis : HSet}
    (hr : crGo { st with res := {} } fe (natLitH st fe fe.wk) (litFlagsH st fe fe.wk) {} h st.res = some (b, vis)) : markAt st fe h = some (b, { st with res := vis }) := by
  unfold markAt resMarkH
  rw [show fe.ovl.isEmpty = true by rw [hV]; rfl]
  simp only [ite_true]
  rw [hr]
  rfl

/-- **The walk begun again from its own marks.** -/
theorem markAt_again {st : Store} {fe : EnvV} {h : Handle} (hd : (st.decodeE h).isSome = true) (hV : fe.ovl = []) {b : Bool} {st' : Store} (hr : markAt st fe h = some (b, st')) :
    markAt st' fe h = some (b, st') := by
  unfold markAt resMarkH at hr
  rw [show fe.ovl.isEmpty = true by rw [hV]; rfl] at hr
  simp only [ite_true] at hr
  obtain ⟨⟨b1, vis⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have h3 := crGo_again (st := { st with res := {} }) (by rw [ConLecheX86.Link.decodeE_res]; exact hd) h1
  have h4 := markAt_of (st := { st with res := vis }) (fe := fe) (h := h) hV (b := b1) (vis := vis) (by rw [natLitH_res, litFlagsH_res]; exact h3)
  exact h4

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

open ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.Arms (NcSays)

/-- **`NcSays` from the store**, for a core whose store is a field. -/
theorem ncSays_of {C : CoreI} {K : ColdI C} {fe : EnvV} (hA : ∀ st ps h, K.allLPDefinedH st ps h = allLPDefinedH st ps h) (h1 : ∀ c s, C.store (C.withStore c s) = s)
    (h2 : ∀ c s s', C.withStore (C.withStore c s) s' = C.withStore c s') (h3 : ∀ c, C.withStore c (C.store c) = c) {lps : List Handle} {e : Handle} {σ : DS C} {b : Bool} {st' : Store}
    (hd : ((C.store σ.core).decodeE e).isSome = true) (hs : NcStore fe (C.store σ.core) lps e b st') : NcSays C K fe lps e σ b { σ with core := C.withStore σ.core st' } := by
  refine ⟨⟨_, rfl⟩, fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨g1, g2⟩ := hs.yes hb
    refine ⟨by rw [hA]; exact g1, ?_⟩
    unfold liftC resolveAtR
    simp only [markAt] at g2
    simp only [g2]
  · rcases hs.no hb with rfl | ⟨hV, r, hr⟩
    · rw [h3]
      exact ⟨rfl, rfl⟩
    · have hst := ConLecheX86.F2.Compose.Bridge.KeptMark.mark_store hr
      have hr2 := markAt_again hd hV hr
      refine ⟨?_, ?_⟩
      · show K.allLPDefinedH (C.store (C.withStore σ.core st')) lps e = _
        rw [h1, hA, hA, hst, allLPDefinedH_res]
      · simp only [markAt] at hr hr2
        unfold liftC resolveAtR
        simp only [h1, hr, hr2]
        cases r
        · rfl
        · simp only [h2]

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts
