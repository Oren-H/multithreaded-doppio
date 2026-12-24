-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
module
public import ConLecheX86.M4a.NatPins
public import ConLecheX86.M4a.NoStr
public import ConLecheX86.M6.PinsGrows
public import ConLecheX86.M1.Link
public import ConLeche.Verify.BridgeWfImp
public import ConLeche.Verify.Cached.BridgeCS1

@[expose] public section

namespace ConLecheX86.Link.NatPins

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins

/-! ## `Grows` -/

/-- The store grows by interns of nodes whose children decode. -/
inductive Grows : Store → Store → Prop
  | refl (st : Store) : Grows st st
  | step {st st₁ st₂ : Store} {v : Node} {h : Handle} :
      st.KidsOK v → st.intern v = some (h, st₁) → Grows st₁ st₂ → Grows st st₂

theorem Grows.single {st st' : Store} {v : Node} {h : Handle} (hk : st.KidsOK v)
    (hi : st.intern v = some (h, st')) : Grows st st' :=
  .step hk hi (.refl _)

theorem Grows.trans {a b c : Store} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c := by
  induction h₁ with
  | refl => exact h₂
  | step hk hi _ ih => exact .step hk hi (ih h₂)

theorem Grows.wf_ext {st st' : Store} (hg : Grows st st') : st.WF → st'.WF ∧ Ext st st' := by
  induction hg with
  | refl => intro hwf; exact ⟨hwf, Ext.refl _⟩
  | step hk hi _ ih =>
    intro hwf
    obtain ⟨hwf₁, hx₁, -⟩ := intern_spec hwf hk hi
    obtain ⟨hwf₂, hx₂⟩ := ih hwf₁
    exact ⟨hwf₂, Ext.trans hx₁ hx₂⟩

/-! ## One intern step, per constructor: `Grows` and the decode -/

section MkGrows

variable {st st' : Store} {h : Handle}

theorem isSome_of_eq {α : Type} {o : Option α} {a : α} (h : o = some a) : o.isSome = true := by
  rw [h]; rfl

theorem mkApp_grows {f a : Handle} {ef ea : Expr} (hwf : st.WF) (hf : st.decodeE f = some ef)
    (ha : st.decodeE a = some ea) (hi : st.mkApp f a = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.app ef ea) :=
  ⟨.single (v := .e (.app f a)) ⟨isSome_of_eq hf, isSome_of_eq ha⟩ hi, (mkApp_spec hwf hf ha hi).2.2⟩

theorem mkLam_grows {ty b : Handle} {et eb : Expr} (hwf : st.WF) (ht : st.decodeE ty = some et)
    (hb : st.decodeE b = some eb) (hi : st.mkLam ty b = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.lam et eb) :=
  ⟨.single (v := .e (.lam ty b)) ⟨isSome_of_eq ht, isSome_of_eq hb⟩ hi, (mkLam_spec hwf ht hb hi).2.2⟩

theorem mkForallE_grows {ty b : Handle} {et eb : Expr} (hwf : st.WF) (ht : st.decodeE ty = some et)
    (hb : st.decodeE b = some eb) (hi : st.mkForallE ty b = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.forallE et eb) :=
  ⟨.single (v := .e (.forallE ty b)) ⟨isSome_of_eq ht, isSome_of_eq hb⟩ hi,
    (mkForallE_spec hwf ht hb hi).2.2⟩

theorem mkLetE_grows {ty v b : Handle} {et ev eb : Expr} (hwf : st.WF) (ht : st.decodeE ty = some et)
    (hv : st.decodeE v = some ev) (hb : st.decodeE b = some eb)
    (hi : st.mkLetE ty v b = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.letE et ev eb) :=
  ⟨.single (v := .e (.letE ty v b)) ⟨isSome_of_eq ht, isSome_of_eq hv, isSome_of_eq hb⟩ hi,
    (mkLetE_spec hwf ht hv hb hi).2.2⟩

theorem mkBVar_grows {i : Nat} (hwf : st.WF) (hi : st.mkBVar i = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.bvar i) :=
  ⟨.single (v := .e (.bvar i)) trivial hi, (mkBVar_spec hwf hi).2.2⟩

theorem mkFVar_grows {idx : Nat} {ty : Handle} {et : Expr} (hctx : st.ctx = []) (hwf : st.WF) (ht : st.decodeE ty = some et)
    (hi : st.mkFVar idx ty = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.fvar idx et) :=
  ⟨.single (v := .e (.fvar idx ty)) (isSome_of_eq ht) (mkFVar_ok hi).2, (mkFVar_spec hctx hwf ht hi).2.2⟩

theorem isVarAs_dec {i : Nat} {ty h : Handle} {et : Expr} (hwf : st.WF) (ht : st.decodeE ty = some et)
    (hi : isVarAs st i ty h = true) : st.decodeE h = some (.fvar i et) := by
  unfold isVarAs at hi
  split at hi
  · next j a hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    rw [decodeE_view_lt hv (hwf.kids_lt (node?_of_viewE hv))]
    simp only [ht, Option.map_some]
  · exact nomatch hi

/-- **The variable made for a number means that number**, in every open context. -/
theorem mkVarAs_grows {i : Nat} {ty : Handle} {et : Expr} (hwf : st.WF) (ht : st.decodeE ty = some et)
    (hi : mkVarAs st i ty = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.fvar i et) := by
  have made : ∀ {j : Nat}, st.mkFVar j ty = some (h, st') → (∀ h', Store.numIn st.ctx h' j = i) →
      Grows st st' ∧ st'.decodeE h = some (.fvar i et) := by
    intro j hj hn
    obtain ⟨-, hj⟩ := mkFVar_ok hj
    have hs := (internFVar_spec hwf ht hj).2.2
    rw [hn] at hs
    exact ⟨.single (v := .e (.fvar j ty)) (isSome_of_eq ht) hj, hs⟩
  unfold mkVarAs at hi
  split at hi
  · next hc => exact made hi (fun h' => by simp only [Store.numIn, hc.1, hc.2, if_true])
  · split at hi
    · next h1 => cases hi; exact ⟨.refl _, isVarAs_dec hwf ht h1⟩
    · split at hi
      · next h1 => cases hi; exact ⟨.refl _, isVarAs_dec hwf ht h1⟩
      · split at hi
        · next hc => exact made hi (fun h' => (Store.numIn_plain hc.1).trans hc.2)
        · exact nomatch hi

/-- **A variable that decodes is found**, in every open context. -/
theorem mkVarAs_hit {i : Nat} {ty h : Handle} {et : Expr} (hwf : st.WF) (ht : st.decodeE ty = some et)
    (hd : st.decodeE h = some (.fvar i et)) : mkVarAs st i ty = some (h, st) := by
  obtain ⟨j, a, hij, hv, -, ha⟩ := decodeE_fvar_inv hd
  cases decodeE_inj hwf ha ht
  have hself : isVarAs st i ty h = true := by
    unfold isVarAs; rw [hv]; simp only [beq_self_eq_true, Bool.true_and, beq_iff_eq]; exact hij.symm
  have hpos := viewE_pos hwf hv
  have hmake : j < 2 ^ 29 → st.mkFVar j ty = some (h, st) := by
    intro hj
    rw [mkFVar_eq hj]
    have hx : st.index[Node.e (.fvar j ty)]? = some h := (hwf.index _ h).2 (node?_of_viewE hv)
    show st.intern (.e (.fvar j ty)) = _
    unfold Store.intern; rw [hx]
  have same : ∀ {h'}, isVarAs st i ty h' = true → (some (h', st) : Option (Handle × Store)) = some (h, st) := by
    intro h' h1
    rw [decodeE_inj hwf (isVarAs_dec hwf ht h1) hd]
  unfold mkVarAs
  by_cases hj : j < 2 ^ 29
  · by_cases h0 : st.ctx[j]?.getD 0 = 0
    · have e : i = j := by rw [hij]; simp only [Store.numIn, hj, h0, if_true]
      subst e
      rw [if_pos ⟨hj, h0⟩]
      exact hmake hj
    · have e : i = 2 ^ 29 + (st.ctx.length + (2 * j + 1)) := by rw [hij]; simp only [Store.numIn, hj, h0, if_true, if_false]
      rw [if_neg (by omega)]
      split
      · next h1 => exact same h1
      · split
        · next h1 => exact same h1
        · have e2 : (i - 2 ^ 29 - st.ctx.length) / 2 = j := by omega
          rw [e2, if_pos ⟨hj, (Store.numIn_plain hj).trans hij.symm⟩]
          exact hmake hj
  · cases hp : st.ctx.idxOf? h with
    | some p =>
      have e : i = p := by rw [hij]; simp only [Store.numIn, hj, if_false, hp]
      subst e
      have hc : st.ctx[i]?.getD 0 = h := by
        rw [List.idxOf?_eq_some_iff] at hp
        obtain ⟨hlt, hx, -⟩ := hp
        simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
        simpa using hx
      rw [hc, if_neg (fun hx => Nat.ne_of_gt hpos hx.2), if_pos hself]
    | none =>
      have e : i = 2 ^ 29 + (st.ctx.length + 2 * h) := by rw [hij]; simp only [Store.numIn, hj, if_false, hp]
      rw [if_neg (by omega)]
      split
      · next h1 => exact same h1
      · have e2 : (i - 2 ^ 29 - st.ctx.length) / 2 = h := by show @Eq Nat _ _; omega
        rw [e2, if_pos hself]

theorem mkSort_grows {u : Handle} {lu : Level} (hwf : st.WF) (hu : st.decodeL u = some lu)
    (hi : st.mkSort u = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.sort lu) :=
  ⟨.single (v := .e (.sort u)) (isSome_of_eq hu) hi, (mkSort_spec hwf hu hi).2.2⟩

theorem mkConst_grows {n us : Handle} {nn : Name} {lus : List Level} (hwf : st.WF)
    (hn : st.decodeN n = some nn) (hus : st.decodeLs us = some lus)
    (hi : st.mkConst n us = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.const nn lus) :=
  ⟨.single (v := .e (.const n us)) ⟨isSome_of_eq hn, isSome_of_eq hus⟩ hi,
    (mkConst_spec hwf hn hus hi).2.2⟩

theorem mkNatLit_grows {v : Nat} (hwf : st.WF) (hi : st.mkNatLit v = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.lit (.natVal v)) :=
  ⟨.single (v := .e (.natLit v)) trivial hi, (mkNatLit_spec hwf hi).2.2⟩

/-- A string literal's node over a string node has its kid. -/
theorem kidsOK_strLit {sh : Handle} {x : String} (hwf : st.WF) (hs : st.decodeS sh = some x) :
    st.KidsOK (.e (.strLit sh)) := by
  simp only [Store.KidsOK]
  split
  · rw [hs]; rfl
  · rename_i hm
    obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp (isSome_nodes_of_decodeS (c := sh) (by rw [hs]; rfl))
    exact absurd (Nat.lt_of_lt_of_le (hwf.lt_top he) (Nat.le_trans hwf.top_le hwf.cap_le)) hm

/-- A byte array literal's node over a bytes node has its kid. -/
theorem kidsOK_byteLit {bh : Handle} {b : ByteArray} (hb : st.decodeB bh = some b) :
    st.KidsOK (.e (.strLit (bh + byteMark))) := by
  have hm : ¬ bh + byteMark < byteMark := Nat.not_lt.2 (Nat.le_add_left ..)
  simp only [Store.KidsOK, hm, ↓reduceIte, Nat.add_sub_cancel, hb, Option.isSome_some]

theorem mkStrLit_grows {sh : Handle} {x : String} (hwf : st.WF) (hs : st.decodeS sh = some x)
    (hi : st.mkStrLit sh = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.lit (.strVal x)) :=
  ⟨.single (v := .e (.strLit sh)) (kidsOK_strLit hwf hs) hi, (mkStrLit_spec hwf hs hi).2.2⟩

theorem mkByteLit_grows {bh : Handle} {b : ByteArray} (hwf : st.WF) (hb : st.decodeB bh = some b)
    (hi : st.mkByteLit bh = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.lit (.byteArrayVal b)) :=
  ⟨.single (v := .e (.strLit (bh + byteMark))) (kidsOK_byteLit hb) hi, (mkByteLit_spec hwf hb hi).2.2⟩

theorem mkProj_grows {sn e : Handle} {i : Nat} {nn : Name} {ee : Expr} (hwf : st.WF)
    (hn : st.decodeN sn = some nn) (he : st.decodeE e = some ee)
    (hi : st.mkProj sn i e = some (h, st')) :
    Grows st st' ∧ st'.decodeE h = some (.proj nn i ee) :=
  ⟨.single (v := .e (.proj sn i e)) ⟨isSome_of_eq hn, isSome_of_eq he⟩ hi,
    (mkProj_spec hwf hn he hi).2.2⟩

theorem mkLZero_grows (hwf : st.WF) (hi : st.mkLZero = some (h, st')) :
    Grows st st' ∧ st'.decodeL h = some .zero :=
  ⟨.single (v := .l .zero) trivial hi, (mkLZero_spec hwf hi).2.2⟩

theorem mkLSucc_grows {u : Handle} {lu : Level} (hwf : st.WF) (hu : st.decodeL u = some lu)
    (hi : st.mkLSucc u = some (h, st')) :
    Grows st st' ∧ st'.decodeL h = some (.succ lu) :=
  ⟨.single (v := .l (.succ u)) (isSome_of_eq hu) hi, (mkLSucc_spec hwf hu hi).2.2⟩

theorem mkLMax_grows {u v : Handle} {lu lv : Level} (hwf : st.WF) (hu : st.decodeL u = some lu)
    (hv : st.decodeL v = some lv) (hi : st.mkLMax u v = some (h, st')) :
    Grows st st' ∧ st'.decodeL h = some (.max lu lv) :=
  ⟨.single (v := .l (.max u v)) ⟨isSome_of_eq hu, isSome_of_eq hv⟩ hi, (mkLMax_spec hwf hu hv hi).2.2⟩

theorem mkLIMax_grows {u v : Handle} {lu lv : Level} (hwf : st.WF) (hu : st.decodeL u = some lu)
    (hv : st.decodeL v = some lv) (hi : st.mkLIMax u v = some (h, st')) :
    Grows st st' ∧ st'.decodeL h = some (.imax lu lv) :=
  ⟨.single (v := .l (.imax u v)) ⟨isSome_of_eq hu, isSome_of_eq hv⟩ hi,
    (mkLIMax_spec hwf hu hv hi).2.2⟩

theorem mkLParam_grows {n : Handle} {nn : Name} (hwf : st.WF) (hn : st.decodeN n = some nn)
    (hi : st.mkLParam n = some (h, st')) :
    Grows st st' ∧ st'.decodeL h = some (.param nn) :=
  ⟨.single (v := .l (.param n)) (isSome_of_eq hn) hi, (mkLParam_spec hwf hn hi).2.2⟩

theorem mkNAnon_grows (hwf : st.WF) (hi : st.mkNAnon = some (h, st')) :
    Grows st st' ∧ st'.decodeN h = some .anonymous :=
  ⟨.single (v := .n .anonymous) trivial hi, (mkNAnon_spec hwf hi).2.2⟩

theorem mkNStr_grows {p x : Handle} {np : Name} {sx : String} (hwf : st.WF)
    (hp : st.decodeN p = some np) (hx : st.decodeS x = some sx) (hi : st.mkNStr p x = some (h, st')) :
    Grows st st' ∧ st'.decodeN h = some (.str np sx) :=
  ⟨.single (v := .n (.str p x)) ⟨isSome_of_eq hp, isSome_of_eq hx⟩ hi, (mkNStr_spec hwf hp hx hi).2.2⟩

theorem mkNNum_grows {p : Handle} {k : Nat} {np : Name} (hwf : st.WF) (hp : st.decodeN p = some np)
    (hi : st.mkNNum p k = some (h, st')) :
    Grows st st' ∧ st'.decodeN h = some (.num np k) :=
  ⟨.single (v := .n (.num p k)) (isSome_of_eq hp) hi, (mkNNum_spec hwf hp hi).2.2⟩

theorem internS_grows {x : String} (hwf : st.WF) (hi : st.internS x = some (h, st')) :
    Grows st st' ∧ st'.decodeS h = some x :=
  ⟨.single (v := .s x) trivial hi, (internS_spec hwf hi).2.2⟩

theorem internB_grows {b : ByteArray} (hwf : st.WF) (hi : st.internB b = some (h, st')) :
    Grows st st' ∧ st'.decodeB h = some b := by
  refine ⟨.single (v := bytesNode b) ?_ hi, (internB_spec hwf hi).2.2⟩
  rcases bytesNode_cases b with ⟨s, -, h⟩ | ⟨-, h⟩ <;> rw [h] <;> trivial

theorem decodeLList_ext {st st' : Store} (hx : Ext st st') :
    ∀ {hs : List Handle} {us : List Level}, st.decodeLList hs = some us → st'.decodeLList hs = some us
  | [], _, h => h
  | u :: hs, us, h => by
    simp only [decodeLList] at h ⊢
    cases hu : st.decodeL u with
    | none => rw [hu] at h; exact nomatch h
    | some lu =>
      cases hr : st.decodeLList hs with
      | none => rw [hu, hr] at h; exact nomatch h
      | some lr =>
        rw [hu, hr] at h
        rw [decodeL_ext hx hu, decodeLList_ext hx hr]
        exact h

theorem decodeLList_kids {st : Store} :
    ∀ {hs : List Handle} {us : List Level}, st.decodeLList hs = some us → ∀ u ∈ hs, (st.decodeL u).isSome
  | [], _, _, u, hu => absurd hu List.not_mem_nil
  | a :: hs, us, h, u, hu => by
    simp only [decodeLList] at h
    cases ha : st.decodeL a with
    | none => rw [ha] at h; exact nomatch h
    | some la =>
      cases hr : st.decodeLList hs with
      | none => rw [ha, hr] at h; exact nomatch h
      | some lr =>
        rcases List.mem_cons.mp hu with rfl | hu'
        · rw [ha]; rfl
        · exact decodeLList_kids hr u hu'

theorem internLs_grows {hs : List Handle} {lus : List Level} (hwf : st.WF)
    (hd : st.decodeLList hs = some lus) (hi : st.internLs hs = some (h, st')) :
    Grows st st' ∧ st'.decodeLs h = some lus :=
  ⟨.single (v := .ls hs) (decodeLList_kids hd) hi, (internLs_spec hwf hd hi).2.2⟩

end MkGrows

/-! ## Tree intern: names, levels, terms -/

/-- **`internNameT` interns the name**: the store grows, the handle decodes to it. -/
theorem internNameT_spec : ∀ (N : Name) {st st' : Store} {h : Handle}, st.WF →
    internNameT N st = some (h, st') → Grows st st' ∧ st'.decodeN h = some N
  | .anonymous, st, st', h, hwf, hi => by
    simp only [internNameT] at hi
    exact mkNAnon_grows hwf hi
  | .str p x, st, st', h, hwf, hi => by
    simp only [internNameT] at hi
    split at hi
    · next hp st₁ hip =>
      split at hi
      · next hx st₂ hix =>
        obtain ⟨g₁, d₁⟩ := internNameT_spec p hwf hip
        obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
        obtain ⟨g₂, d₂⟩ := internS_grows w₁ hix
        obtain ⟨w₂, e₂⟩ := g₂.wf_ext w₁
        obtain ⟨g₃, d₃⟩ := mkNStr_grows w₂ (decodeN_ext e₂ d₁) d₂ hi
        exact ⟨g₁.trans (g₂.trans g₃), d₃⟩
      · exact nomatch hi
    · exact nomatch hi
  | .num p k, st, st', h, hwf, hi => by
    simp only [internNameT] at hi
    split at hi
    · next hp st₁ hip =>
      obtain ⟨g₁, d₁⟩ := internNameT_spec p hwf hip
      obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
      obtain ⟨g₂, d₂⟩ := mkNNum_grows w₁ d₁ hi
      exact ⟨g₁.trans g₂, d₂⟩
    · exact nomatch hi

/-- **`internNamesT` interns the names**: the store grows, the handles decode to them. -/
theorem internNamesT_spec : ∀ (Ns : List Name) {st st' : Store} {hs : List Handle}, st.WF →
    internNamesT Ns st = some (hs, st') → Grows st st' ∧ st'.decNs hs = some Ns
  | [], st, st', hs, hwf, hi => by
    simp only [internNamesT, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨.refl _, rfl⟩
  | n :: Ns, st, st', hs, hwf, hi => by
    simp only [internNamesT] at hi
    split at hi
    · next h₁ st₁ hi₁ =>
      split at hi
      · next hs₁ st₂ hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨g₁, d₁⟩ := internNameT_spec n hwf hi₁
        obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
        obtain ⟨g₂, d₂⟩ := internNamesT_spec Ns w₁ hi₂
        obtain ⟨-, e₂⟩ := g₂.wf_ext w₁
        refine ⟨g₁.trans g₂, ?_⟩
        simp only [decNs, List.mapM_cons] at d₂ ⊢
        rw [decodeN_ext e₂ d₁, d₂]
        rfl
      · exact nomatch hi
    · exact nomatch hi

/-- **`internLevelT` interns the level.** -/
theorem internLevelT_spec : ∀ (u : Level) {st st' : Store} {h : Handle}, st.WF →
    internLevelT u st = some (h, st') → Grows st st' ∧ st'.decodeL h = some u
  | .zero, st, st', h, hwf, hi => by
    simp only [internLevelT] at hi
    exact mkLZero_grows hwf hi
  | .succ u, st, st', h, hwf, hi => by
    simp only [internLevelT] at hi
    split at hi
    · next hu st₁ hi₁ =>
      obtain ⟨g₁, d₁⟩ := internLevelT_spec u hwf hi₁
      obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
      obtain ⟨g₂, d₂⟩ := mkLSucc_grows w₁ d₁ hi
      exact ⟨g₁.trans g₂, d₂⟩
    · exact nomatch hi
  | .max u v, st, st', h, hwf, hi => by
    simp only [internLevelT] at hi
    split at hi
    · next hu st₁ hi₁ =>
      split at hi
      · next hv st₂ hi₂ =>
        obtain ⟨g₁, d₁⟩ := internLevelT_spec u hwf hi₁
        obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
        obtain ⟨g₂, d₂⟩ := internLevelT_spec v w₁ hi₂
        obtain ⟨w₂, e₂⟩ := g₂.wf_ext w₁
        obtain ⟨g₃, d₃⟩ := mkLMax_grows w₂ (decodeL_ext e₂ d₁) d₂ hi
        exact ⟨g₁.trans (g₂.trans g₃), d₃⟩
      · exact nomatch hi
    · exact nomatch hi
  | .imax u v, st, st', h, hwf, hi => by
    simp only [internLevelT] at hi
    split at hi
    · next hu st₁ hi₁ =>
      split at hi
      · next hv st₂ hi₂ =>
        obtain ⟨g₁, d₁⟩ := internLevelT_spec u hwf hi₁
        obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
        obtain ⟨g₂, d₂⟩ := internLevelT_spec v w₁ hi₂
        obtain ⟨w₂, e₂⟩ := g₂.wf_ext w₁
        obtain ⟨g₃, d₃⟩ := mkLIMax_grows w₂ (decodeL_ext e₂ d₁) d₂ hi
        exact ⟨g₁.trans (g₂.trans g₃), d₃⟩
      · exact nomatch hi
    · exact nomatch hi
  | .param n, st, st', h, hwf, hi => by
    simp only [internLevelT] at hi
    split at hi
    · next hn st₁ hi₁ =>
      obtain ⟨g₁, d₁⟩ := internNameT_spec n hwf hi₁
      obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
      obtain ⟨g₂, d₂⟩ := mkLParam_grows w₁ d₁ hi
      exact ⟨g₁.trans g₂, d₂⟩
    · exact nomatch hi

/-- **`internLevelsT` interns the levels** (each handle decodes to its level). -/
theorem internLevelsT_spec : ∀ (us : List Level) {st st' : Store} {hs : List Handle}, st.WF →
    internLevelsT us st = some (hs, st') → Grows st st' ∧ st'.decodeLList hs = some us
  | [], st, st', hs, hwf, hi => by
    simp only [internLevelsT, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨.refl _, rfl⟩
  | u :: us, st, st', hs, hwf, hi => by
    simp only [internLevelsT] at hi
    split at hi
    · next h₁ st₁ hi₁ =>
      split at hi
      · next hs₁ st₂ hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨g₁, d₁⟩ := internLevelT_spec u hwf hi₁
        obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
        obtain ⟨g₂, d₂⟩ := internLevelsT_spec us w₁ hi₂
        obtain ⟨-, e₂⟩ := g₂.wf_ext w₁
        refine ⟨g₁.trans g₂, ?_⟩
        simp only [decodeLList]
        rw [decodeL_ext e₂ d₁, d₂]
        rfl
      · exact nomatch hi
    · exact nomatch hi

/-- **`internLsT` interns the level list.** -/
theorem internLsT_spec {us : List Level} {st st' : Store} {h : Handle} (hwf : st.WF)
    (hi : internLsT us st = some (h, st')) : Grows st st' ∧ st'.decodeLs h = some us := by
  simp only [internLsT] at hi
  split at hi
  · next hs st₁ hi₁ =>
    obtain ⟨g₁, d₁⟩ := internLevelsT_spec us hwf hi₁
    obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
    obtain ⟨g₂, d₂⟩ := internLs_grows w₁ d₁ hi
    exact ⟨g₁.trans g₂, d₂⟩
  · exact nomatch hi

/-- The term intern's memo is sound: every entry's handle decodes to its key. -/
def EMemoOK (st : Store) (m : EMemo) : Prop :=
  ∀ (e : Expr) (h : Handle), m[e]? = some h → st.decodeE h = some e

theorem EMemoOK.empty (st : Store) : EMemoOK st {} := by
  intro e h he
  simp at he

theorem EMemoOK.ext {st st' : Store} {m : EMemo} (hx : Ext st st') (hm : EMemoOK st m) :
    EMemoOK st' m :=
  fun e h he => decodeE_ext hx (hm e h he)

theorem EMemoOK.insert {st : Store} {m : EMemo} {e : Expr} {h : Handle} (hm : EMemoOK st m)
    (hd : st.decodeE h = some e) : EMemoOK st (m.insert e h) := by
  intro e' h' he'
  rw [Std.HashMap.getElem?_insert] at he'
  split at he'
  · next heq =>
    cases he'
    rw [← eq_of_beq heq]
    exact hd
  · exact hm e' h' he'

/-- **`internExprGo` interns the term**: the store grows, the memo stays sound, the handle decodes to the
term. -/
theorem internExprGo_spec : ∀ (e : Expr) {st st' : Store} {m m' : EMemo} {h : Handle},
    st.ctx = [] → st.WF → EMemoOK st m → internExprGo e st m = some (h, st', m') →
    Grows st st' ∧ EMemoOK st' m' ∧ st'.decodeE h = some e
  | .bvar i, st, st', m, m', h, hctx, hwf, hm, hi => by
    simp only [internExprGo] at hi
    split at hi
    · next h₁ st₁ hi₁ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      obtain ⟨g, d⟩ := mkBVar_grows hwf hi₁
      exact ⟨g, hm.ext (g.wf_ext hwf).2, d⟩
    · exact nomatch hi
  | .fvar idx ty, st, st', m, m', h, hctx, hwf, hm, hi => by
    simp only [internExprGo] at hi
    split at hi
    · next hty st₁ m₁ hi₁ =>
      split at hi
      · next h₂ st₂ hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, rfl⟩ := hi
        obtain ⟨g₁, hm₁, d₁⟩ := internExprGo_spec ty hctx hwf hm hi₁
        obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
        obtain ⟨g₂, d₂⟩ := mkVarAs_grows w₁ d₁ hi₂
        exact ⟨g₁.trans g₂, hm₁.ext (g₂.wf_ext w₁).2, d₂⟩
      · exact nomatch hi
    · exact nomatch hi
  | .sort u, st, st', m, m', h, hctx, hwf, hm, hi => by
    simp only [internExprGo] at hi
    split at hi
    · next hu st₁ hi₁ =>
      split at hi
      · next h₂ st₂ hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, rfl⟩ := hi
        obtain ⟨g₁, d₁⟩ := internLevelT_spec u hwf hi₁
        obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
        obtain ⟨g₂, d₂⟩ := mkSort_grows w₁ d₁ hi₂
        exact ⟨g₁.trans g₂, hm.ext (g₁.trans g₂ |>.wf_ext hwf).2, d₂⟩
      · exact nomatch hi
    · exact nomatch hi
  | .const n us, st, st', m, m', h, hctx, hwf, hm, hi => by
    simp only [internExprGo] at hi
    split at hi
    · next hn st₁ hi₁ =>
      split at hi
      · next hus st₂ hi₂ =>
        split at hi
        · next h₃ st₃ hi₃ =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl, rfl⟩ := hi
          obtain ⟨g₁, d₁⟩ := internNameT_spec n hwf hi₁
          obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
          obtain ⟨g₂, d₂⟩ := internLsT_spec w₁ hi₂
          obtain ⟨w₂, e₂⟩ := g₂.wf_ext w₁
          obtain ⟨g₃, d₃⟩ := mkConst_grows w₂ (decodeN_ext e₂ d₁) d₂ hi₃
          have g := g₁.trans (g₂.trans g₃)
          exact ⟨g, hm.ext (g.wf_ext hwf).2, d₃⟩
        · exact nomatch hi
      · exact nomatch hi
    · exact nomatch hi
  | .lit (.natVal v), st, st', m, m', h, hctx, hwf, hm, hi => by
    simp only [internExprGo] at hi
    split at hi
    · next h₁ st₁ hi₁ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      obtain ⟨g, d⟩ := mkNatLit_grows hwf hi₁
      exact ⟨g, hm.ext (g.wf_ext hwf).2, d⟩
    · exact nomatch hi
  | .lit (.strVal x), st, st', m, m', h, hctx, hwf, hm, hi => by
    simp only [internExprGo] at hi
    split at hi
    · next hx st₁ hi₁ =>
      split at hi
      · next h₂ st₂ hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, rfl⟩ := hi
        obtain ⟨g₁, d₁⟩ := internS_grows hwf hi₁
        obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
        obtain ⟨g₂, d₂⟩ := mkStrLit_grows w₁ d₁ hi₂
        have g := g₁.trans g₂
        exact ⟨g, hm.ext (g.wf_ext hwf).2, d₂⟩
      · exact nomatch hi
    · exact nomatch hi
  | .lit (.byteArrayVal b), st, st', m, m', h, hctx, hwf, hm, hi => by
    simp only [internExprGo] at hi
    split at hi
    · next hx st₁ hi₁ =>
      split at hi
      · next h₂ st₂ hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, rfl⟩ := hi
        obtain ⟨g₁, d₁⟩ := internB_grows hwf hi₁
        obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
        obtain ⟨g₂, d₂⟩ := mkByteLit_grows w₁ d₁ hi₂
        have g := g₁.trans g₂
        exact ⟨g, hm.ext (g.wf_ext hwf).2, d₂⟩
      · exact nomatch hi
    · exact nomatch hi
  | .app f a, st, st', m, m', h, hctx, hwf, hm, hi => by
    simp only [internExprGo] at hi
    split at hi
    · next h₀ hm₀ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, hm _ _ hm₀⟩
    · split at hi
      · next hf st₁ m₁ hi₁ =>
        split at hi
        · next ha st₂ m₂ hi₂ =>
          split at hi
          · next h₃ st₃ hi₃ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            obtain ⟨g₁, hm₁, d₁⟩ := internExprGo_spec f hctx hwf hm hi₁
            obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
            obtain ⟨g₂, hm₂, d₂⟩ := internExprGo_spec a ((g₁.wf_ext hwf).2.ctx.trans hctx) w₁ hm₁ hi₂
            obtain ⟨w₂, e₂⟩ := g₂.wf_ext w₁
            obtain ⟨g₃, d₃⟩ := mkApp_grows w₂ (decodeE_ext e₂ d₁) d₂ hi₃
            obtain ⟨-, e₃⟩ := g₃.wf_ext w₂
            exact ⟨g₁.trans (g₂.trans g₃), (hm₂.ext e₃).insert d₃, d₃⟩
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
  | .lam ty b, st, st', m, m', h, hctx, hwf, hm, hi => by
    simp only [internExprGo] at hi
    split at hi
    · next h₀ hm₀ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, hm _ _ hm₀⟩
    · split at hi
      · next ht st₁ m₁ hi₁ =>
        split at hi
        · next hb st₂ m₂ hi₂ =>
          split at hi
          · next h₃ st₃ hi₃ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            obtain ⟨g₁, hm₁, d₁⟩ := internExprGo_spec ty hctx hwf hm hi₁
            obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
            obtain ⟨g₂, hm₂, d₂⟩ := internExprGo_spec b ((g₁.wf_ext hwf).2.ctx.trans hctx) w₁ hm₁ hi₂
            obtain ⟨w₂, e₂⟩ := g₂.wf_ext w₁
            obtain ⟨g₃, d₃⟩ := mkLam_grows w₂ (decodeE_ext e₂ d₁) d₂ hi₃
            obtain ⟨-, e₃⟩ := g₃.wf_ext w₂
            exact ⟨g₁.trans (g₂.trans g₃), (hm₂.ext e₃).insert d₃, d₃⟩
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
  | .forallE ty b, st, st', m, m', h, hctx, hwf, hm, hi => by
    simp only [internExprGo] at hi
    split at hi
    · next h₀ hm₀ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, hm _ _ hm₀⟩
    · split at hi
      · next ht st₁ m₁ hi₁ =>
        split at hi
        · next hb st₂ m₂ hi₂ =>
          split at hi
          · next h₃ st₃ hi₃ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            obtain ⟨g₁, hm₁, d₁⟩ := internExprGo_spec ty hctx hwf hm hi₁
            obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
            obtain ⟨g₂, hm₂, d₂⟩ := internExprGo_spec b ((g₁.wf_ext hwf).2.ctx.trans hctx) w₁ hm₁ hi₂
            obtain ⟨w₂, e₂⟩ := g₂.wf_ext w₁
            obtain ⟨g₃, d₃⟩ := mkForallE_grows w₂ (decodeE_ext e₂ d₁) d₂ hi₃
            obtain ⟨-, e₃⟩ := g₃.wf_ext w₂
            exact ⟨g₁.trans (g₂.trans g₃), (hm₂.ext e₃).insert d₃, d₃⟩
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
  | .letE ty v b, st, st', m, m', h, hctx, hwf, hm, hi => by
    simp only [internExprGo] at hi
    split at hi
    · next h₀ hm₀ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, hm _ _ hm₀⟩
    · split at hi
      · next ht st₁ m₁ hi₁ =>
        split at hi
        · next hv st₂ m₂ hi₂ =>
          split at hi
          · next hb st₃ m₃ hi₃ =>
            split at hi
            · next h₄ st₄ hi₄ =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hi
              obtain ⟨rfl, rfl, rfl⟩ := hi
              obtain ⟨g₁, hm₁, d₁⟩ := internExprGo_spec ty hctx hwf hm hi₁
              obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
              obtain ⟨g₂, hm₂, d₂⟩ := internExprGo_spec v ((g₁.wf_ext hwf).2.ctx.trans hctx) w₁ hm₁ hi₂
              obtain ⟨w₂, e₂⟩ := g₂.wf_ext w₁
              obtain ⟨g₃, hm₃, d₃⟩ := internExprGo_spec b ((g₂.wf_ext w₁).2.ctx.trans ((g₁.wf_ext hwf).2.ctx.trans hctx)) w₂ hm₂ hi₃
              obtain ⟨w₃, e₃⟩ := g₃.wf_ext w₂
              obtain ⟨g₄, d₄⟩ := mkLetE_grows w₃ (decodeE_ext (Ext.trans e₂ e₃) d₁)
                (decodeE_ext e₃ d₂) d₃ hi₄
              obtain ⟨-, e₄⟩ := g₄.wf_ext w₃
              exact ⟨g₁.trans (g₂.trans (g₃.trans g₄)), (hm₃.ext e₄).insert d₄, d₄⟩
            · exact nomatch hi
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
  | .proj sn i x, st, st', m, m', h, hctx, hwf, hm, hi => by
    simp only [internExprGo] at hi
    split at hi
    · next h₀ hm₀ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, hm _ _ hm₀⟩
    · split at hi
      · next hs st₁ hi₁ =>
        split at hi
        · next hx st₂ m₂ hi₂ =>
          split at hi
          · next h₃ st₃ hi₃ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            obtain ⟨g₁, d₁⟩ := internNameT_spec sn hwf hi₁
            obtain ⟨w₁, e₁⟩ := g₁.wf_ext hwf
            obtain ⟨g₂, hm₂, d₂⟩ := internExprGo_spec x ((g₁.wf_ext hwf).2.ctx.trans hctx) w₁ (hm.ext e₁) hi₂
            obtain ⟨w₂, e₂⟩ := g₂.wf_ext w₁
            obtain ⟨g₃, d₃⟩ := mkProj_grows w₂ (decodeN_ext e₂ d₁) d₂ hi₃
            obtain ⟨-, e₃⟩ := g₃.wf_ext w₂
            exact ⟨g₁.trans (g₂.trans g₃), (hm₂.ext e₃).insert d₃, d₃⟩
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi

/-- **`internExprT` interns the term** (`internExprT_spec`): the store grows, the handle decodes to it. -/
theorem internExprT_spec {e : Expr} {st st' : Store} {h : Handle} (hctx : st.ctx = []) (hwf : st.WF)
    (hi : internExprT e st = some (h, st')) : Grows st st' ∧ st'.decodeE h = some e := by
  simp only [internExprT] at hi
  split at hi
  · next h₁ st₁ m₁ hi₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨g, -, d⟩ := internExprGo_spec e hctx hwf (EMemoOK.empty st) hi₁
    exact ⟨g, d⟩
  · exact nomatch hi

theorem internExprsGo_spec : ∀ (es : List Expr) {st st' : Store} {m m' : EMemo} {hs : List Handle},
    st.ctx = [] → st.WF → EMemoOK st m → internExprsGo es st m = some (hs, st', m') →
    Grows st st' ∧ EMemoOK st' m' ∧ st'.decEs hs = some es
  | [], st, st', m, m', hs, hctx, hwf, hm, hi => by
    simp only [internExprsGo, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    exact ⟨.refl _, hm, rfl⟩
  | e :: es, st, st', m, m', hs, hctx, hwf, hm, hi => by
    simp only [internExprsGo] at hi
    split at hi
    · next h₁ st₁ m₁ hi₁ =>
      split at hi
      · next hs₁ st₂ m₂ hi₂ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, rfl⟩ := hi
        obtain ⟨g₁, hm₁, d₁⟩ := internExprGo_spec e hctx hwf hm hi₁
        obtain ⟨w₁, -⟩ := g₁.wf_ext hwf
        obtain ⟨g₂, hm₂, d₂⟩ := internExprsGo_spec es ((g₁.wf_ext hwf).2.ctx.trans hctx) w₁ hm₁ hi₂
        obtain ⟨-, e₂⟩ := g₂.wf_ext w₁
        refine ⟨g₁.trans g₂, hm₂, ?_⟩
        simp only [decEs, List.mapM_cons] at d₂ ⊢
        rw [decodeE_ext e₂ d₁, d₂]
        rfl
      · exact nomatch hi
    · exact nomatch hi

/-- **`internExprsT` interns the terms** (one memo for the list). -/
theorem internExprsT_spec {es : List Expr} {st st' : Store} {hs : List Handle} (hctx : st.ctx = []) (hwf : st.WF)
    (hi : internExprsT es st = some (hs, st')) : Grows st st' ∧ st'.decEs hs = some es := by
  simp only [internExprsT] at hi
  split at hi
  · next hs₁ st₁ m₁ hi₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨g, -, d⟩ := internExprsGo_spec es hctx hwf (EMemoOK.empty st) hi₁
    exact ⟨g, d⟩
  · exact nomatch hi

/-! ## Substitutions on handles -/

theorem isNilLs_iff {st : Store} {us : Handle} {lus : List Level} (hd : st.decodeLs us = some lus) :
    isNilLs st us = true ↔ lus = [] := by
  obtain ⟨hs, hv, -, hl⟩ := decodeLs_inv hd
  unfold isNilLs
  rw [hv]
  cases hs with
  | nil =>
    simp only [decodeLList, Option.some.injEq] at hl
    simp [hl]
  | cons a hs =>
    simp only [decodeLList] at hl
    cases ha : st.decodeL a with
    | none => rw [ha] at hl; simp [opt2] at hl
    | some la =>
      cases hr : st.decodeLList hs with
      | none => rw [ha, hr] at hl; simp [opt2] at hl
      | some lr =>
        rw [ha, hr] at hl
        simp only [opt2, Option.some.injEq] at hl
        subst hl
        simp

/-- The constant test of both substitutions: on a `const` node decoding to `.const N' us'`, the handle
test `c == n && isNilLs st us` is con-leche's `N' = N ∧ us' = []`. -/
theorem constTest_iff {st : Store} (hwf : st.WF) {n c us : Handle} {N N' : Name} {us' : List Level}
    (hn : st.decodeN n = some N) (hc : st.decodeN c = some N') (hus : st.decodeLs us = some us') :
    (c == n && isNilLs st us) = true ↔ (N' = N ∧ us' = []) := by
  rw [Bool.and_eq_true, ← beq_decodeN hwf hc hn, beq_iff_eq, isNilLs_iff hus]

/-- **`substConst0H` is `Expr.substConst0`**: on decoding arguments, the result decodes to con-leche's
value; the store only grows. -/
theorem substConst0H_spec {n r : Handle} {N : Name} {R : Expr} :
    ∀ (e : Handle) {st st' : Store} {E : Expr} {e' : Handle},
      st.WF → st.decodeN n = some N → st.decodeE r = some R → st.decodeE e = some E →
      substConst0H n r st e = some (e', st') →
      Grows st st' ∧ st'.decodeE e' = some (Expr.substConst0 N R E) := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro st st' E e' hwf hn hr he hi
  rw [substConst0H] at hi
  cases E with
  | const N' us' =>
    obtain ⟨nh, ush, hv, -, -, hnh, hush⟩ := decodeE_const_inv he
    rw [hv] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    refine ⟨.refl _, ?_⟩
    have ht := constTest_iff hwf hn hnh hush
    simp only [Expr.substConst0]
    by_cases hcnd : N' = N ∧ us' = []
    · rw [ite_eq_left hcnd, ite_eq_left (ht.mpr hcnd)]; exact hr
    · rw [ite_eq_right hcnd, ite_eq_right (fun h => hcnd (ht.mp h))]; exact he
  | app F A =>
    obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_app_inv he
    rw [hv] at hi
    simp only [dite_eq_left hf, dite_eq_left ha] at hi
    split at hi
    · next f' st₁ hi₁ =>
      split at hi
      · next a' st₂ hi₂ =>
        obtain ⟨g₁, d₁⟩ := ih f hf hwf hn hr hdf hi₁
        obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
        obtain ⟨g₂, d₂⟩ := ih a ha w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr) (decodeE_ext x₁ hda) hi₂
        obtain ⟨w₂, x₂⟩ := g₂.wf_ext w₁
        simp only [Expr.substConst0]
        split at hi
        · next hsame =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          simp only [Bool.and_eq_true, beq_iff_eq] at hsame
          obtain ⟨rfl, rfl⟩ := hsame
          have e₁ : Expr.substConst0 N R F = F := by
            rw [decodeE_ext x₁ hdf] at d₁; exact (Option.some.inj d₁).symm
          have e₂ : Expr.substConst0 N R A = A := by
            rw [decodeE_ext x₂ (decodeE_ext x₁ hda)] at d₂; exact (Option.some.inj d₂).symm
          rw [e₁, e₂]
          exact ⟨g₁.trans g₂, decodeE_ext (Ext.trans x₁ x₂) he⟩
        · obtain ⟨g₃, d₃⟩ := mkApp_grows w₂ (decodeE_ext x₂ d₁) d₂ hi
          exact ⟨g₁.trans (g₂.trans g₃), d₃⟩
      · exact nomatch hi
    · exact nomatch hi
  | bvar i =>
    rw [decodeE_bvar_inv he] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨.refl _, by simpa [Expr.substConst0] using he⟩
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -⟩ := decodeE_fvar_inv he
    rw [hv] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨.refl _, by simpa [Expr.substConst0] using he⟩
  | sort u =>
    obtain ⟨uh, hv, -⟩ := decodeE_sort_inv he
    rw [hv] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨.refl _, by simpa [Expr.substConst0] using he⟩
  | lam T B =>
    obtain ⟨ty, b, hv, -⟩ := decodeE_lam_inv he
    rw [hv] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨.refl _, by simpa [Expr.substConst0] using he⟩
  | forallE T B =>
    obtain ⟨ty, b, hv, -⟩ := decodeE_forallE_inv he
    rw [hv] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨.refl _, by simpa [Expr.substConst0] using he⟩
  | letE T X B =>
    obtain ⟨ty, v, b, hv, -⟩ := decodeE_letE_inv he
    rw [hv] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨.refl _, by simpa [Expr.substConst0] using he⟩
  | lit l =>
    cases l with
    | natVal k =>
      rw [decodeE_natLit_inv he] at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact ⟨.refl _, by simpa [Expr.substConst0] using he⟩
    | strVal x =>
      obtain ⟨sh, hv, -⟩ := decodeE_strLit_inv he
      rw [hv] at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact ⟨.refl _, by simpa [Expr.substConst0] using he⟩
    | byteArrayVal x =>
      obtain ⟨w, hv, -⟩ := decodeE_byteLit_inv he
      rw [hv] at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact ⟨.refl _, by simpa [Expr.substConst0] using he⟩
  | proj S i X =>
    obtain ⟨sh, xh, hv, hsh, hx, hds, hdx⟩ := decodeE_proj_inv he
    rw [hv] at hi
    simp only [dite_eq_left hx] at hi
    split at hi
    · next x' st₁ hi₁ =>
      obtain ⟨g₁, d₁⟩ := ih xh hx hwf hn hr hdx hi₁
      obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
      simp only [Expr.substConst0]
      split at hi
      · next hsame =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rw [beq_iff_eq] at hsame
        subst hsame
        have e₁ : Expr.substConst0 N R X = X := by
          rw [decodeE_ext x₁ hdx] at d₁; exact (Option.some.inj d₁).symm
        rw [e₁]
        exact ⟨g₁, decodeE_ext x₁ he⟩
      · obtain ⟨g₂, d₂⟩ := mkProj_grows w₁ (decodeN_ext x₁ hds) d₁ hi
        exact ⟨g₁.trans g₂, d₂⟩
    · exact nomatch hi

/-- `substConst0ListH` is `List.map (Expr.substConst0 N R)`. -/
theorem substConst0ListH_spec {n r : Handle} {N : Name} {R : Expr} :
    ∀ (es : List Handle) {st st' : Store} {Es : List Expr} {es' : List Handle},
      st.WF → st.decodeN n = some N → st.decodeE r = some R → st.decEs es = some Es →
      substConst0ListH n r es st = some (es', st') →
      Grows st st' ∧ st'.decEs es' = some (Es.map (Expr.substConst0 N R))
  | [], st, st', Es, es', hwf, hn, hr, he, hi => by
    simp only [substConst0ListH, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    simp only [decEs, List.mapM_nil, Option.pure_def, Option.some.injEq] at he
    subst he
    exact ⟨.refl _, rfl⟩
  | e :: es, st, st', Es, es', hwf, hn, hr, he, hi => by
    simp only [decEs, List.mapM_cons] at he
    cases hd : st.decodeE e with
    | none => rw [hd] at he; simp at he
    | some E =>
      cases hds : st.decEs es with
      | none =>
        simp only [decEs] at hds
        rw [hd, hds] at he; simp at he
      | some Es₁ =>
        simp only [decEs] at hds
        rw [hd, hds] at he
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at he
        subst he
        simp only [substConst0ListH] at hi
        split at hi
        · next e₁ st₁ hi₁ =>
          split at hi
          · next es₁ st₂ hi₂ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            obtain ⟨g₁, d₁⟩ := substConst0H_spec e hwf hn hr hd hi₁
            obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
            have hds₁ : st₁.decEs es = some Es₁ := by
              simp only [decEs]
              exact mapM_decodeE_ext x₁ hds
            obtain ⟨g₂, d₂⟩ := substConst0ListH_spec es w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr) hds₁ hi₂
            obtain ⟨-, x₂⟩ := g₂.wf_ext w₁
            refine ⟨g₁.trans g₂, ?_⟩
            simp only [decEs, List.mapM_cons, List.map_cons] at d₂ ⊢
            rw [decodeE_ext x₂ d₁, d₂]
            rfl
          · exact nomatch hi
        · exact nomatch hi
where
  /-- A decode of a list of term handles is kept by `Ext`. -/
  mapM_decodeE_ext {st st' : Store} (hx : Ext st st') :
      ∀ {hs : List Handle} {Es : List Expr}, hs.mapM st.decodeE = some Es → hs.mapM st'.decodeE = some Es
    | [], _, h => h
    | a :: hs, Es, h => by
      simp only [List.mapM_cons] at h ⊢
      cases ha : st.decodeE a with
      | none => rw [ha] at h; simp at h
      | some A =>
        cases hr : hs.mapM st.decodeE with
        | none => rw [ha, hr] at h; simp at h
        | some As =>
          rw [ha, hr] at h
          rw [decodeE_ext hx ha, mapM_decodeE_ext hx hr]
          exact h

/-- The memo of `substConstAllGo` is sound: an entry `k ↦ v` has `v` decoding to the substitution of `k`'s
decode. -/
def HMemoOK (N : Name) (R : Expr) (st : Store) (m : HMemo) : Prop :=
  ∀ (k v : Handle), m[k]? = some v →
    ∃ K, st.decodeE k = some K ∧ st.decodeE v = some (Expr.substConstAll N R K)

theorem HMemoOK.empty (N : Name) (R : Expr) (st : Store) : HMemoOK N R st {} := by
  intro k v hk
  simp at hk

theorem HMemoOK.ext {N : Name} {R : Expr} {st st' : Store} {m : HMemo} (hx : Ext st st')
    (hm : HMemoOK N R st m) : HMemoOK N R st' m := by
  intro k v hk
  obtain ⟨K, h₁, h₂⟩ := hm k v hk
  exact ⟨K, decodeE_ext hx h₁, decodeE_ext hx h₂⟩

theorem HMemoOK.insert {N : Name} {R : Expr} {st : Store} {m : HMemo} {k v : Handle} {K : Expr}
    (hm : HMemoOK N R st m) (hk : st.decodeE k = some K)
    (hv : st.decodeE v = some (Expr.substConstAll N R K)) : HMemoOK N R st (m.insert k v) := by
  intro k' v' hk'
  rw [Std.HashMap.getElem?_insert] at hk'
  split at hk'
  · next heq =>
    cases hk'
    rw [← eq_of_beq heq]
    exact ⟨K, hk, hv⟩
  · exact hm k' v' hk'

/-- A memo hit at a decoding handle gives the substitution of its decode. -/
theorem HMemoOK.hit {N : Name} {R : Expr} {st : Store} {m : HMemo} {e e' : Handle} {E : Expr}
    (hm : HMemoOK N R st m) (he : st.decodeE e = some E) (hh : m[e]? = some e') :
    st.decodeE e' = some (Expr.substConstAll N R E) := by
  obtain ⟨K, h₁, h₂⟩ := hm e e' hh
  rw [he] at h₁
  cases h₁
  exact h₂

/-- **`substConstAllGo` is `Expr.substConstAll`**: on decoding arguments and a sound memo, the result decodes
to con-leche's value, the memo stays sound, the store only grows. -/
theorem substConstAllGo_spec {n r : Handle} {N : Name} {R : Expr} :
    ∀ (e : Handle) {st st' : Store} {m m' : HMemo} {E : Expr} {e' : Handle},
      st.WF → st.decodeN n = some N → st.decodeE r = some R → HMemoOK N R st m →
      st.decodeE e = some E → substConstAllGo n r st m e = some (e', st', m') →
      Grows st st' ∧ HMemoOK N R st' m' ∧ st'.decodeE e' = some (Expr.substConstAll N R E) := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro st st' m m' E e' hwf hn hr hm he hi
  rw [substConstAllGo] at hi
  cases E with
  | const N' us' =>
    obtain ⟨nh, ush, hv, -, -, hnh, hush⟩ := decodeE_const_inv he
    rw [hv] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    refine ⟨.refl _, hm, ?_⟩
    have ht := constTest_iff hwf hn hnh hush
    simp only [Expr.substConstAll]
    by_cases hcnd : N' = N ∧ us' = []
    · rw [ite_eq_left hcnd, ite_eq_left (ht.mpr hcnd)]; exact hr
    · rw [ite_eq_right hcnd, ite_eq_right (fun h => hcnd (ht.mp h))]; exact he
  | app F A =>
    obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_app_inv he
    rw [hv] at hi
    simp only at hi
    split at hi
    · next e₀ hh =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, hm.hit he hh⟩
    · simp only [dite_eq_left hf, dite_eq_left ha] at hi
      split at hi
      · next f' st₁ m₁ hi₁ =>
        split at hi
        · next a' st₂ m₂ hi₂ =>
          obtain ⟨g₁, hm₁, d₁⟩ := ih f hf hwf hn hr hm hdf hi₁
          obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
          obtain ⟨g₂, hm₂, d₂⟩ := ih a ha w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr) hm₁
            (decodeE_ext x₁ hda) hi₂
          obtain ⟨w₂, x₂⟩ := g₂.wf_ext w₁
          have he₂ := decodeE_ext (Ext.trans x₁ x₂) he
          split at hi
          · next hsame =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            simp only [Bool.and_eq_true, beq_iff_eq] at hsame
            obtain ⟨rfl, rfl⟩ := hsame
            have e₁ : Expr.substConstAll N R F = F := by
              rw [decodeE_ext x₁ hdf] at d₁; exact (Option.some.inj d₁).symm
            have e₂ : Expr.substConstAll N R A = A := by
              rw [decodeE_ext x₂ (decodeE_ext x₁ hda)] at d₂; exact (Option.some.inj d₂).symm
            have hsub : Expr.substConstAll N R (.app F A) = .app F A := by
              simp only [Expr.substConstAll, e₁, e₂]
            refine ⟨g₁.trans g₂, hm₂.insert he₂ (by rw [hsub]; exact he₂), by rw [hsub]; exact he₂⟩
          · split at hi
            · next e₃ st₃ hi₃ =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hi
              obtain ⟨rfl, rfl, rfl⟩ := hi
              obtain ⟨g₃, d₃⟩ := mkApp_grows w₂ (decodeE_ext x₂ d₁) d₂ hi₃
              obtain ⟨-, x₃⟩ := g₃.wf_ext w₂
              have d₃' : st₃.decodeE e₃ = some (Expr.substConstAll N R (.app F A)) := by
                simpa only [Expr.substConstAll] using d₃
              exact ⟨g₁.trans (g₂.trans g₃), (hm₂.ext x₃).insert (decodeE_ext x₃ he₂) d₃', d₃'⟩
            · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
  | lam T B =>
    obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_lam_inv he
    rw [hv] at hi
    simp only at hi
    split at hi
    · next e₀ hh =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, hm.hit he hh⟩
    · simp only [dite_eq_left hf, dite_eq_left ha] at hi
      split at hi
      · next f' st₁ m₁ hi₁ =>
        split at hi
        · next a' st₂ m₂ hi₂ =>
          obtain ⟨g₁, hm₁, d₁⟩ := ih f hf hwf hn hr hm hdf hi₁
          obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
          obtain ⟨g₂, hm₂, d₂⟩ := ih a ha w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr) hm₁
            (decodeE_ext x₁ hda) hi₂
          obtain ⟨w₂, x₂⟩ := g₂.wf_ext w₁
          have he₂ := decodeE_ext (Ext.trans x₁ x₂) he
          split at hi
          · next hsame =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            simp only [Bool.and_eq_true, beq_iff_eq] at hsame
            obtain ⟨rfl, rfl⟩ := hsame
            have e₁ : Expr.substConstAll N R T = T := by
              rw [decodeE_ext x₁ hdf] at d₁; exact (Option.some.inj d₁).symm
            have e₂ : Expr.substConstAll N R B = B := by
              rw [decodeE_ext x₂ (decodeE_ext x₁ hda)] at d₂; exact (Option.some.inj d₂).symm
            have hsub : Expr.substConstAll N R (.lam T B) = .lam T B := by
              simp only [Expr.substConstAll, e₁, e₂]
            refine ⟨g₁.trans g₂, hm₂.insert he₂ (by rw [hsub]; exact he₂), by rw [hsub]; exact he₂⟩
          · split at hi
            · next e₃ st₃ hi₃ =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hi
              obtain ⟨rfl, rfl, rfl⟩ := hi
              obtain ⟨g₃, d₃⟩ := mkLam_grows w₂ (decodeE_ext x₂ d₁) d₂ hi₃
              obtain ⟨-, x₃⟩ := g₃.wf_ext w₂
              have d₃' : st₃.decodeE e₃ = some (Expr.substConstAll N R (.lam T B)) := by
                simpa only [Expr.substConstAll] using d₃
              exact ⟨g₁.trans (g₂.trans g₃), (hm₂.ext x₃).insert (decodeE_ext x₃ he₂) d₃', d₃'⟩
            · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
  | forallE T B =>
    obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_forallE_inv he
    rw [hv] at hi
    simp only at hi
    split at hi
    · next e₀ hh =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, hm.hit he hh⟩
    · simp only [dite_eq_left hf, dite_eq_left ha] at hi
      split at hi
      · next f' st₁ m₁ hi₁ =>
        split at hi
        · next a' st₂ m₂ hi₂ =>
          obtain ⟨g₁, hm₁, d₁⟩ := ih f hf hwf hn hr hm hdf hi₁
          obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
          obtain ⟨g₂, hm₂, d₂⟩ := ih a ha w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr) hm₁
            (decodeE_ext x₁ hda) hi₂
          obtain ⟨w₂, x₂⟩ := g₂.wf_ext w₁
          have he₂ := decodeE_ext (Ext.trans x₁ x₂) he
          split at hi
          · next hsame =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            simp only [Bool.and_eq_true, beq_iff_eq] at hsame
            obtain ⟨rfl, rfl⟩ := hsame
            have e₁ : Expr.substConstAll N R T = T := by
              rw [decodeE_ext x₁ hdf] at d₁; exact (Option.some.inj d₁).symm
            have e₂ : Expr.substConstAll N R B = B := by
              rw [decodeE_ext x₂ (decodeE_ext x₁ hda)] at d₂; exact (Option.some.inj d₂).symm
            have hsub : Expr.substConstAll N R (.forallE T B) = .forallE T B := by
              simp only [Expr.substConstAll, e₁, e₂]
            refine ⟨g₁.trans g₂, hm₂.insert he₂ (by rw [hsub]; exact he₂), by rw [hsub]; exact he₂⟩
          · split at hi
            · next e₃ st₃ hi₃ =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hi
              obtain ⟨rfl, rfl, rfl⟩ := hi
              obtain ⟨g₃, d₃⟩ := mkForallE_grows w₂ (decodeE_ext x₂ d₁) d₂ hi₃
              obtain ⟨-, x₃⟩ := g₃.wf_ext w₂
              have d₃' : st₃.decodeE e₃ = some (Expr.substConstAll N R (.forallE T B)) := by
                simpa only [Expr.substConstAll] using d₃
              exact ⟨g₁.trans (g₂.trans g₃), (hm₂.ext x₃).insert (decodeE_ext x₃ he₂) d₃', d₃'⟩
            · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
  | letE T X B =>
    obtain ⟨t, v, b, hv, ht, hvv, hb, hdt, hdv, hdb⟩ := decodeE_letE_inv he
    rw [hv] at hi
    simp only at hi
    split at hi
    · next e₀ hh =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, hm.hit he hh⟩
    · simp only [dite_eq_left ht, dite_eq_left hvv, dite_eq_left hb] at hi
      split at hi
      · next t' st₁ m₁ hi₁ =>
        split at hi
        · next v' st₂ m₂ hi₂ =>
          split at hi
          · next b' st₃ m₃ hi₃ =>
            obtain ⟨g₁, hm₁, d₁⟩ := ih t ht hwf hn hr hm hdt hi₁
            obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
            obtain ⟨g₂, hm₂, d₂⟩ := ih v hvv w₁ (decodeN_ext x₁ hn) (decodeE_ext x₁ hr) hm₁
              (decodeE_ext x₁ hdv) hi₂
            obtain ⟨w₂, x₂⟩ := g₂.wf_ext w₁
            obtain ⟨g₃, hm₃, d₃⟩ := ih b hb w₂ (decodeN_ext (Ext.trans x₁ x₂) hn)
              (decodeE_ext (Ext.trans x₁ x₂) hr) hm₂ (decodeE_ext (Ext.trans x₁ x₂) hdb) hi₃
            obtain ⟨w₃, x₃⟩ := g₃.wf_ext w₂
            have x₁₃ := Ext.trans x₁ (Ext.trans x₂ x₃)
            have he₃ := decodeE_ext x₁₃ he
            split at hi
            · next hsame =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hi
              obtain ⟨rfl, rfl, rfl⟩ := hi
              simp only [Bool.and_eq_true, beq_iff_eq] at hsame
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsame
              have e₁ : Expr.substConstAll N R T = T := by
                rw [decodeE_ext x₁ hdt] at d₁; exact (Option.some.inj d₁).symm
              have e₂ : Expr.substConstAll N R X = X := by
                rw [decodeE_ext x₂ (decodeE_ext x₁ hdv)] at d₂; exact (Option.some.inj d₂).symm
              have e₃ : Expr.substConstAll N R B = B := by
                rw [decodeE_ext x₃ (decodeE_ext (Ext.trans x₁ x₂) hdb)] at d₃
                exact (Option.some.inj d₃).symm
              have hsub : Expr.substConstAll N R (.letE T X B) = .letE T X B := by
                simp only [Expr.substConstAll, e₁, e₂, e₃]
              refine ⟨g₁.trans (g₂.trans g₃), hm₃.insert he₃ (by rw [hsub]; exact he₃),
                by rw [hsub]; exact he₃⟩
            · split at hi
              · next e₄ st₄ hi₄ =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hi
                obtain ⟨rfl, rfl, rfl⟩ := hi
                obtain ⟨g₄, d₄⟩ := mkLetE_grows w₃ (decodeE_ext (Ext.trans x₂ x₃) d₁)
                  (decodeE_ext x₃ d₂) d₃ hi₄
                obtain ⟨-, x₄⟩ := g₄.wf_ext w₃
                have d₄' : st₄.decodeE e₄ = some (Expr.substConstAll N R (.letE T X B)) := by
                  simpa only [Expr.substConstAll] using d₄
                exact ⟨g₁.trans (g₂.trans (g₃.trans g₄)),
                  (hm₃.ext x₄).insert (decodeE_ext x₄ he₃) d₄', d₄'⟩
              · exact nomatch hi
          · exact nomatch hi
        · exact nomatch hi
      · exact nomatch hi
  | proj S i X =>
    obtain ⟨sh, xh, hv, hs, hx, hds, hdx⟩ := decodeE_proj_inv he
    rw [hv] at hi
    simp only at hi
    split at hi
    · next e₀ hh =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, hm.hit he hh⟩
    · simp only [dite_eq_left hx] at hi
      split at hi
      · next x' st₁ m₁ hi₁ =>
        obtain ⟨g₁, hm₁, d₁⟩ := ih xh hx hwf hn hr hm hdx hi₁
        obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
        have he₁ := decodeE_ext x₁ he
        split at hi
        · next hsame =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl, rfl⟩ := hi
          simp only [beq_iff_eq] at hsame
          subst hsame
          have e₁ : Expr.substConstAll N R X = X := by
            rw [decodeE_ext x₁ hdx] at d₁; exact (Option.some.inj d₁).symm
          have hsub : Expr.substConstAll N R (.proj S i X) = .proj S i X := by
            simp only [Expr.substConstAll, e₁]
          refine ⟨g₁, hm₁.insert he₁ (by rw [hsub]; exact he₁), by rw [hsub]; exact he₁⟩
        · split at hi
          · next e₂ st₂ hi₂ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            obtain ⟨g₂, d₂⟩ := mkProj_grows w₁ (decodeN_ext x₁ hds) d₁ hi₂
            obtain ⟨-, x₂⟩ := g₂.wf_ext w₁
            have d₂' : st₂.decodeE e₂ = some (Expr.substConstAll N R (.proj S i X)) := by
              simpa only [Expr.substConstAll] using d₂
            exact ⟨g₁.trans g₂, (hm₁.ext x₂).insert (decodeE_ext x₂ he₁) d₂', d₂'⟩
          · exact nomatch hi
      · exact nomatch hi
  | bvar i =>
    rw [decodeE_bvar_inv he] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    exact ⟨.refl _, hm, by simpa [Expr.substConstAll] using he⟩
  | fvar idx T =>
    obtain ⟨_, ty, -, hv, -⟩ := decodeE_fvar_inv he
    rw [hv] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    exact ⟨.refl _, hm, by simpa [Expr.substConstAll] using he⟩
  | sort u =>
    obtain ⟨uh, hv, -⟩ := decodeE_sort_inv he
    rw [hv] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    exact ⟨.refl _, hm, by simpa [Expr.substConstAll] using he⟩
  | lit l =>
    cases l with
    | natVal k =>
      rw [decodeE_natLit_inv he] at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, by simpa [Expr.substConstAll] using he⟩
    | strVal x =>
      obtain ⟨sh, hv, -⟩ := decodeE_strLit_inv he
      rw [hv] at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, by simpa [Expr.substConstAll] using he⟩
    | byteArrayVal x =>
      obtain ⟨w, hv, -⟩ := decodeE_byteLit_inv he
      rw [hv] at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl⟩ := hi
      exact ⟨.refl _, hm, by simpa [Expr.substConstAll] using he⟩

/-- **`substConstAllH` is `Expr.substConstAll`** (`substConstAllH_spec`). -/
theorem substConstAllH_spec {n r e : Handle} {N : Name} {R E : Expr} {st st' : Store} {e' : Handle}
    (hwf : st.WF) (hn : st.decodeN n = some N) (hr : st.decodeE r = some R)
    (he : st.decodeE e = some E) (hi : substConstAllH n r e st = some (e', st')) :
    Grows st st' ∧ st'.decodeE e' = some (Expr.substConstAll N R E) := by
  simp only [substConstAllH] at hi
  split at hi
  · next e₁ st₁ m₁ hi₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨g, -, d⟩ := substConstAllGo_spec e hwf hn hr (HMemoOK.empty N R st) he hi₁
    exact ⟨g, d⟩
  · exact nomatch hi

theorem substConstAllListGo_spec {n r : Handle} {N : Name} {R : Expr} :
    ∀ (es : List Handle) {st st' : Store} {m m' : HMemo} {Es : List Expr} {es' : List Handle},
      st.WF → st.decodeN n = some N → st.decodeE r = some R → HMemoOK N R st m →
      st.decEs es = some Es → substConstAllListGo n r es st m = some (es', st', m') →
      Grows st st' ∧ HMemoOK N R st' m' ∧ st'.decEs es' = some (Es.map (Expr.substConstAll N R))
  | [], st, st', m, m', Es, es', hwf, hn, hr, hm, he, hi => by
    simp only [substConstAllListGo, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    simp only [decEs, List.mapM_nil, Option.pure_def, Option.some.injEq] at he
    subst he
    exact ⟨.refl _, hm, rfl⟩
  | e :: es, st, st', m, m', Es, es', hwf, hn, hr, hm, he, hi => by
    simp only [decEs, List.mapM_cons] at he
    cases hd : st.decodeE e with
    | none => rw [hd] at he; simp at he
    | some E =>
      cases hds : st.decEs es with
      | none =>
        simp only [decEs] at hds
        rw [hd, hds] at he; simp at he
      | some Es₁ =>
        simp only [decEs] at hds
        rw [hd, hds] at he
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at he
        subst he
        simp only [substConstAllListGo] at hi
        split at hi
        · next e₁ st₁ m₁ hi₁ =>
          split at hi
          · next es₁ st₂ m₂ hi₂ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            obtain ⟨g₁, hm₁, d₁⟩ := substConstAllGo_spec e hwf hn hr hm hd hi₁
            obtain ⟨w₁, x₁⟩ := g₁.wf_ext hwf
            have hds₁ : st₁.decEs es = some Es₁ := by
              simp only [decEs]
              exact substConst0ListH_spec.mapM_decodeE_ext x₁ hds
            obtain ⟨g₂, hm₂, d₂⟩ := substConstAllListGo_spec es w₁ (decodeN_ext x₁ hn)
              (decodeE_ext x₁ hr) hm₁ hds₁ hi₂
            obtain ⟨-, x₂⟩ := g₂.wf_ext w₁
            refine ⟨g₁.trans g₂, hm₂, ?_⟩
            simp only [decEs, List.mapM_cons, List.map_cons] at d₂ ⊢
            rw [decodeE_ext x₂ d₁, d₂]
            rfl
          · exact nomatch hi
        · exact nomatch hi

/-- **`substConstAllListH` is `List.map (Expr.substConstAll N R)`** (one memo for the list). -/
theorem substConstAllListH_spec {n r : Handle} {N : Name} {R : Expr} {es : List Handle} {Es : List Expr}
    {st st' : Store} {es' : List Handle} (hwf : st.WF) (hn : st.decodeN n = some N)
    (hr : st.decodeE r = some R) (he : st.decEs es = some Es)
    (hi : substConstAllListH n r es st = some (es', st')) :
    Grows st st' ∧ st'.decEs es' = some (Es.map (Expr.substConstAll N R)) := by
  simp only [substConstAllListH] at hi
  split at hi
  · next es₁ st₁ m₁ hi₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨g, -, d⟩ := substConstAllListGo_spec es hwf hn hr (HMemoOK.empty N R st) he hi₁
    exact ⟨g, d⟩
  · exact nomatch hi

/-! ## The environment view: lookups decode, the overlay of one record -/

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | a :: l, l', h, x, hx => by
    simp only [List.mapM_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; simp at h
    | some b =>
      cases hr : l.mapM f with
      | none => rw [ha, hr] at h; simp at h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨b, ha⟩
        · exact mapM_some_mem hr x hx'

/-- Every record the view's lookup returns decodes. -/
theorem findV_decodes {st : Store} {V : EnvV} {env : Env} (henv : EnvOKV st V env) {n : Handle}
    {c : CInfoH} (h : V.findV st n = some c) : ∃ ci, st.decCI c = some ci := by
  have hd := henv.decode
  simp only [EnvV.decode, EnvT.decode, Option.bind_eq_bind] at hd
  cases hcs : V.base.consts.toList.mapM st.decCI with
  | none => rw [hcs] at hd; simp at hd
  | some cs =>
    cases hts : V.base.tables.toList.mapM st.decPT with
    | none => rw [hcs, hts] at hd; simp at hd
    | some ts =>
      cases hos : V.ovl.mapM st.decCI with
      | none => rw [hcs, hts, hos] at hd; simp at hd
      | some os =>
        unfold EnvV.findV at h
        split at h
        · next c' hf =>
          cases h
          exact mapM_some_mem hos c (List.mem_of_find?_eq_some hf)
        · unfold EnvT.findH at h
          split at h
          · exact mapM_some_mem hcs c (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h))
          · exact nomatch h

/-- **The view's lookup by handle is `env.find?` of the decoded name, as an `isSome`.** -/
theorem findV_isSome {st : Store} {V : EnvV} {env : Env} (henv : EnvOKV st V env) {n : Handle}
    {N : Name} (hd : st.decodeN n = some N) : (V.findV st n).isSome = (env.find? N).isSome := by
  have hf := henv.find n N hd
  cases h : V.findV st n with
  | none =>
    rw [h] at hf
    simp only [Option.bind_none] at hf
    rw [← hf]
    rfl
  | some c =>
    obtain ⟨ci, hci⟩ := findV_decodes henv h
    rw [h] at hf
    simp only [Option.bind_some, hci] at hf
    rw [← hf]
    rfl

/-- The constant value of a decoded record is the decode of its constant value on handles. -/
theorem decCI_cv {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    st.decCV c.cv = some ci.toConstantVal := by
  cases c with
  | axiomInfo v =>
    simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact ha
  | defnInfo v x hh =>
    simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, -, rfl⟩ := h
    exact ha
  | thmInfo v =>
    simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact ha
  | indInfo v cc =>
    simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, -, rfl⟩ := h
    exact ha
  | ctorInfo v nP nF T =>
    simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, -, rfl⟩ := h
    exact ha
  | recInfo v mI rP isK rs =>
    simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, -, rfl⟩ := h
    exact ha

/-- The parts of a decoded constant value. -/
theorem decCV_parts {st : Store} {cv : CValH} {v : ConstantVal} (h : st.decCV cv = some v) :
    st.decodeN cv.name = some v.name ∧ st.decNs cv.lps = some v.levelParams ∧
      st.decodeE cv.type = some v.type := by
  simp only [decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ⟨ha, hb, hc⟩

theorem decCI_name {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    st.decodeN c.cv.name = some ci.name :=
  (decCV_parts (decCI_cv h)).1

theorem decNs_ext {st st' : Store} (hx : Ext st st') :
    ∀ {hs : List Handle} {Ns : List Name}, st.decNs hs = some Ns → st'.decNs hs = some Ns
  | [], _, h => h
  | a :: hs, Ns, h => by
    simp only [decNs, List.mapM_cons] at h ⊢
    cases ha : st.decodeN a with
    | none => rw [ha] at h; simp at h
    | some A =>
      cases hr : hs.mapM st.decodeN with
      | none => rw [ha, hr] at h; simp at h
      | some As =>
        rw [ha, hr] at h
        have hr' : st'.decNs hs = some As := decNs_ext hx (by simp only [decNs]; exact hr)
        simp only [decNs] at hr'
        rw [decodeN_ext hx ha, hr']
        exact h

theorem decCV_ext {st st' : Store} (hx : Ext st st') {cv : CValH} {v : ConstantVal}
    (h : st.decCV cv = some v) : st'.decCV cv = some v := by
  obtain ⟨h₁, h₂, h₃⟩ := decCV_parts h
  have e : v = ⟨v.name, v.levelParams, v.type⟩ := rfl
  rw [e]
  simp only [decCV, decodeN_ext hx h₁, decNs_ext hx h₂, decodeE_ext hx h₃]
  rfl

/-- The lists `hs` and `ns` of name handles decode to equal name lists iff they are equal. -/
theorem decNs_inj {st : Store} (hwf : st.WF) :
    ∀ {hs hs' : List Handle} {Ns : List Name}, st.decNs hs = some Ns → st.decNs hs' = some Ns → hs = hs'
  | [], [], _, _, _ => rfl
  | [], b :: hs', Ns, h₁, h₂ => by
    simp only [decNs, List.mapM_nil, Option.pure_def, Option.some.injEq] at h₁
    subst h₁
    simp only [decNs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h₂
    obtain ⟨_, _, _, _, h⟩ := h₂
    exact absurd h (List.cons_ne_nil _ _)
  | a :: hs, [], Ns, h₁, h₂ => by
    simp only [decNs, List.mapM_nil, Option.pure_def, Option.some.injEq] at h₂
    subst h₂
    simp only [decNs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h₁
    obtain ⟨_, _, _, _, h⟩ := h₁
    exact absurd h (List.cons_ne_nil _ _)
  | a :: hs, b :: hs', Ns, h₁, h₂ => by
    simp only [decNs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h₁ h₂
    obtain ⟨A, hA, As, hAs, rfl⟩ := h₁
    obtain ⟨B, hB, Bs, hBs, hAB⟩ := h₂
    simp only [List.cons.injEq] at hAB
    obtain ⟨hAB1, hAB2⟩ := hAB
    subst hAB1
    subst hAB2
    have e1 : a = b := decodeN_inj hwf hA hB
    have hAs' : st.decNs hs = some Bs := by simp only [decNs]; exact hAs
    have hBs' : st.decNs hs' = some Bs := by simp only [decNs]; exact hBs
    have e2 : hs = hs' := decNs_inj hwf hAs' hBs'
    rw [e1, e2]

/-- **The overlay of one record**: the view with `c` consed in front denotes `env` with its decode consed
in front (con-leche's `FEnv.overlay [ci]` = the pure arm's `⟨ci :: env.consts, env.tables⟩`). -/
theorem envOKV_pushOvl {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (henv : EnvOKV st V env)
    {c : CInfoH} {ci : ConstantInfo} (hc : st.decCI c = some ci) :
    EnvOKV st (V.pushOvl c) ⟨ci :: env.consts, env.tables⟩ where
  decode := by
    have hd := henv.decode
    simp only [EnvV.decode, EnvV.pushOvl, Option.bind_eq_bind] at hd ⊢
    cases hb : V.base.decode st with
    | none => rw [hb] at hd; simp at hd
    | some envB =>
      cases ho : V.ovl.mapM st.decCI with
      | none => rw [hb, ho] at hd; simp at hd
      | some os =>
        rw [hb, ho] at hd
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hd
        subst hd
        simp only [List.mapM_cons, hc, ho, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          List.cons_append]
  find := by
    intro n N hn
    have hf := henv.find n N hn
    have hb : (c.cv.name == n) = (ci.name == N) := (beq_decodeN hwf (decCI_name hc) hn).symm
    simp only [EnvV.findV, EnvV.pushOvl, List.find?_cons, Env.find?] at hf ⊢
    rw [hb]
    cases hcn : (ci.name == N)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hf
    · simp only [↓reduceIte, Option.bind_some, hc]
  wk := henv.wk

/-! ## The resolution walk -/

/-- The `Nat`-literal clause of `resolves`. -/
def natLitFlag (env : Env) : Bool :=
  (env.find? natName).isSome && (env.find? natZeroName).isSome && (env.find? natSuccName).isSome

/-- The string-literal and the byte-array-literal clause of `resolves`. -/
def strLitFlag (env : Env) : Bool × Bool := (strLitKept env, byteLitStored env)

/-- The visited set is sound: every handle in it decodes to a term that resolves. -/
def VisOK (st : Store) (env : Env) (vis : VisSet) : Prop :=
  ∀ h, vis.contains h = true → ∃ E, st.decodeE h = some E ∧ resolves env E = true

theorem VisOK.empty (st : Store) (env : Env) : VisOK st env ∅ := by
  intro h hh
  simp at hh

theorem VisOK.insert {st : Store} {env : Env} {vis : VisSet} {h : Handle} {E : Expr}
    (hv : VisOK st env vis) (hd : st.decodeE h = some E) (hr : resolves env E = true) :
    VisOK st env (vis.insert h) := by
  intro h' hh'
  rw [Std.HashSet.contains_insert] at hh'
  simp only [Bool.or_eq_true, beq_iff_eq] at hh'
  rcases hh' with rfl | hh'
  · exact ⟨E, hd, hr⟩
  · exact hv h' hh'

theorem crThen_eq_some {r : Option (Bool × VisSet)} {k : VisSet → Option (Bool × VisSet)} {b : Bool}
    {v' : VisSet} (h : crThen r k = some (b, v')) :
    (∃ v₁, r = some (true, v₁) ∧ k v₁ = some (b, v')) ∨ (r = some (false, v') ∧ b = false) := by
  unfold crThen at h
  split at h
  · next v₁ => exact .inl ⟨v₁, rfl, h⟩
  · next v₁ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨rfl, rfl⟩
  · exact nomatch h

/-- **`crGo` is `resolves`** (`constsResolveH`'s walk): on a decoding handle, with the literal
flags of `env` and a sound visited set, the answer is `resolves` and the visited set stays sound. -/
theorem crGo_spec {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (henv : EnvOKV st V env)
    {natOk : Bool} {strOk : Bool × Bool} (hnat : natOk = natLitFlag env) (hstr : strOk = strLitFlag env) :
    ∀ (e : Handle) {vis vis' : VisSet} {E : Expr} {b : Bool}, VisOK st env vis →
      st.decodeE e = some E → NatPins.crGo st V natOk strOk vis e = some (b, vis') →
      b = resolves env E ∧ VisOK st env vis' := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro vis vis' E b hv he hi
  rw [NatPins.crGo] at hi
  split at hi
  · next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨E', hE', hr⟩ := hv e hc
    rw [he] at hE'
    cases hE'
    exact ⟨hr.symm, hv⟩
  · cases E with
    | bvar i =>
      rw [decodeE_bvar_inv he] at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact ⟨by simp [resolves], hv⟩
    | sort u =>
      obtain ⟨uh, hvw, -⟩ := decodeE_sort_inv he
      rw [hvw] at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact ⟨by simp [resolves], hv⟩
    | lit l =>
      cases l with
      | natVal k =>
        rw [decodeE_natLit_inv he] at hi
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact ⟨by simp [resolves, hnat, natLitFlag, natLitStored], hv⟩
      | strVal x =>
        obtain ⟨sh, hvw, -⟩ := decodeE_strLit_inv he
        have hlt := decodeE_strLit_lt he hvw
        rw [hvw] at hi
        simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact ⟨by simp [resolves, hstr, strLitFlag], hv⟩
      | byteArrayVal x =>
        obtain ⟨w, hvw, hge, -⟩ := decodeE_byteLit_inv he
        rw [hvw] at hi
        simp only [Nat.not_lt.mpr hge, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact ⟨by simp [resolves, hstr, strLitFlag], hv⟩
    | const N' us' =>
      obtain ⟨nh, ush, hvw, -, -, hnh, -⟩ := decodeE_const_inv he
      rw [hvw] at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact ⟨by simp only [resolves]; exact findV_isSome henv hnh, hv⟩
    | fvar idx T =>
      obtain ⟨_, ty, -, hvw, hty, hdt⟩ := decodeE_fvar_inv he
      rw [hvw] at hi
      simp only [dite_eq_left hty] at hi
      rcases crThen_eq_some hi with ⟨v₁, h₁, h₂⟩ | ⟨h₁, rfl⟩
      · obtain ⟨hb₁, hv₁⟩ := ih ty hty hv hdt h₁
        simp only [Option.some.injEq, Prod.mk.injEq] at h₂
        obtain ⟨rfl, rfl⟩ := h₂
        have hr : resolves env (Expr.fvar idx T) = true := by
          simp only [resolves]; exact hb₁.symm
        exact ⟨hr.symm, hv₁.insert he hr⟩
      · obtain ⟨hb₁, hv₁⟩ := ih ty hty hv hdt h₁
        exact ⟨by simp only [resolves]; exact hb₁, hv₁⟩
    | app F A =>
      obtain ⟨f, a, hvw, hf, ha, hdf, hda⟩ := decodeE_app_inv he
      rw [hvw] at hi
      simp only [dite_eq_left hf, dite_eq_left ha] at hi
      rcases crThen_eq_some hi with ⟨v₁, h₁, h₂⟩ | ⟨h₁, rfl⟩
      · obtain ⟨hb₁, hv₁⟩ := ih f hf hv hdf h₁
        rcases crThen_eq_some h₂ with ⟨v₂, h₃, h₄⟩ | ⟨h₃, rfl⟩
        · obtain ⟨hb₂, hv₂⟩ := ih a ha hv₁ hda h₃
          simp only [Option.some.injEq, Prod.mk.injEq] at h₄
          obtain ⟨rfl, rfl⟩ := h₄
          have hr : resolves env (Expr.app F A) = true := by
            simp only [resolves, ← hb₁, ← hb₂, Bool.and_self]
          exact ⟨hr.symm, hv₂.insert he hr⟩
        · obtain ⟨hb₂, hv₂⟩ := ih a ha hv₁ hda h₃
          exact ⟨by simp only [resolves, ← hb₁, ← hb₂, Bool.and_false], hv₂⟩
      · obtain ⟨hb₁, hv₁⟩ := ih f hf hv hdf h₁
        exact ⟨by simp only [resolves, ← hb₁, Bool.false_and], hv₁⟩
    | lam T B =>
      obtain ⟨f, a, hvw, hf, ha, hdf, hda⟩ := decodeE_lam_inv he
      rw [hvw] at hi
      simp only [dite_eq_left hf, dite_eq_left ha] at hi
      rcases crThen_eq_some hi with ⟨v₁, h₁, h₂⟩ | ⟨h₁, rfl⟩
      · obtain ⟨hb₁, hv₁⟩ := ih f hf hv hdf h₁
        rcases crThen_eq_some h₂ with ⟨v₂, h₃, h₄⟩ | ⟨h₃, rfl⟩
        · obtain ⟨hb₂, hv₂⟩ := ih a ha hv₁ hda h₃
          simp only [Option.some.injEq, Prod.mk.injEq] at h₄
          obtain ⟨rfl, rfl⟩ := h₄
          have hr : resolves env (Expr.lam T B) = true := by
            simp only [resolves, ← hb₁, ← hb₂, Bool.and_self]
          exact ⟨hr.symm, hv₂.insert he hr⟩
        · obtain ⟨hb₂, hv₂⟩ := ih a ha hv₁ hda h₃
          exact ⟨by simp only [resolves, ← hb₁, ← hb₂, Bool.and_false], hv₂⟩
      · obtain ⟨hb₁, hv₁⟩ := ih f hf hv hdf h₁
        exact ⟨by simp only [resolves, ← hb₁, Bool.false_and], hv₁⟩
    | forallE T B =>
      obtain ⟨f, a, hvw, hf, ha, hdf, hda⟩ := decodeE_forallE_inv he
      rw [hvw] at hi
      simp only [dite_eq_left hf, dite_eq_left ha] at hi
      rcases crThen_eq_some hi with ⟨v₁, h₁, h₂⟩ | ⟨h₁, rfl⟩
      · obtain ⟨hb₁, hv₁⟩ := ih f hf hv hdf h₁
        rcases crThen_eq_some h₂ with ⟨v₂, h₃, h₄⟩ | ⟨h₃, rfl⟩
        · obtain ⟨hb₂, hv₂⟩ := ih a ha hv₁ hda h₃
          simp only [Option.some.injEq, Prod.mk.injEq] at h₄
          obtain ⟨rfl, rfl⟩ := h₄
          have hr : resolves env (Expr.forallE T B) = true := by
            simp only [resolves, ← hb₁, ← hb₂, Bool.and_self]
          exact ⟨hr.symm, hv₂.insert he hr⟩
        · obtain ⟨hb₂, hv₂⟩ := ih a ha hv₁ hda h₃
          exact ⟨by simp only [resolves, ← hb₁, ← hb₂, Bool.and_false], hv₂⟩
      · obtain ⟨hb₁, hv₁⟩ := ih f hf hv hdf h₁
        exact ⟨by simp only [resolves, ← hb₁, Bool.false_and], hv₁⟩
    | letE T X B =>
      obtain ⟨t, x, b', hvw, ht, hx, hb, hdt, hdx, hdb⟩ := decodeE_letE_inv he
      rw [hvw] at hi
      simp only [dite_eq_left ht, dite_eq_left hx, dite_eq_left hb] at hi
      rcases crThen_eq_some hi with ⟨v₁, h₁, h₂⟩ | ⟨h₁, rfl⟩
      · obtain ⟨hb₁, hv₁⟩ := ih t ht hv hdt h₁
        rcases crThen_eq_some h₂ with ⟨v₂, h₃, h₄⟩ | ⟨h₃, rfl⟩
        · obtain ⟨hb₂, hv₂⟩ := ih x hx hv₁ hdx h₃
          rcases crThen_eq_some h₄ with ⟨v₃, h₅, h₆⟩ | ⟨h₅, rfl⟩
          · obtain ⟨hb₃, hv₃⟩ := ih b' hb hv₂ hdb h₅
            simp only [Option.some.injEq, Prod.mk.injEq] at h₆
            obtain ⟨rfl, rfl⟩ := h₆
            have hr : resolves env (Expr.letE T X B) = true := by
              simp only [resolves, ← hb₁, ← hb₂, ← hb₃, Bool.and_self]
            exact ⟨hr.symm, hv₃.insert he hr⟩
          · obtain ⟨hb₃, hv₃⟩ := ih b' hb hv₂ hdb h₅
            exact ⟨by simp only [resolves, ← hb₁, ← hb₂, ← hb₃, Bool.and_false], hv₃⟩
        · obtain ⟨hb₂, hv₂⟩ := ih x hx hv₁ hdx h₃
          exact ⟨by simp only [resolves, ← hb₁, ← hb₂, Bool.and_false, Bool.false_and],
            hv₂⟩
      · obtain ⟨hb₁, hv₁⟩ := ih t ht hv hdt h₁
        exact ⟨by simp only [resolves, ← hb₁, Bool.false_and], hv₁⟩
    | proj S i X =>
      obtain ⟨sh, xh, hvw, hs, hx, hds, hdx⟩ := decodeE_proj_inv he
      rw [hvw] at hi
      simp only [dite_eq_left hx] at hi
      have hfs := findV_isSome henv hds
      split at hi
      · next hfound =>
        rcases crThen_eq_some hi with ⟨v₁, h₁, h₂⟩ | ⟨h₁, rfl⟩
        · obtain ⟨hb₁, hv₁⟩ := ih xh hx hv hdx h₁
          simp only [Option.some.injEq, Prod.mk.injEq] at h₂
          obtain ⟨rfl, rfl⟩ := h₂
          have hr : resolves env (Expr.proj S i X) = true := by
            simp only [resolves, ← hfs, hfound, ← hb₁, Bool.and_self]
          exact ⟨hr.symm, hv₁.insert he hr⟩
        · obtain ⟨hb₁, hv₁⟩ := ih xh hx hv hdx h₁
          exact ⟨by simp only [resolves, ← hfs, hfound, ← hb₁, Bool.and_false], hv₁⟩
      · next hnf =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        simp only [Bool.not_eq_true] at hnf
        exact ⟨by simp only [resolves, ← hfs, hnf, Bool.false_and], hv⟩

/-- `allLevelParamsDefined []` is the negation of `hasParam` on levels. -/
theorem level_allParamsDefined_nil : ∀ l : Level, l.allParamsDefined [] = !l.hasParam
  | .zero => rfl
  | .succ l => by simp only [Level.allParamsDefined, Level.hasParam, level_allParamsDefined_nil l]
  | .max a b => by
    simp only [Level.allParamsDefined, Level.hasParam, level_allParamsDefined_nil a,
      level_allParamsDefined_nil b, Bool.not_or]
  | .imax a b => by
    simp only [Level.allParamsDefined, Level.hasParam, level_allParamsDefined_nil a,
      level_allParamsDefined_nil b, Bool.not_or]
  | .param n => by simp [Level.allParamsDefined, Level.hasParam]

/-- `allLevelParamsDefined []` is the negation of `hasLevelParam` (the header bit's spec). -/
theorem allLevelParamsDefined_nil : ∀ e : Expr, e.allLevelParamsDefined [] = !e.hasLevelParam
  | .bvar _ => rfl
  | .lit _ => rfl
  | .sort u => by simp only [Expr.allLevelParamsDefined, Expr.hasLevelParam, level_allParamsDefined_nil]
  | .const _ us => by
    simp only [Expr.allLevelParamsDefined, Expr.hasLevelParam]
    induction us with
    | nil => rfl
    | cons u us ih => simp only [List.all_cons, List.any_cons, level_allParamsDefined_nil, ih, Bool.not_or]
  | .fvar _ t => by simp only [Expr.allLevelParamsDefined, Expr.hasLevelParam, allLevelParamsDefined_nil t]
  | .app f a => by
    simp only [Expr.allLevelParamsDefined, Expr.hasLevelParam, allLevelParamsDefined_nil f,
      allLevelParamsDefined_nil a, Bool.not_or]
  | .lam t b => by
    simp only [Expr.allLevelParamsDefined, Expr.hasLevelParam, allLevelParamsDefined_nil t,
      allLevelParamsDefined_nil b, Bool.not_or]
  | .forallE t b => by
    simp only [Expr.allLevelParamsDefined, Expr.hasLevelParam, allLevelParamsDefined_nil t,
      allLevelParamsDefined_nil b, Bool.not_or]
  | .letE t v b => by
    simp only [Expr.allLevelParamsDefined, Expr.hasLevelParam, allLevelParamsDefined_nil t,
      allLevelParamsDefined_nil v, allLevelParamsDefined_nil b, Bool.not_or, Bool.and_assoc]
  | .proj _ _ e => by simp only [Expr.allLevelParamsDefined, Expr.hasLevelParam, allLevelParamsDefined_nil e]

end ConLecheX86.Link.NatPins

namespace ConLecheX86.Link.NatPins

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins

/-! ## The monad: an accepted run, step by step -/

section WMRun

variable {σ α β : Type}

theorem wm_bind {m : WM σ α} {k : α → WM σ β} {s s'' : σ} {b : β}
    (h : (m >>= k) s = .ok (b, s'')) : ∃ a s', m s = .ok (a, s') ∧ k a s' = .ok (b, s'') := by
  simp only [bind, StateT.bind] at h
  cases hm : m s with
  | error e => rw [hm] at h; exact nomatch h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem wm_pure {a b : α} {s s' : σ} (h : (pure a : WM σ α) s = .ok (b, s')) : a = b ∧ s = s' := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h

theorem wm_exit {x : Exit} {s : σ} {p : α × σ} (h : (exitW x : WM σ α) s = .ok p) : False := by
  simp only [exitW] at h
  exact nomatch h

end WMRun

end ConLecheX86.Link.NatPins

namespace ConLecheX86.Link.NatPins

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins

/-! ## Records persist when the store grows -/

theorem mapM_some_of {α β : Type} {f g : α → Option β} (hfg : ∀ x y, f x = some y → g x = some y) :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → l.mapM g = some r
  | [], _, h => h
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact ⟨b, hfg a b hb, bs, mapM_some_of hfg hbs, rfl⟩

theorem decCaps_ext {st st' : Store} (hx : Ext st st') {c : IndCapsH} {k : IndCaps}
    (h : st.decCaps c = some k) : st'.decCaps c = some k := by
  simp only [decCaps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, decNs_ext hx ha, b, decNs_ext hx hb, rfl⟩

theorem decFire_ext {st st' : Store} (hx : Ext st st') {f : RecRuleFireH} {r : RecRuleFire}
    (h : st.decFire f = some r) : st'.decFire f = some r := by
  cases f with
  | plain => exact h
  | nested lv ps =>
    simp only [decFire, decLs, decEs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, mapM_some_of (fun _ _ => decodeL_ext hx) ha, b,
      mapM_some_of (fun _ _ => decodeE_ext hx) hb, rfl⟩
  | levels lv =>
    simp only [decFire, decLs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, mapM_some_of (fun _ _ => decodeL_ext hx) ha, rfl⟩

theorem decRule_ext {st st' : Store} (hx : Ext st st') {r : RecRuleH} {R : RecRule}
    (h : st.decRule r = some R) : st'.decRule r = some R := by
  simp only [decRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ⟨a, decodeN_ext hx ha, b, decFire_ext hx hb, c, decodeE_ext hx hc, rfl⟩

theorem decCI_ext {st st' : Store} (hx : Ext st st') {c : CInfoH} {ci : ConstantInfo}
    (h : st.decCI c = some ci) : st'.decCI c = some ci := by
  cases c with
  | axiomInfo v =>
    simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, decCV_ext hx ha, rfl⟩
  | defnInfo v x hh =>
    simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, decCV_ext hx ha, b, decodeE_ext hx hb, rfl⟩
  | thmInfo v =>
    simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, decCV_ext hx ha, rfl⟩
  | indInfo v cc =>
    simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, decCV_ext hx ha, b, decCaps_ext hx hb, rfl⟩
  | ctorInfo v nP nF T =>
    simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, decCV_ext hx ha, b, decodeN_ext hx hb, rfl⟩
  | recInfo v mI rP isK rs =>
    simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨a, decCV_ext hx ha, b, mapM_some_of (fun _ _ => decRule_ext hx) hb, rfl⟩

/-- The constructor of a record on handles and of a con-leche record. -/
def ciHTag : CInfoH → Nat
  | .axiomInfo .. => 0 | .defnInfo .. => 1 | .thmInfo .. => 2 | .indInfo .. => 3 | .ctorInfo .. => 4
  | .recInfo .. => 5

def ciTag : ConstantInfo → Nat
  | .axiomInfo .. => 0 | .defnInfo .. => 1 | .thmInfo .. => 2 | .indInfo .. => 3 | .ctorInfo .. => 4
  | .recInfo .. => 5

theorem decCI_tag {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    ciHTag c = ciTag ci := by
  cases c <;>
    (simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
     first
       | (obtain ⟨_, _, rfl⟩ := h; rfl)
       | (obtain ⟨_, _, _, _, rfl⟩ := h; rfl))

theorem decCI_defn {st : Store} {v : CValH} {x : Handle} {hh : ReducibilityHint} {ci : ConstantInfo}
    (h : st.decCI (.defnInfo v x hh) = some ci) :
    ∃ cv e, ci = .defnInfo cv e hh ∧ st.decCV v = some cv ∧ st.decodeE x = some e := by
  simp only [decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, b, rfl, ha, hb⟩

theorem decNs_isEmpty {st : Store} :
    ∀ {hs : List Handle} {Ns : List Name}, st.decNs hs = some Ns → hs.isEmpty = Ns.isEmpty
  | [], Ns, h => by
    simp only [decNs, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | a :: hs, Ns, h => by
    simp only [decNs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl

/-! ## A lookup at the view and the con-leche lookup -/

def ORel (st : Store) : Option CInfoH → Option ConstantInfo → Prop
  | none, none => True
  | some c, some ci => st.decCI c = some ci
  | _, _ => False

theorem ORel.ext {st st' : Store} (hx : Ext st st') :
    ∀ {o : Option CInfoH} {fo : Option ConstantInfo}, ORel st o fo → ORel st' o fo
  | none, none, _ => trivial
  | some _, some _, h => decCI_ext hx h
  | none, some _, h => h.elim
  | some _, none, h => h.elim

theorem findV_ORel {st : Store} {W : EnvV} {envW : Env} (henv : EnvOKV st W envW) {n : Handle}
    {N : Name} (hd : st.decodeN n = some N) : ORel st (W.findV st n) (envW.find? N) := by
  have hf := henv.find n N hd
  cases h : W.findV st n with
  | none =>
    rw [h] at hf
    simp only [Option.bind_none] at hf
    rw [← hf]; trivial
  | some c =>
    obtain ⟨ci, hci⟩ := findV_decodes henv h
    rw [h] at hf
    simp only [Option.bind_some, hci] at hf
    rw [← hf]; exact hci

theorem ORel.isSome {st : Store} : ∀ {o : Option CInfoH} {fo : Option ConstantInfo}, ORel st o fo →
    o.isSome = fo.isSome
  | none, none, _ => rfl
  | some _, some _, _ => rfl
  | none, some _, h => h.elim
  | some _, none, h => h.elim

end ConLecheX86.Link.NatPins

namespace ConLecheX86.Link.NatPins

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins

/-! ## What the arms' links assume of the core and its state: `ArmEnv` -/

/-- **The hypotheses of the arms' links**, at the core's invariant `KOK s V env` (`V` the core's view, `env`
the environment it denotes). `defeq`, `infer`: M3's link L-RED at the two entry points the arms call (the form
of `CoreSpec.defeq` / `CoreSpec.infer`: an accepted call on arguments that decode to terms well scoped at the
depth keeps `KOK`, only grows the store, and returns the pure operation's value at `env`). `wf`, `envOK`: what
`KOK` gives (`WF`, the view's invariant). `store_with`: replacing the store is what `withStore` does. `grow`:
an intern of the arm (a `Grows` step: only nodes whose children decode are added), onto a well-formed store
(the argument order of `CoreSpec.grow`; the arms pass the `WF` that `Grows.wf_ext` gives), keeps `KOK`; a hypothesis on
the core's invariant, not provable here: `EnvOKV` alone does not survive an intern (a stale name
word at a handle above the store's top would start to count once that handle is allocated). -/
structure ArmEnv (C : CoreI) (KOK : C.CS → EnvV → Env → Prop) : Prop where
  defeq : ∀ {s s' : C.CS} {V : EnvV} {env : Env} {d : Nat} {a b : Handle} {ea eb : Expr} {x : Bool},
    KOK s V env → (C.store s).decodeE a = some ea → (C.store s).decodeE b = some eb →
    Expr.WScoped d ea → Expr.WScoped d eb →
    C.defeq V d a b s = .ok (x, s') →
      KOK s' V env ∧ (C.store s).Ext (C.store s') ∧ (pureOps .verified).isDefEq env d ea eb = .ok x
  infer : ∀ {s s' : C.CS} {V : EnvV} {env : Env} {d : Nat} {h r : Handle} {e : Expr},
    KOK s V env → (C.store s).decodeE h = some e → Expr.WScoped d e →
    C.infer V d h s = .ok (r, s') →
      KOK s' V env ∧ (C.store s).Ext (C.store s') ∧
      ∃ v, (C.store s').decodeE r = some v ∧ Expr.WScoped d v ∧
        (pureOps .verified).inferType env d e = .ok v
  wf : ∀ {s : C.CS} {V : EnvV} {env : Env}, KOK s V env → (C.store s).WF
  ctx : ∀ {s : C.CS} {V : EnvV} {env : Env}, KOK s V env → (C.store s).ctx = []
  envOK : ∀ {s : C.CS} {V : EnvV} {env : Env}, KOK s V env → EnvOKV (C.store s) V env
  store_with : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st
  grow : ∀ {s : C.CS} {V : EnvV} {env : Env} {st' : Store}, KOK s V env → Grows (C.store s) st' →
    st'.WF → KOK (C.withStore s st') V env
  growK : ∀ {s : C.CS} {V : EnvV} {env : Env} {st' : Store}, KOK s V env → Kept.Grows (C.store s) st' →
    st'.WF → KOK (C.withStore s st') V env

/-- **The view an arm reads at**: the core's view `V` itself, or `V` with one record `c` consed in front that
decodes to `Ci` (con-leche's `fe.overlay [ci]`, the pure arms' `⟨ci :: env.consts, env.tables⟩`). -/
def Den (st : Store) (V : EnvV) (env : Env) (W : EnvV) (envW : Env) : Prop :=
  (W = V ∧ envW = env) ∨
    ∃ c Ci, W = V.pushOvl c ∧ envW = ⟨Ci :: env.consts, env.tables⟩ ∧ st.decCI c = some Ci

theorem Den.base (st : Store) (V : EnvV) (env : Env) : Den st V env V env := .inl ⟨rfl, rfl⟩

theorem Den.ext {st st' : Store} {V W : EnvV} {env envW : Env} (hx : Ext st st')
    (h : Den st V env W envW) : Den st' V env W envW := by
  rcases h with h | ⟨c, Ci, h₁, h₂, h₃⟩
  · exact .inl h
  · exact .inr ⟨c, Ci, h₁, h₂, decCI_ext hx h₃⟩

theorem Den.envOK {st : Store} {V W : EnvV} {env envW : Env} (hwf : st.WF) (henv : EnvOKV st V env)
    (h : Den st V env W envW) : EnvOKV st W envW := by
  rcases h with ⟨rfl, rfl⟩ | ⟨c, Ci, rfl, rfl, h₃⟩
  · exact henv
  · exact envOKV_pushOvl hwf henv h₃

/-- One accepted stretch of an arm: the invariant at the end, the store only grown. -/
def Step (C : CoreI) (KOK : C.CS → EnvV → Env → Prop) (V : EnvV) (env : Env) (s s' : C.CS) : Prop :=
  KOK s' V env ∧ (C.store s).Ext (C.store s')

/-- One pin variant interned keeps the store well formed and only grows it (M6's `setH_grows`, with the
invariant it carries kept; by `delta`, no equation lemma of M6's definition made here). -/
theorem setH_wfGrows {anonH lzH : Handle} {st st' : Store} {d : Pins.PDump} {p : Pins.PinSetH}
    (hwf : st.WF) (hin : InlineOK st anonH lzH) (hs : Pins.setH anonH lzH d st = some (p, st')) :
    st'.WF ∧ Kept.Grows st st' := by
  delta Pins.setH at hs
  obtain ⟨tc, st1, h1, hs1⟩ := sb_bind_eq_some.1 hs
  obtain ⟨hops, st2, h2, hs2⟩ := sb_bind_eq_some.1 hs1
  obtain ⟨sel, st3, h3, hs3⟩ := sb_bind_eq_some.1 hs2
  obtain ⟨-, rfl⟩ := need_eq_some.1 h3
  obtain ⟨rfl, rfl⟩ := sb_pure_eq_some.1 hs3
  rw [lift_apply] at h1
  obtain ⟨w1, g1, -⟩ := PinsG.grows_internS hwf h1
  obtain ⟨⟨w2, -⟩, g2⟩ := PinsG.sb_mapM_grows (I := fun s => s.WF ∧ InlineOK s anonH lzH)
    (f := Pins.opH anonH lzH) (fun hI hb => PinsG.opH_growsI hI hb) ⟨w1, hin.ext g1.ext⟩ h2
  exact ⟨w2, g1.trans g2⟩

/-- **`pn_variant` keeps the store well formed and only grows it** (M6's `pnVariant_grows` with `WF`). -/
theorem pnVariant_wfGrows {anonH lzH : Handle} {k : Nat} {st st' : Store} {ps ps' : Pins.PinSt}
    {r : Option Pins.PinSetH} (hwf : st.WF) (hin : InlineOK st anonH lzH)
    (h : Pins.pnVariant anonH lzH k st ps = .ok (r, st', ps')) : st'.WF ∧ Kept.Grows st st' := by
  delta Pins.pnVariant at h
  repeat' (first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h;
        exact ⟨hwf, Kept.Grows.refl _⟩)
    | (cases h; done)
    | (next p0 st0 hset =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact setH_wfGrows hwf hin hset)
    | split at h)

section Steps

variable {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} {V : EnvV} {env : Env}

theorem Step.refl {s : C.CS} (hk : KOK s V env) : Step C KOK V env s s := ⟨hk, Ext.refl _⟩

theorem Step.trans {s₀ s₁ s₂ : C.CS} (h₁ : Step C KOK V env s₀ s₁) (h₂ : Step C KOK V env s₁ s₂) :
    Step C KOK V env s₀ s₂ :=
  ⟨h₂.1, Ext.trans h₁.2 h₂.2⟩

theorem Step.of_eq {s s' : C.CS} (hk : KOK s V env) (h : s' = s) : Step C KOK V env s s' := by
  subst h; exact Step.refl hk

theorem liftStore_ok {α : Type} {f : Store → Option (α × Store)} {s s' : C.CS} {a : α}
    (h : C.liftStore f s = .ok (a, s')) : ∃ st', f (C.store s) = some (a, st') ∧ s' = C.withStore s st' := by
  unfold CoreI.liftStore at h
  split at h
  · next a' st' hf =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨st', hf, rfl⟩
  · exact nomatch h

theorem lift_spec (A : ArmEnv C KOK) {α : Type} {f : Store → Option (α × Store)} {s s' : C.CS} {a : α}
    (hk : KOK s V env) (hg : ∀ st', f (C.store s) = some (a, st') → Grows (C.store s) st')
    (h : C.liftStore f s = .ok (a, s')) :
    Step C KOK V env s s' ∧ f (C.store s) = some (a, C.store s') := by
  obtain ⟨st', hf, rfl⟩ := liftStore_ok h
  have hgr := hg st' hf
  refine ⟨⟨A.grow hk hgr (hgr.wf_ext (A.wf hk)).1, ?_⟩, ?_⟩
  · rw [A.store_with]; exact (hgr.wf_ext (A.wf hk)).2
  · rw [A.store_with]; exact hf

/-- **`pn_variant` on the core's state**: a step (the store only grows), the inline handles kept. -/
theorem pnVariantW_spec (A : ArmEnv C KOK) {inl : Handle × Handle} {k : Nat} {pst pst' : Pins.PinSt}
    {r : Option Pins.PinSetH} {s s' : C.CS} (hk : KOK s V env) (hin : InlineOK (C.store s) inl.1 inl.2)
    (h : pnVariantW C inl k pst s = .ok ((r, pst'), s')) :
    Step C KOK V env s s' ∧ InlineOK (C.store s') inl.1 inl.2 := by
  delta pnVariantW at h
  split at h
  next r0 st' p' hp =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, -⟩, rfl⟩ := h
    obtain ⟨hwf', hg⟩ := pnVariant_wfGrows (A.wf hk) hin hp
    have hx : (C.store s).Ext (C.store (C.withStore s st')) := by rw [A.store_with]; exact hg.ext
    exact ⟨⟨A.growK hk hg hwf', hx⟩, hin.ext hx⟩
  · exact nomatch h

theorem getSt_ok {s s' : C.CS} {a : Store} (h : getSt C s = .ok (a, s')) : a = C.store s ∧ s' = s := by
  simp only [getSt, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem nameOf_ok {s s' : C.CS} {h : Handle} {N : Name} (hr : nameOf C h s = .ok (N, s')) :
    (C.store s).decodeN h = some N ∧ s' = s := by
  unfold nameOf at hr
  split at hr
  · next N' hd =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hd, rfl⟩
  · exact nomatch hr

theorem nameH_spec (A : ArmEnv C KOK) {s s' : C.CS} {N : Name} {n : Handle} (hk : KOK s V env)
    (hr : nameH C N s = .ok (n, s')) : Step C KOK V env s s' ∧ (C.store s').decodeN n = some N := by
  obtain ⟨hs, hf⟩ := lift_spec A hk (fun st' hi => (internNameT_spec N (A.wf hk) hi).1) hr
  exact ⟨hs, (internNameT_spec N (A.wf hk) hf).2⟩

theorem exprH_spec (A : ArmEnv C KOK) {s s' : C.CS} {e : Expr} {h : Handle} (hk : KOK s V env)
    (hr : exprH C e s = .ok (h, s')) : Step C KOK V env s s' ∧ (C.store s').decodeE h = some e := by
  obtain ⟨hs, hf⟩ := lift_spec A hk (fun st' hi => (internExprT_spec (A.ctx hk) (A.wf hk) hi).1) hr
  exact ⟨hs, (internExprT_spec (A.ctx hk) (A.wf hk) hf).2⟩

/-- **`isExpr` is the term compare**. -/
theorem isExpr_spec (A : ArmEnv C KOK) {s s' : C.CS} {h : Handle} {E T : Expr} {b : Bool}
    (hk : KOK s V env) (hd : (C.store s).decodeE h = some E) (hr : isExpr C h T s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = (E == T) := by
  unfold isExpr at hr
  obtain ⟨t, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs, hdT⟩ := exprH_spec A hk h₁
  obtain ⟨rfl, rfl⟩ := wm_pure h₂
  exact ⟨hs, (beq_decodeE (A.wf hs.1) (decodeE_ext hs.2 hd) hdT).symm⟩

/-- `findN`: the lookup by an interned name. -/
theorem findN_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {N : Name}
    {o : Option CInfoH} (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hr : findN C W N s = .ok (o, s')) :
    Step C KOK V env s s' ∧ ORel (C.store s') o (envW.find? N) := by
  unfold findN at hr
  obtain ⟨n, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs, hdn⟩ := nameH_spec A hk h₁
  obtain ⟨st, s₂, h₃, h₄⟩ := wm_bind h₂
  obtain ⟨rfl, rfl⟩ := getSt_ok h₃
  obtain ⟨rfl, rfl⟩ := wm_pure h₄
  exact ⟨hs, findV_ORel ((hD.ext hs.2).envOK (A.wf hs.1) (A.envOK hs.1)) hdn⟩

/-- `findHd`: the lookup by a name handle. -/
theorem findHd_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {c : Handle} {N : Name}
    {o : Option CInfoH} (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hc : (C.store s).decodeN c = some N) (hr : findHd C W c s = .ok (o, s')) :
    s' = s ∧ ORel (C.store s) o (envW.find? N) := by
  unfold findHd at hr
  obtain ⟨st, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨rfl, rfl⟩ := getSt_ok h₁
  obtain ⟨rfl, rfl⟩ := wm_pure h₂
  exact ⟨rfl, findV_ORel (hD.envOK (A.wf hk) (A.envOK hk)) hc⟩

/-- `closed0H` is `looseBVarsBounded 0` (where it does not give up). -/
theorem closed0H_spec (A : ArmEnv C KOK) {s s' : C.CS} {e : Handle} {E : Expr} {b : Bool}
    (hk : KOK s V env) (hd : (C.store s).decodeE e = some E) (hr : closed0H C e s = .ok (b, s')) :
    s' = s ∧ b = E.looseBVarsBounded 0 := by
  unfold closed0H at hr
  split at hr
  · exact nomatch hr
  · next hne =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hle, hlt⟩ := lbr_spec (A.wf hk) hd
    have hb := hlt (Nat.lt_of_le_of_ne hle hne)
    refine ⟨rfl, ?_⟩
    rw [hb]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, Expr.looseBVarsBounded_iff]
    exact ⟨fun h => Nat.le_of_eq h, fun h => Nat.le_zero.mp h⟩

/-- `noFvarH` is `!hasFvar`. -/
theorem noFvarH_spec (A : ArmEnv C KOK) {s s' : C.CS} {e : Handle} {E : Expr} {b : Bool}
    (hk : KOK s V env) (hd : (C.store s).decodeE e = some E) (hr : noFvarH C e s = .ok (b, s')) :
    s' = s ∧ b = !E.hasFvar := by
  simp only [noFvarH, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨rfl, by rw [hasFV_spec (A.wf hk) hd]⟩

/-- `constsResolveH` is `resolves` at the view's environment. -/
theorem constsResolveH_res (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env}
    {fl : Bool × Bool × Bool} {e : Handle} {E : Expr} {b : Bool}
    (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hfl : fl = (natLitFlag envW, strLitFlag envW))
    (hd : (C.store s).decodeE e = some E) (hr : constsResolveH C W fl e s = .ok (b, s')) :
    s' = s ∧ b = resolves envW E := by
  unfold NatPins.constsResolveH at hr
  split at hr
  · next b' vis' hc =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    subst hfl
    exact ⟨rfl, (crGo_spec (A.wf hk) (hD.envOK (A.wf hk) (A.envOK hk)) rfl rfl e
      (VisOK.empty _ _) hd hc).1⟩
  · exact nomatch hr

/-- `constsResolveH` is `Expr.constsResolve` at the view's environment, on a term whose two resolutions agree. -/
theorem constsResolveH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env}
    {fl : Bool × Bool × Bool} {e : Handle} {E : Expr} {b : Bool}
    (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hfl : fl = (natLitFlag envW, strLitFlag envW)) (hE : ResEq envW E)
    (hd : (C.store s).decodeE e = some E) (hr : constsResolveH C W fl e s = .ok (b, s')) :
    s' = s ∧ b = E.constsResolve envW := by
  obtain ⟨h₁, h₂⟩ := constsResolveH_res A hk hD hfl hd hr
  exact ⟨h₁, h₂.trans hE⟩

end Steps

end ConLecheX86.Link.NatPins

namespace ConLecheX86.Link.NatPins

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins

theorem ite_bool_true {α : Type} {a b : α} : (if true = true then a else b) = a := rfl
theorem ite_bool_false {α : Type} {a b : α} : (if false = true then a else b) = b := rfl

theorem natSuccOk_ctor (cv : ConstantVal) (nP nF : Nat) (T : Name) :
    natSuccOk (some (.ctorInfo cv nP nF T)) =
      (cv.levelParams.isEmpty && cv.type == .forallE (.const natName []) (.const natName [])) := by
  simp only [natSuccOk]
  congr 1
  split
  · next c1 c2 h =>
    rw [h]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, Expr.forallE.injEq, Expr.const.injEq, and_true]
  · next h =>
    symm
    rw [beq_eq_false_iff_ne]
    intro he
    exact h _ _ he

section Guards

variable {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} {V : EnvV} {env : Env}

/-- The four syntactic guards of a pinned term. -/
theorem termGuardH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env}
    {fl : Bool × Bool × Bool} {e : Handle} {E : Expr} {b : Bool}
    (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hfl : fl = (natLitFlag envW, strLitFlag envW)) (hE : ResEq envW E)
    (hd : (C.store s).decodeE e = some E) (hr : termGuardH C W fl e s = .ok (b, s')) :
    s' = s ∧ b = (E.looseBVarsBounded 0 && !E.hasFvar && E.allLevelParamsDefined [] &&
      E.constsResolve envW) := by
  unfold termGuardH at hr
  obtain ⟨b₁, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨rfl, hb₁⟩ := closed0H_spec A hk hd h₁
  subst hb₁
  cases hc : E.looseBVarsBounded 0
  · rw [hc, ite_bool_false] at h₂
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨rfl, rfl⟩
  · rw [hc, ite_bool_true] at h₂
    obtain ⟨b₂, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨rfl, hb₂⟩ := noFvarH_spec A hk hd h₃
    subst hb₂
    cases hf : E.hasFvar
    · rw [hf, Bool.not_false, ite_bool_true] at h₄
      obtain ⟨st, s₃, h₅, h₆⟩ := wm_bind h₄
      obtain ⟨rfl, rfl⟩ := getSt_ok h₅
      rw [hasLP_spec (A.wf hk) hd, ← allLevelParamsDefined_nil] at h₆
      cases hl : E.allLevelParamsDefined []
      · rw [hl, ite_bool_false] at h₆
        obtain ⟨rfl, rfl⟩ := wm_pure h₆
        exact ⟨rfl, rfl⟩
      · rw [hl, ite_bool_true] at h₆
        obtain ⟨rfl, hb⟩ := constsResolveH_spec A hk hD hfl hE hd h₆
        exact ⟨rfl, by rw [hb]; rfl⟩
    · rw [hf, Bool.not_true, ite_bool_false] at h₄
      obtain ⟨rfl, rfl⟩ := wm_pure h₄
      exact ⟨rfl, rfl⟩

theorem allFoundH_spec (A : ArmEnv C KOK) {W : EnvV} {envW : Env} :
    ∀ (ns : List Name) {s s' : C.CS} {b : Bool}, KOK s V env → Den (C.store s) V env W envW →
      allFoundH C W ns s = .ok (b, s') →
      Step C KOK V env s s' ∧ b = ns.all (fun n => (envW.find? n).isSome)
  | [], s, s', b, hk, _, hr => by
    simp only [allFoundH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | n :: ns, s, s', b, hk, hD, hr => by
    simp only [allFoundH] at hr
    obtain ⟨o, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, ho⟩ := findN_spec A hk hD h₁
    have hiso := ho.isSome
    cases hb : o.isSome
    · rw [hb, ite_bool_false] at h₂
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      rw [hb] at hiso
      exact ⟨hs₁, by simp only [List.all_cons, ← hiso, Bool.false_and]⟩
    · rw [hb, ite_bool_true] at h₂
      obtain ⟨hs₂, hb₂⟩ := allFoundH_spec A ns hs₁.1 (hD.ext hs₁.2) h₂
      rw [hb] at hiso
      exact ⟨hs₁.trans hs₂, by simp only [List.all_cons, ← hiso, Bool.true_and, hb₂]⟩

theorem litFlagsH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {fl : Bool × Bool × Bool}
    (hk : KOK s V env) (hD : Den (C.store s) V env W envW) (hr : litFlagsH C W s = .ok (fl, s')) :
    Step C KOK V env s s' ∧ fl = (natLitFlag envW, strLitFlag envW) := by
  unfold litFlagsH at hr
  obtain ⟨a, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, ha⟩ := allFoundH_spec A _ hk hD h₁
  obtain ⟨b, s₂, h₃, h₄⟩ := wm_bind h₂
  obtain ⟨hs₂, hb⟩ := allFoundH_spec A _ hs₁.1 (hD.ext hs₁.2) h₃
  have hs₁₂ := hs₁.trans hs₂
  obtain ⟨c, s₃, h₅, h₆⟩ := wm_bind h₄
  obtain ⟨hs₃, hc⟩ := allFoundH_spec A _ hs₁₂.1 (hD.ext hs₁₂.2) h₅
  obtain ⟨rfl, rfl⟩ := wm_pure h₆
  refine ⟨hs₁₂.trans hs₃, ?_⟩
  subst ha hb hc
  simp only [natLitFlag, strLitFlag, strLitKept, strLitStored, byteLitStored, natLitStored, byteLitNames,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

/-- `natIndOkH` is `natIndOk` of the con-leche lookup. -/
theorem natIndOkH_spec (A : ArmEnv C KOK) {s s' : C.CS} {o : Option CInfoH} {fo : Option ConstantInfo}
    {b : Bool} (hk : KOK s V env) (ho : ORel (C.store s) o fo) (hr : natIndOkH C o s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = natIndOk fo := by
  unfold natIndOkH at hr
  match o, fo, ho with
  | none, none, _ =>
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | none, some _, h => exact h.elim
  | some _, none, h => exact h.elim
  | some c, some ci, hci =>
    have htag := decCI_tag hci
    cases c <;> cases ci <;> simp only [ciHTag, ciTag] at htag <;>
      first
        | exact absurd htag (by decide)
        | (obtain ⟨rfl, rfl⟩ := wm_pure hr; exact ⟨Step.refl hk, rfl⟩)
        | skip
    case indInfo.indInfo cvh caps cv caps' =>
    have hcv : (C.store s).decCV cvh = some cv := decCI_cv hci
    obtain ⟨-, hlp, hty⟩ := decCV_parts hcv
    simp only at hr
    rw [decNs_isEmpty hlp] at hr
    simp only [natIndOk]
    cases hE : cv.levelParams.isEmpty
    · rw [hE, ite_bool_false] at hr
      obtain ⟨rfl, rfl⟩ := wm_pure hr
      exact ⟨Step.refl hk, rfl⟩
    · rw [hE, ite_bool_true] at hr
      obtain ⟨hs, hb⟩ := isExpr_spec A hk hty hr
      exact ⟨hs, by rw [hb]; rfl⟩

/-- `natZeroOkH` is `natZeroOk` of the con-leche lookup. -/
theorem natZeroOkH_spec (A : ArmEnv C KOK) {s s' : C.CS} {o : Option CInfoH} {fo : Option ConstantInfo}
    {b : Bool} (hk : KOK s V env) (ho : ORel (C.store s) o fo) (hr : natZeroOkH C o s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = natZeroOk fo := by
  unfold natZeroOkH at hr
  match o, fo, ho with
  | none, none, _ =>
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | none, some _, h => exact h.elim
  | some _, none, h => exact h.elim
  | some c, some ci, hci =>
    have htag := decCI_tag hci
    cases c <;> cases ci <;> simp only [ciHTag, ciTag] at htag <;>
      first
        | exact absurd htag (by decide)
        | (obtain ⟨rfl, rfl⟩ := wm_pure hr; exact ⟨Step.refl hk, rfl⟩)
        | skip
    case ctorInfo.ctorInfo cvh nP nF T cv nP' nF' T' =>
    have hcv : (C.store s).decCV cvh = some cv := decCI_cv hci
    obtain ⟨-, hlp, hty⟩ := decCV_parts hcv
    simp only at hr
    rw [decNs_isEmpty hlp] at hr
    simp only [natZeroOk]
    cases hE : cv.levelParams.isEmpty
    · rw [hE, ite_bool_false] at hr
      obtain ⟨rfl, rfl⟩ := wm_pure hr
      exact ⟨Step.refl hk, rfl⟩
    · rw [hE, ite_bool_true] at hr
      obtain ⟨hs, hb⟩ := isExpr_spec A hk hty hr
      exact ⟨hs, by rw [hb]; rfl⟩

/-- `natSuccOkH` is `natSuccOk` of the con-leche lookup. -/
theorem natSuccOkH_spec (A : ArmEnv C KOK) {s s' : C.CS} {o : Option CInfoH} {fo : Option ConstantInfo}
    {b : Bool} (hk : KOK s V env) (ho : ORel (C.store s) o fo) (hr : natSuccOkH C o s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = natSuccOk fo := by
  unfold natSuccOkH at hr
  match o, fo, ho with
  | none, none, _ =>
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | none, some _, h => exact h.elim
  | some _, none, h => exact h.elim
  | some c, some ci, hci =>
    have htag := decCI_tag hci
    cases c <;> cases ci <;> simp only [ciHTag, ciTag] at htag <;>
      first
        | exact absurd htag (by decide)
        | (obtain ⟨rfl, rfl⟩ := wm_pure hr; exact ⟨Step.refl hk, rfl⟩)
        | skip
    case ctorInfo.ctorInfo cvh nP nF T cv nP' nF' T' =>
    have hcv : (C.store s).decCV cvh = some cv := decCI_cv hci
    obtain ⟨-, hlp, hty⟩ := decCV_parts hcv
    simp only at hr
    rw [decNs_isEmpty hlp] at hr
    rw [natSuccOk_ctor]
    cases hE : cv.levelParams.isEmpty
    · rw [hE, ite_bool_false] at hr
      obtain ⟨rfl, rfl⟩ := wm_pure hr
      exact ⟨Step.refl hk, rfl⟩
    · rw [hE, ite_bool_true] at hr
      obtain ⟨hs, hb⟩ := isExpr_spec A hk hty hr
      exact ⟨hs, by rw [hb]; rfl⟩

/-- `natLitSupportedH` is `natLitSupported` at the view's environment. -/
theorem natLitSupportedH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {b : Bool}
    (hk : KOK s V env) (hD : Den (C.store s) V env W envW) (hr : natLitSupportedH C W s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = natLitSupported envW := by
  unfold natLitSupportedH at hr
  obtain ⟨o₁, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, ho₁⟩ := findN_spec A hk hD h₁
  obtain ⟨b₁, s₂, h₃, h₄⟩ := wm_bind h₂
  obtain ⟨hs₂, hb₁⟩ := natIndOkH_spec A hs₁.1 ho₁ h₃
  have hs₁₂ := hs₁.trans hs₂
  subst hb₁
  simp only [natLitSupported]
  cases hI : natIndOk (envW.find? natName)
  · rw [hI, ite_bool_false] at h₄
    obtain ⟨rfl, rfl⟩ := wm_pure h₄
    exact ⟨hs₁₂, rfl⟩
  · rw [hI, ite_bool_true] at h₄
    obtain ⟨o₂, s₃, h₅, h₆⟩ := wm_bind h₄
    obtain ⟨hs₃, ho₂⟩ := findN_spec A hs₁₂.1 (hD.ext hs₁₂.2) h₅
    obtain ⟨b₂, s₄, h₇, h₈⟩ := wm_bind h₆
    obtain ⟨hs₄, hb₂⟩ := natZeroOkH_spec A hs₃.1 ho₂ h₇
    have hs₁₄ := (hs₁₂.trans hs₃).trans hs₄
    subst hb₂
    cases hZ : natZeroOk (envW.find? natZeroName)
    · rw [hZ, ite_bool_false] at h₈
      obtain ⟨rfl, rfl⟩ := wm_pure h₈
      exact ⟨hs₁₄, rfl⟩
    · rw [hZ, ite_bool_true] at h₈
      obtain ⟨o₃, s₅, h₉, h₁₀⟩ := wm_bind h₈
      obtain ⟨hs₅, ho₃⟩ := findN_spec A hs₁₄.1 (hD.ext hs₁₄.2) h₉
      obtain ⟨hs₆, hb₃⟩ := natSuccOkH_spec A hs₅.1 ho₃ h₁₀
      exact ⟨(hs₁₄.trans hs₅).trans hs₆, by rw [hb₃]; rfl⟩

/-- The `Bool`-constructor clause of `natOpGuard` (its inline `match`, named). -/
def boolCtorOk (env : Env) (n : Name) : Bool :=
  match env.find? n with
  | some ci => ci.toConstantVal.levelParams.isEmpty && ci.toConstantVal.type == .const boolName []
  | none => false

theorem natOpGuard_eq (envW : Env) (c : Name) :
    natOpGuard envW c = (natLitSupported envW && (natOpDeps c).all (fun n => (envW.find? n).isSome) &&
      (if c = natBeqName || c = natBleName || natDivModNames.contains c then
        boolCtorOk envW boolTrueName && boolCtorOk envW boolFalseName else true)) := by
  unfold natOpGuard boolCtorOk
  rfl

/-- `boolCtorOkH` is `boolCtorOk`. -/
theorem boolCtorOkH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {n : Name} {b : Bool}
    (hk : KOK s V env) (hD : Den (C.store s) V env W envW) (hr : boolCtorOkH C W n s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = boolCtorOk envW n := by
  unfold boolCtorOkH at hr
  obtain ⟨o, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, ho⟩ := findN_spec A hk hD h₁
  unfold boolCtorOk
  match o, envW.find? n, ho with
  | none, none, _ =>
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨hs₁, rfl⟩
  | none, some _, h => exact h.elim
  | some _, none, h => exact h.elim
  | some c, some ci, hci =>
    obtain ⟨-, hlp, hty⟩ := decCV_parts (decCI_cv hci)
    simp only at h₂
    rw [decNs_isEmpty hlp] at h₂
    cases hE : ci.toConstantVal.levelParams.isEmpty
    · rw [hE, ite_bool_false] at h₂
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      exact ⟨hs₁, by simp only [hE, Bool.false_and]⟩
    · rw [hE, ite_bool_true] at h₂
      obtain ⟨hs₂, hb⟩ := isExpr_spec A hs₁.1 hty h₂
      exact ⟨hs₁.trans hs₂, by rw [hb]; simp only [hE, Bool.true_and]⟩

/-- `natOpGuardH` is `natOpGuard` at the view's environment. -/
theorem natOpGuardH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {N : Name} {b : Bool}
    (hk : KOK s V env) (hD : Den (C.store s) V env W envW) (hr : natOpGuardH C W N s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = natOpGuard envW N := by
  unfold natOpGuardH at hr
  rw [natOpGuard_eq]
  obtain ⟨b₁, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, hb₁⟩ := natLitSupportedH_spec A hk hD h₁
  subst hb₁
  cases hL : natLitSupported envW
  · rw [hL, ite_bool_false] at h₂
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨hs₁, rfl⟩
  · rw [hL, ite_bool_true] at h₂
    obtain ⟨b₂, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨hs₂, hb₂⟩ := allFoundH_spec A _ hs₁.1 (hD.ext hs₁.2) h₃
    have hs₁₂ := hs₁.trans hs₂
    subst hb₂
    cases hA : (natOpDeps N).all (fun n => (envW.find? n).isSome)
    · rw [hA, ite_bool_false] at h₄
      obtain ⟨rfl, rfl⟩ := wm_pure h₄
      exact ⟨hs₁₂, rfl⟩
    · rw [hA, ite_bool_true] at h₄
      cases hc : (N = natBeqName || N = natBleName || natDivModNames.contains N)
      · rw [hc, ite_bool_false] at h₄
        rw [ite_bool_false]
        obtain ⟨rfl, rfl⟩ := wm_pure h₄
        exact ⟨hs₁₂, rfl⟩
      · rw [hc, ite_bool_true] at h₄
        rw [ite_bool_true]
        obtain ⟨b₃, s₃, h₅, h₆⟩ := wm_bind h₄
        obtain ⟨hs₃, hb₃⟩ := boolCtorOkH_spec A hs₁₂.1 (hD.ext hs₁₂.2) h₅
        have hs₁₃ := hs₁₂.trans hs₃
        subst hb₃
        cases hT : boolCtorOk envW boolTrueName
        · rw [hT, ite_bool_false] at h₆
          obtain ⟨rfl, rfl⟩ := wm_pure h₆
          exact ⟨hs₁₃, rfl⟩
        · rw [hT, ite_bool_true] at h₆
          obtain ⟨hs₄, hb₄⟩ := boolCtorOkH_spec A hs₁₃.1 (hD.ext hs₁₃.2) h₆
          exact ⟨hs₁₃.trans hs₄, by rw [hb₄]; rfl⟩

/-- The `Bool` clause of `natOpCod` (its inline `match`, named). -/
def boolTyOk (env : Env) : Bool :=
  match env.find? boolName with
  | some ci => ci.toConstantVal.levelParams.isEmpty && ci.toConstantVal.type == .sort (.succ .zero)
  | none => false

theorem natOpCod_eq (envW : Env) (c : Name) (e : Expr) :
    natOpCod envW c e = (if c = natBeqName || c = natBleName then
      (e == .const boolName [] && boolTyOk envW) else e == .const natName []) := by
  unfold natOpCod boolTyOk
  rfl

/-- `natOpCodH` is `natOpCod`. -/
theorem natOpCodH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {N : Name} {e : Handle}
    {E : Expr} {b : Bool} (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hd : (C.store s).decodeE e = some E) (hr : natOpCodH C W N e s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = natOpCod envW N E := by
  unfold natOpCodH at hr
  rw [natOpCod_eq]
  cases hc : (N = natBeqName || N = natBleName)
  · (try rw [hc] at hr); rw [ite_bool_false] at hr ⊢
    exact isExpr_spec A hk hd hr
  · (try rw [hc] at hr); rw [ite_bool_true] at hr ⊢
    obtain ⟨b₁, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hb₁⟩ := isExpr_spec A hk hd h₁
    subst hb₁
    cases hB : (E == .const boolName [])
    · rw [hB, ite_bool_false] at h₂
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      exact ⟨hs₁, rfl⟩
    · rw [hB, ite_bool_true] at h₂
      obtain ⟨o, s₂, h₃, h₄⟩ := wm_bind h₂
      obtain ⟨hs₂, ho⟩ := findN_spec A hs₁.1 (hD.ext hs₁.2) h₃
      have hs₁₂ := hs₁.trans hs₂
      unfold boolTyOk
      match o, envW.find? boolName, ho with
      | none, none, _ =>
        obtain ⟨rfl, rfl⟩ := wm_pure h₄
        exact ⟨hs₁₂, rfl⟩
      | none, some _, h => exact h.elim
      | some _, none, h => exact h.elim
      | some c, some ci, hci =>
        obtain ⟨-, hlp, hty⟩ := decCV_parts (decCI_cv hci)
        simp only at h₄
        rw [decNs_isEmpty hlp] at h₄
        cases hE : ci.toConstantVal.levelParams.isEmpty
        · rw [hE, ite_bool_false] at h₄
          obtain ⟨rfl, rfl⟩ := wm_pure h₄
          exact ⟨hs₁₂, by simp only [hE, Bool.false_and, Bool.true_and]⟩
        · rw [hE, ite_bool_true] at h₄
          obtain ⟨hs₃, hb⟩ := isExpr_spec A hs₁₂.1 hty h₄
          exact ⟨hs₁₂.trans hs₃, by rw [hb]; simp only [hE, Bool.true_and]⟩

/-- A `forallE` view decodes to a `forallE`. -/
theorem view_forallE {st : Store} (hwf : st.WF) {h a b : Handle} {T : Expr}
    (hv : st.viewE? h = some (.forallE a b)) (hd : st.decodeE h = some T) :
    ∃ A B, T = .forallE A B ∧ st.decodeE a = some A ∧ st.decodeE b = some B := by
  rw [decodeE_of_view hwf hv] at hd
  cases ha : st.decodeE a with
  | none => simp only [ha, opt2] at hd; exact nomatch hd
  | some A =>
    cases hb : st.decodeE b with
    | none => simp only [ha, hb, opt2] at hd; exact nomatch hd
    | some B =>
      simp only [ha, hb, opt2, Option.some.injEq] at hd
      exact ⟨A, B, hd.symm, rfl, rfl⟩

/-- A term that is not a `forallE` has no `forallE` view. -/
theorem not_forallE_of_view {st : Store} {h : Handle} {T : Expr}
    (hd : st.decodeE h = some T) (hv : ∀ a b, st.viewE? h ≠ some (.forallE a b)) :
    ∀ A B, T ≠ .forallE A B := by
  intro A B hT
  subst hT
  obtain ⟨ty, b, hvw, -⟩ := decodeE_forallE_inv hd
  exact hv ty b hvw

/-- `natOpTyPinnedH` is `natOpTyPinned`. -/
theorem natOpTyPinnedH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {N : Name}
    {ty : Handle} {T : Expr} {b : Bool} (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hd : (C.store s).decodeE ty = some T) (hr : natOpTyPinnedH C W N ty s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = natOpTyPinned envW N T := by
  have hwf := A.wf hk
  unfold natOpTyPinnedH at hr
  obtain ⟨st, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hst, hs₁⟩ := getSt_ok h₁
  subst hst
  rw [hs₁] at h₂
  unfold natOpTyPinned
  by_cases hp : N = natPredName
  · rw [ite_eq_left hp] at h₂ ⊢
    generalize hv : (C.store s).viewE? ty = x at h₂
    cases x with
    | none =>
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      refine ⟨Step.refl hk, ?_⟩
      have hnf := not_forallE_of_view hd (fun a b h' => by rw [hv] at h'; simp at h')
      cases T <;> first | rfl | exact absurd rfl (hnf _ _)
    | some v =>
      cases v
      case forallE dom body =>
        obtain ⟨D, B, rfl, hdD, hdB⟩ := view_forallE hwf hv hd
        obtain ⟨b₁, s₂, h₃, h₄⟩ := wm_bind h₂
        obtain ⟨hs₂, hb₁⟩ := isExpr_spec A hk hdD h₃
        subst hb₁
        cases hN : (D == .const natName [])
        · rw [hN, ite_bool_false] at h₄
          obtain ⟨rfl, rfl⟩ := wm_pure h₄
          exact ⟨hs₂, by simp only [hN, Bool.false_and]⟩
        · rw [hN, ite_bool_true] at h₄
          obtain ⟨hs₃, hb⟩ := natOpCodH_spec A hs₂.1 (hD.ext hs₂.2) (decodeE_ext hs₂.2 hdB) h₄
          exact ⟨hs₂.trans hs₃, by simp only [hN, Bool.true_and, hb]⟩
      all_goals
        obtain ⟨rfl, rfl⟩ := wm_pure h₂
        refine ⟨Step.refl hk, ?_⟩
        have hnf := not_forallE_of_view hd (fun a b h' => by rw [hv] at h'; simp at h')
        cases T <;> first | rfl | exact absurd rfl (hnf _ _)
  · rw [ite_eq_right hp] at h₂ ⊢
    generalize hv : (C.store s).viewE? ty = x at h₂
    cases x with
    | none =>
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      refine ⟨Step.refl hk, ?_⟩
      have hnf := not_forallE_of_view hd (fun a b h' => by rw [hv] at h'; simp at h')
      cases T <;> first | rfl | exact absurd rfl (hnf _ _)
    | some v =>
      cases v
      case forallE dom b₁ =>
        obtain ⟨D, B₁, rfl, hdD, hdB₁⟩ := view_forallE hwf hv hd
        dsimp only at h₂
        generalize hv₂ : (C.store s).viewE? b₁ = y at h₂
        cases y with
        | none =>
          obtain ⟨rfl, rfl⟩ := wm_pure h₂
          refine ⟨Step.refl hk, ?_⟩
          have hnf := not_forallE_of_view hdB₁ (fun a b h' => by rw [hv₂] at h'; simp at h')
          cases B₁ <;> first | rfl | exact absurd rfl (hnf _ _)
        | some w =>
          cases w
          case forallE dom2 body =>
            obtain ⟨D2, B, rfl, hdD2, hdB⟩ := view_forallE hwf hv₂ hdB₁
            obtain ⟨c₁, s₂, h₃, h₄⟩ := wm_bind h₂
            obtain ⟨hs₂, hc₁⟩ := isExpr_spec A hk hdD h₃
            subst hc₁
            cases hN : (D == .const natName [])
            · rw [hN, ite_bool_false] at h₄
              obtain ⟨rfl, rfl⟩ := wm_pure h₄
              exact ⟨hs₂, by simp only [hN, Bool.false_and]⟩
            · rw [hN, ite_bool_true] at h₄
              obtain ⟨c₂, s₃, h₅, h₆⟩ := wm_bind h₄
              obtain ⟨hs₃, hc₂⟩ := isExpr_spec A hs₂.1 (decodeE_ext hs₂.2 hdD2) h₅
              have hs₂₃ := hs₂.trans hs₃
              subst hc₂
              cases hN2 : (D2 == .const natName [])
              · rw [hN2, ite_bool_false] at h₆
                obtain ⟨rfl, rfl⟩ := wm_pure h₆
                exact ⟨hs₂₃, by simp only [hN, hN2, Bool.false_and, Bool.true_and]⟩
              · rw [hN2, ite_bool_true] at h₆
                obtain ⟨hs₄, hb⟩ :=
                  natOpCodH_spec A hs₂₃.1 (hD.ext hs₂₃.2) (decodeE_ext hs₂₃.2 hdB) h₆
                exact ⟨hs₂₃.trans hs₄, by simp only [hN, hN2, Bool.true_and, hb]⟩
          all_goals
            obtain ⟨rfl, rfl⟩ := wm_pure h₂
            refine ⟨Step.refl hk, ?_⟩
            have hnf := not_forallE_of_view hdB₁ (fun a b h' => by rw [hv₂] at h'; simp at h')
            cases B₁ <;> first | rfl | exact absurd rfl (hnf _ _)
      all_goals
        obtain ⟨rfl, rfl⟩ := wm_pure h₂
        refine ⟨Step.refl hk, ?_⟩
        have hnf := not_forallE_of_view hd (fun a b h' => by rw [hv] at h'; simp at h')
        cases T <;> first | rfl | exact absurd rfl (hnf _ _)

/-- `natOpStoredOkH` is `natOpStoredOk`. -/
theorem natOpStoredOkH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {N : Name}
    {c : Handle} {b : Bool} (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hc : (C.store s).decodeN c = some N) (hr : natOpStoredOkH C W N c s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = natOpStoredOk envW N := by
  unfold natOpStoredOkH at hr
  obtain ⟨o, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, ho⟩ := findHd_spec A hk hD hc h₁
  rw [hs₁] at h₂
  unfold natOpStoredOk
  match o, envW.find? N, ho with
  | none, none, _ =>
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨Step.refl hk, rfl⟩
  | none, some _, h => exact h.elim
  | some _, none, h => exact h.elim
  | some c', some ci, hci =>
    have htag := decCI_tag hci
    cases c' <;> cases ci <;> simp only [ciHTag, ciTag] at htag <;>
      first
        | exact absurd htag (by decide)
        | (obtain ⟨rfl, rfl⟩ := wm_pure h₂; exact ⟨Step.refl hk, rfl⟩)
        | skip
    case defnInfo.defnInfo cvh x hh cv e hh' =>
    have hcv : (C.store s).decCV cvh = some cv := decCI_cv hci
    obtain ⟨-, hlp, hty⟩ := decCV_parts hcv
    simp only at h₂
    rw [decNs_isEmpty hlp] at h₂
    cases hE : cv.levelParams.isEmpty
    · rw [hE, ite_bool_false] at h₂
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      exact ⟨Step.refl hk, by simp only [hE, Bool.false_and]⟩
    · rw [hE, ite_bool_true] at h₂
      obtain ⟨hs, hb⟩ := natOpTyPinnedH_spec A hk hD hty h₂
      exact ⟨hs, by simp only [hE, Bool.true_and, hb]⟩

end Guards

end ConLecheX86.Link.NatPins

namespace ConLecheX86.Link.NatPins

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins

/-! ## The structural-`Nat` certification -/

/-- A list of handle pairs decodes, pair by pair, to a list of term pairs. -/
def PairsDec (st : Store) : List (Handle × Handle) → List (Expr × Expr) → Prop
  | [], [] => True
  | p :: ps, q :: qs => st.decodeE p.1 = some q.1 ∧ st.decodeE p.2 = some q.2 ∧ PairsDec st ps qs
  | _, _ => False

theorem PairsDec.ext {st st' : Store} (hx : Ext st st') :
    ∀ {ps : List (Handle × Handle)} {qs : List (Expr × Expr)}, PairsDec st ps qs → PairsDec st' ps qs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h₁, h₂, h₃⟩ => ⟨decodeE_ext hx h₁, decodeE_ext hx h₂, PairsDec.ext hx h₃⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

section Cert

variable {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} {V : EnvV} {env : Env}

/-- `certifyEqsH` is `certifyEqs` of the pure `isDefEq` at `env` (on equations scoped at the depth). -/
theorem certifyEqsH_spec (A : ArmEnv C KOK) {d : Nat} :
    ∀ (ps : List (Handle × Handle)) (qs : List (Expr × Expr)) {s s' : C.CS} {b : Bool},
      KOK s V env → PairsDec (C.store s) ps qs →
      (∀ q ∈ qs, Expr.WScoped d q.1 ∧ Expr.WScoped d q.2) →
      certifyEqsH C V d ps s = .ok (b, s') →
      Step C KOK V env s s' ∧ certifyEqs ((pureOps .verified).isDefEq env) d qs = .ok b
  | [], [], s, s', b, hk, _, _, hr => by
    simp only [certifyEqsH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | [], _ :: _, _, _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, _, _, h, _, _ => h.elim
  | (a, b') :: ps, (ea, eb) :: qs, s, s', b, hk, ⟨ha, hb, hps⟩, hsc, hr => by
    simp only [certifyEqsH] at hr
    obtain ⟨x, s₁, h₁, h₂⟩ := wm_bind hr
    have hsc₀ := hsc (ea, eb) List.mem_cons_self
    obtain ⟨hk₁, hx₁, hpure⟩ := A.defeq hk ha hb hsc₀.1 hsc₀.2 h₁
    have hstep : Step C KOK V env s s₁ := ⟨hk₁, hx₁⟩
    simp only [certifyEqs, hpure]
    cases x
    · rw [ite_bool_false] at h₂
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      exact ⟨hstep, rfl⟩
    · rw [ite_bool_true] at h₂
      obtain ⟨hs₂, hq⟩ := certifyEqsH_spec A ps qs hk₁ (hps.ext hx₁)
        (fun q hq => hsc q (List.mem_cons_of_mem _ hq)) h₂
      exact ⟨hstep.trans hs₂, hq⟩

/-- `certifyNatEqsH` is `certifyEqs` of the pure `isDefEq` at `env`, at depth 2 (on scoped equations). -/
theorem certifyNatEqsH_spec (A : ArmEnv C KOK) :
    ∀ (ps : List (Handle × Handle)) (qs : List (Expr × Expr)) {s s' : C.CS} {b : Bool},
      KOK s V env → PairsDec (C.store s) ps qs →
      (∀ q ∈ qs, Expr.WScoped 2 q.1 ∧ Expr.WScoped 2 q.2) →
      certifyNatEqsH C V ps s = .ok (b, s') →
      Step C KOK V env s s' ∧ certifyEqs ((pureOps .verified).isDefEq env) 2 qs = .ok b
  | [], [], s, s', b, hk, _, _, hr => by
    simp only [certifyNatEqsH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | [], _ :: _, _, _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, _, _, h, _, _ => h.elim
  | (a, b') :: ps, (ea, eb) :: qs, s, s', b, hk, ⟨ha, hb, hps⟩, hsc, hr => by
    simp only [certifyNatEqsH] at hr
    obtain ⟨x, s₁, h₁, h₂⟩ := wm_bind hr
    have hsc₀ := hsc (ea, eb) List.mem_cons_self
    obtain ⟨hk₁, hx₁, hpure⟩ := A.defeq hk ha hb hsc₀.1 hsc₀.2 h₁
    have hstep : Step C KOK V env s s₁ := ⟨hk₁, hx₁⟩
    simp only [certifyEqs, hpure]
    cases x
    · rw [ite_bool_false] at h₂
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      exact ⟨hstep, rfl⟩
    · rw [ite_bool_true] at h₂
      obtain ⟨hs₂, hq⟩ := certifyNatEqsH_spec A ps qs hk₁ (hps.ext hx₁)
        (fun q hq => hsc q (List.mem_cons_of_mem _ hq)) h₂
      exact ⟨hstep.trans hs₂, hq⟩

/-- `natEqsH.go` interns the equations and substitutes the stored value. -/
theorem natEqsGo_spec (A : ArmEnv C KOK) {N : Name} {c value' : Handle} {Val : Expr} :
    ∀ (l : List (Expr × Expr)) {s s' : C.CS} {ps : List (Handle × Handle)},
      KOK s V env → (C.store s).decodeN c = some N → (C.store s).decodeE value' = some Val →
      natEqsH.go C c value' l s = .ok (ps, s') →
      Step C KOK V env s s' ∧ PairsDec (C.store s') ps
        (l.map fun eq => (Expr.substConst0 N Val eq.1, Expr.substConst0 N Val eq.2))
  | [], s, s', ps, hk, _, _, hr => by
    simp only [natEqsH.go] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, trivial⟩
  | eq :: rest, s, s', ps, hk, hc, hv, hr => by
    simp only [natEqsH.go] at hr
    obtain ⟨a, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hda⟩ := exprH_spec A hk h₁
    obtain ⟨b, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨hs₂, hdb⟩ := exprH_spec A hs₁.1 h₃
    have hs₁₂ := hs₁.trans hs₂
    obtain ⟨a', s₃, h₅, h₆⟩ := wm_bind h₄
    have hwf₂ := A.wf hs₁₂.1
    have hc₂ := decodeN_ext hs₁₂.2 hc
    have hv₂ := decodeE_ext hs₁₂.2 hv
    have hda₂ := decodeE_ext hs₂.2 hda
    obtain ⟨hs₃, hf₃⟩ := lift_spec A hs₁₂.1
      (fun st' hi => (substConst0H_spec a hwf₂ hc₂ hv₂ hda₂ hi).1) h₅
    have hda' := (substConst0H_spec a hwf₂ hc₂ hv₂ hda₂ hf₃).2
    obtain ⟨b', s₄, h₇, h₈⟩ := wm_bind h₆
    have hwf₃ := A.wf hs₃.1
    have hc₃ := decodeN_ext hs₃.2 hc₂
    have hv₃ := decodeE_ext hs₃.2 hv₂
    have hdb₃ := decodeE_ext hs₃.2 hdb
    obtain ⟨hs₄, hf₄⟩ := lift_spec A hs₃.1
      (fun st' hi => (substConst0H_spec b hwf₃ hc₃ hv₃ hdb₃ hi).1) h₇
    have hdb' := (substConst0H_spec b hwf₃ hc₃ hv₃ hdb₃ hf₄).2
    have hs₁₄ := (hs₁₂.trans hs₃).trans hs₄
    obtain ⟨tl, s₅, h₉, h₁₀⟩ := wm_bind h₈
    obtain ⟨hs₅, htl⟩ := natEqsGo_spec A rest hs₁₄.1 (decodeN_ext hs₁₄.2 hc) (decodeE_ext hs₁₄.2 hv) h₉
    obtain ⟨rfl, rfl⟩ := wm_pure h₁₀
    refine ⟨hs₁₄.trans hs₅, ?_⟩
    exact ⟨decodeE_ext hs₅.2 (decodeE_ext hs₄.2 hda'), decodeE_ext hs₅.2 hdb', htl⟩

theorem natEqsH_spec (A : ArmEnv C KOK) {N : Name} {c value' : Handle} {Val : Expr} {s s' : C.CS}
    {ps : List (Handle × Handle)} (hk : KOK s V env) (hc : (C.store s).decodeN c = some N)
    (hv : (C.store s).decodeE value' = some Val) (hr : natEqsH C N c value' s = .ok (ps, s')) :
    Step C KOK V env s s' ∧ PairsDec (C.store s') ps
      ((natOpEquations 0 N).map fun eq => (Expr.substConst0 N Val eq.1, Expr.substConst0 N Val eq.2)) :=
  natEqsGo_spec A _ hk hc hv hr

end Cert

/-- The overlay's lookup of its own head's name. -/
theorem find?_cons_self (ci : ConstantInfo) (env : Env) :
    (Env.find? ⟨ci :: env.consts, env.tables⟩ ci.name) = some ci := by
  simp only [Env.find?, List.find?_cons, beq_self_eq_true]

end ConLecheX86.Link.NatPins

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins ConLecheX86.Link.NatPins

theorem natOpArmH_link {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} (A : ArmEnv C KOK)
    {s s' : C.CS} {V : EnvV} {env : Env} {ci : CInfoH} {c : Handle}
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (hk : KOK s V env) (hci : (C.store s).decCI ci = some (.defnInfo cv value hint))
    (hc : (C.store s).decodeN c = some cv.name) (hN : cv.name ∈ natOpNames)
    (hvf : value.hasFvar = false)
    (hrun : natOpArmH C V ci c s = .ok ((), s')) :
    KOK s' V env ∧ (C.store s).Ext (C.store s') ∧
      natOpGuard ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name = true ∧
      natOpStoredOk ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name = true ∧
      certifyEqs ((pureOps .verified).isDefEq env) 2
        ((natOpEquations 0 cv.name).map fun eq =>
          (Expr.substConst0 cv.name value eq.1, Expr.substConst0 cv.name value eq.2)) = .ok true := by
  unfold natOpArmH at hrun
  obtain ⟨N, s₀, h₀, h₁⟩ := wm_bind hrun
  obtain ⟨hcN, hs₀⟩ := nameOf_ok h₀
  rw [hc] at hcN
  cases hcN
  rw [hs₀] at h₁
  have hD₂ : Den (C.store s) V env (V.pushOvl ci) ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ :=
    .inr ⟨ci, _, rfl, rfl, hci⟩
  obtain ⟨g₁, s₁, h₂, h₃⟩ := wm_bind h₁
  obtain ⟨hs₁, hg₁⟩ := natOpGuardH_spec A hk hD₂ h₂
  subst hg₁
  cases hG : natOpGuard ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name
  · rw [hG, ite_bool_false] at h₃
    exact (wm_exit h₃).elim
  rw [hG, ite_bool_true] at h₃
  obtain ⟨g₂, s₂, h₄, h₅⟩ := wm_bind h₃
  obtain ⟨hs₂, hg₂⟩ := natOpStoredOkH_spec A hs₁.1 (hD₂.ext hs₁.2) (decodeN_ext hs₁.2 hc) h₄
  have hs₁₂ := hs₁.trans hs₂
  subst hg₂
  cases hS : natOpStoredOk ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name
  · rw [hS, ite_bool_false] at h₅
    exact (wm_exit h₅).elim
  rw [hS, ite_bool_true] at h₅
  obtain ⟨o, s₃, h₆, h₇⟩ := wm_bind h₅
  obtain ⟨hs₃, ho⟩ := findHd_spec A hs₁₂.1 (hD₂.ext hs₁₂.2) (decodeN_ext hs₁₂.2 hc) h₆
  rw [hs₃] at h₇
  have hfind := find?_cons_self (.defnInfo cv value hint) env
  simp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hfind
  rw [hfind] at ho
  match o, ho with
  | none, h => exact h.elim
  | some c', hc' =>
    have htag := decCI_tag hc'
    cases c' <;> simp only [ciHTag, ciTag] at htag <;>
      first
        | exact absurd htag (by decide)
        | skip
    case defnInfo v' x' hh' =>
    obtain ⟨cv', e', heq, -, hx'⟩ := decCI_defn hc'
    simp only [ConstantInfo.defnInfo.injEq] at heq
    obtain ⟨rfl, rfl, -⟩ := heq
    dsimp only at h₇
    obtain ⟨ps, s₄, h₈, h₉⟩ := wm_bind h₇
    obtain ⟨hs₄, hps⟩ := natEqsH_spec A hs₁₂.1 (decodeN_ext hs₁₂.2 hc) hx' h₈
    have hs₁₄ := hs₁₂.trans hs₄
    obtain ⟨b, s₅, h₁₀, h₁₁⟩ := wm_bind h₉
    have hsc : ∀ q ∈ (natOpEquations 0 cv.name).map (fun eq =>
        (Expr.substConst0 cv.name value eq.1, Expr.substConst0 cv.name value eq.2)),
        Expr.WScoped 2 q.1 ∧ Expr.WScoped 2 q.2 := by
      intro q hq
      obtain ⟨eq, heq, rfl⟩ := List.mem_map.mp hq
      have hw := natOpEquations_wscopedB hN eq heq
      exact ⟨Expr.WScoped.of_wscopedB (wscopedB_substConst0 hvf eq.1 hw.1),
        Expr.WScoped.of_wscopedB (wscopedB_substConst0 hvf eq.2 hw.2)⟩
    obtain ⟨hs₅, hcert⟩ := certifyNatEqsH_spec A ps _ hs₁₄.1 hps hsc h₁₀
    cases b
    · rw [ite_bool_false] at h₁₁
      exact (wm_exit h₁₁).elim
    rw [ite_bool_true] at h₁₁
    obtain ⟨-, rfl⟩ := wm_pure h₁₁
    have hs₁₅ := hs₁₄.trans hs₅
    exact ⟨hs₁₅.1, hs₁₅.2, rfl, rfl, hcert⟩

end ConLecheX86.Link

namespace ConLecheX86.Link.NatPins

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins

section Reduce

variable {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} {V : EnvV} {env : Env}

theorem reduceDeclPin_noStrE (c : Name) : noStrE (reduceDeclPin c) = true := by
  unfold reduceDeclPin
  split <;> decide +kernel

theorem namesOf_ok {s s' : C.CS} {hs : List Handle} {Ns : List Name} (hr : namesOf C hs s = .ok (Ns, s')) :
    (C.store s).decNs hs = some Ns ∧ s' = s := by
  unfold namesOf at hr
  split at hr
  · next Ns' hd =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hd, rfl⟩
  · exact nomatch hr

/-- `matchesPinH` is `ConstantVal.matchesPin`. -/
theorem matchesPinH_spec (A : ArmEnv C KOK) {s s' : C.CS} {cvh : CValH} {cv pin : ConstantVal} {b : Bool}
    (hk : KOK s V env) (hcv : (C.store s).decCV cvh = some cv) (hr : matchesPinH C cvh pin s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = ConstantVal.matchesPin cv pin := by
  obtain ⟨hn, hl, ht⟩ := decCV_parts hcv
  unfold matchesPinH at hr
  obtain ⟨n, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hn₁, hs₁⟩ := nameOf_ok h₁
  rw [hn] at hn₁
  cases hn₁
  rw [hs₁] at h₂
  unfold ConstantVal.matchesPin
  by_cases hp : cv.name = pin.name
  · rw [ite_eq_left hp] at h₂
    obtain ⟨ls, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨hl₂, hs₂⟩ := namesOf_ok h₃
    rw [hl] at hl₂
    cases hl₂
    rw [hs₂] at h₄
    by_cases hq : cv.levelParams = pin.levelParams
    · rw [ite_eq_left hq] at h₄
      obtain ⟨hs, hb⟩ := isExpr_spec A hk ht h₄
      exact ⟨hs, by simp only [hp, hq, decide_true, Bool.true_and, hb]⟩
    · rw [ite_eq_right hq] at h₄
      obtain ⟨rfl, rfl⟩ := wm_pure h₄
      exact ⟨Step.refl hk, by simp only [hp, hq, decide_true, decide_false, Bool.true_and,
        Bool.false_and]⟩
  · rw [ite_eq_right hp] at h₂
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨Step.refl hk, by simp only [hp, decide_false, Bool.false_and]⟩

/-- `reduceStoredOkH` is `reduceStoredOk`. -/
theorem reduceStoredOkH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {N : Name}
    {c : Handle} {b : Bool} (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hc : (C.store s).decodeN c = some N) (hr : reduceStoredOkH C W N c s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = reduceStoredOk envW N := by
  unfold reduceStoredOkH at hr
  obtain ⟨o, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, ho⟩ := findHd_spec A hk hD hc h₁
  rw [hs₁] at h₂
  unfold reduceStoredOk
  match o, envW.find? N, ho with
  | none, none, _ =>
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨Step.refl hk, rfl⟩
  | none, some _, h => exact h.elim
  | some _, none, h => exact h.elim
  | some c', some ci, hci =>
    have htag := decCI_tag hci
    cases c' <;> cases ci <;> simp only [ciHTag, ciTag] at htag <;>
      first
        | exact absurd htag (by decide)
        | (obtain ⟨rfl, rfl⟩ := wm_pure h₂; exact ⟨Step.refl hk, rfl⟩)
        | skip
    case axiomInfo.axiomInfo cvh cv =>
    have hcv : (C.store s).decCV cvh = some cv := decCI_cv hci
    exact matchesPinH_spec A hk hcv h₂

/-- `reduceElemOkH` is `reduceElemOk`. -/
theorem reduceElemOkH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {N : Name}
    {b : Bool} (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hr : reduceElemOkH C W N s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = reduceElemOk envW N := by
  unfold reduceElemOkH at hr
  unfold reduceElemOk
  by_cases hp : N = reduceNatName
  · rw [ite_eq_left hp] at hr ⊢
    obtain ⟨o, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, ho⟩ := findN_spec A hk hD h₁
    match o, envW.find? natName, ho with
    | none, none, _ =>
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      exact ⟨hs₁, rfl⟩
    | none, some _, h => exact h.elim
    | some _, none, h => exact h.elim
    | some c', some ci, hci =>
      have htag := decCI_tag hci
      cases c' <;> cases ci <;> simp only [ciHTag, ciTag] at htag <;>
        first
          | exact absurd htag (by decide)
          | (obtain ⟨rfl, rfl⟩ := wm_pure h₂; exact ⟨hs₁, rfl⟩)
          | skip
      case indInfo.indInfo cvh caps cv caps' =>
      have hcv : (C.store s₁).decCV cvh = some cv := decCI_cv hci
      obtain ⟨hs₂, hb⟩ := matchesPinH_spec A hs₁.1 hcv h₂
      exact ⟨hs₁.trans hs₂, hb⟩
  · rw [ite_eq_right hp] at hr ⊢
    obtain ⟨o, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, ho⟩ := findN_spec A hk hD h₁
    match o, envW.find? boolName, ho with
    | none, none, _ =>
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      exact ⟨hs₁, rfl⟩
    | none, some _, h => exact h.elim
    | some _, none, h => exact h.elim
    | some c', some ci, hci =>
      have htag := decCI_tag hci
      cases c' <;> cases ci <;> simp only [ciHTag, ciTag] at htag <;>
        first
          | exact absurd htag (by decide)
          | (obtain ⟨rfl, rfl⟩ := wm_pure h₂; exact ⟨hs₁, rfl⟩)
          | skip
      case indInfo.indInfo cvh caps cv caps' =>
      have hcv : (C.store s₁).decCV cvh = some cv := decCI_cv hci
      obtain ⟨hs₂, hb⟩ := matchesPinH_spec A hs₁.1 hcv h₂
      exact ⟨hs₁.trans hs₂, hb⟩

end Reduce

end ConLecheX86.Link.NatPins

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins ConLecheX86.Link.NatPins

theorem checkReducePinH_link {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} (A : ArmEnv C KOK)
    {s s' : C.CS} {V : EnvV} {env : Env} {ci : CInfoH} {c value : Handle} {Ci : ConstantInfo} {Val : Expr}
    (hk : KOK s V env) (hci : (C.store s).decCI ci = some Ci) (hc : (C.store s).decodeN c = some Ci.name)
    (hv : (C.store s).decodeE value = some Val) (hvf : Val.hasFvar = false)
    (hrun : checkReducePinH C V ci c value s = .ok ((), s')) :
    KOK s' V env ∧ (C.store s).Ext (C.store s') ∧
      checkReducePin (pureOps .verified) env ⟨Ci :: env.consts, env.tables⟩ Ci.name Val = .ok () := by
  unfold checkReducePinH at hrun
  obtain ⟨N, s₀, h₀, h₁⟩ := wm_bind hrun
  obtain ⟨hcN, hs₀⟩ := nameOf_ok h₀
  rw [hc] at hcN
  cases hcN
  rw [hs₀] at h₁
  have hD₂ : Den (C.store s) V env (V.pushOvl ci) ⟨Ci :: env.consts, env.tables⟩ :=
    .inr ⟨ci, _, rfl, rfl, hci⟩
  obtain ⟨g₁, s₁, h₂, h₃⟩ := wm_bind h₁
  obtain ⟨hs₁, hg₁⟩ := reduceStoredOkH_spec A hk hD₂ hc h₂
  subst hg₁
  cases hS : reduceStoredOk ⟨Ci :: env.consts, env.tables⟩ Ci.name
  · rw [hS, ite_bool_false] at h₃
    exact (wm_exit h₃).elim
  rw [hS, ite_bool_true] at h₃
  obtain ⟨g₂, s₂, h₄, h₅⟩ := wm_bind h₃
  obtain ⟨hs₂, hg₂⟩ := reduceElemOkH_spec A hs₁.1 (Den.base _ V env) h₄
  have hs₁₂ := hs₁.trans hs₂
  subst hg₂
  cases hE : reduceElemOk env Ci.name
  · rw [hE, ite_bool_false] at h₅
    exact (wm_exit h₅).elim
  rw [hE, ite_bool_true] at h₅
  obtain ⟨fl, s₃, h₆, h₇⟩ := wm_bind h₅
  obtain ⟨hs₃, hfl⟩ := litFlagsH_spec A hs₁₂.1 (Den.base _ V env) h₆
  have hs₁₃ := hs₁₂.trans hs₃
  obtain ⟨pin, s₄, h₈, h₉⟩ := wm_bind h₇
  obtain ⟨hs₄, hdp⟩ := exprH_spec A hs₁₃.1 h₈
  have hs₁₄ := hs₁₃.trans hs₄
  obtain ⟨g₃, s₅, h₁₀, h₁₁⟩ := wm_bind h₉
  obtain ⟨hs₅, hg₃⟩ := termGuardH_spec A hs₁₄.1 (Den.base _ V env) hfl
    (.of_noStrE (reduceDeclPin_noStrE _)) hdp h₁₀
  rw [hs₅] at h₁₁
  have hG : g₃ = reducePinGuard env Ci.name := by rw [hg₃]; rfl
  subst hG
  cases hGv : reducePinGuard env Ci.name
  · rw [hGv, ite_bool_false] at h₁₁
    exact (wm_exit h₁₁).elim
  rw [hGv, ite_bool_true] at h₁₁
  have hpf : (reduceDeclPin Ci.name).hasFvar = false := by
    have h' := hGv
    simp only [reducePinGuard, Bool.and_eq_true, Bool.not_eq_true'] at h'
    exact h'.1.1.2
  obtain ⟨x₁, s₆, h₁₂, h₁₃⟩ := wm_bind h₁₁
  obtain ⟨hk₆, hx₆, hp₁⟩ := A.defeq hs₁₄.1 (decodeE_ext hs₁₄.2 hv) hdp
    (Expr.WScoped.of_not_hasFvar hvf) (Expr.WScoped.of_not_hasFvar hpf) h₁₂
  have hs₁₆ : Step C KOK V env s s₆ := hs₁₄.trans ⟨hk₆, hx₆⟩
  cases x₁
  · rw [ite_bool_false] at h₁₃
    exact (wm_exit h₁₃).elim
  rw [ite_bool_true] at h₁₃
  obtain ⟨xh, s₇, h₁₄, h₁₅⟩ := wm_bind h₁₃
  obtain ⟨hs₇, hdx⟩ := exprH_spec A hk₆ h₁₄
  have hs₁₇ := hs₁₆.trans hs₇
  obtain ⟨vx, s₈, h₁₆, h₁₇⟩ := wm_bind h₁₅
  have hv₇ := decodeE_ext hs₁₇.2 hv
  obtain ⟨hs₈, hf₈⟩ := lift_spec A hs₁₇.1
    (fun st' hi => (mkApp_grows (A.wf hs₁₇.1) hv₇ hdx hi).1) h₁₆
  have hdvx := (mkApp_grows (A.wf hs₁₇.1) hv₇ hdx hf₈).2
  have hs₁₈ := hs₁₇.trans hs₈
  obtain ⟨x₂, s₉, h₁₈, h₁₉⟩ := wm_bind h₁₇
  have hsc₁ : Expr.WScoped 1 (.app Val (reduceCertVar Ci.name)) := by
    simp only [Expr.WScoped]
    exact ⟨Expr.WScoped.of_not_hasFvar hvf, Cached.wscoped_reduceCertVar _⟩
  obtain ⟨hk₉, hx₉, hp₂⟩ := A.defeq hs₁₈.1 hdvx (decodeE_ext hs₈.2 hdx) hsc₁
    (Cached.wscoped_reduceCertVar _) h₁₈
  have hs₁₉ : Step C KOK V env s s₉ := hs₁₈.trans ⟨hk₉, hx₉⟩
  cases x₂
  · rw [ite_bool_false] at h₁₉
    exact (wm_exit h₁₉).elim
  rw [ite_bool_true] at h₁₉
  obtain ⟨-, rfl⟩ := wm_pure h₁₉
  refine ⟨hs₁₉.1, hs₁₉.2, ?_⟩
  unfold checkReducePin
  simp only [hS, hE, hGv, Bool.and_self, hp₁, hp₂]
  rfl

end ConLecheX86.Link

namespace ConLecheX86.Link.NatPins

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins

/-! ## The `Nat.div`/`Nat.mod` pin: lists decoded pointwise -/

/-- Two lists related pointwise. -/
def Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Rel2 R as bs
  | _, _ => False

theorem Rel2.mono {α β : Type} {R R' : α → β → Prop} (h : ∀ a b, R a b → R' a b) :
    ∀ {l : List α} {l' : List β}, Rel2 R l l' → Rel2 R' l l'
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h₁, h₂⟩ => ⟨h _ _ h₁, Rel2.mono h h₂⟩
  | [], _ :: _, h' => h'.elim
  | _ :: _, [], h' => h'.elim

theorem decEs_ext {st st' : Store} (hx : Ext st st') {hs : List Handle} {Es : List Expr}
    (h : st.decEs hs = some Es) : st'.decEs hs = some Es :=
  mapM_some_of (fun _ _ => decodeE_ext hx) h

theorem decEs_map_rel2 {st : Store} {f : Expr → Expr} :
    ∀ {hs : List Handle} {l : List Expr}, st.decEs hs = some (l.map f) →
      Rel2 (fun h x => st.decodeE h = some (f x)) hs l
  | [], [], _ => trivial
  | [], _ :: _, h => by
    simp only [decEs, List.mapM_nil, Option.pure_def, Option.some.injEq, List.map_cons] at h
    exact nomatch h
  | _ :: _, [], h => by
    simp only [decEs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, List.map_nil] at h
    obtain ⟨_, _, _, _, h'⟩ := h
    exact nomatch h'
  | a :: hs, x :: l, h => by
    simp only [decEs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, List.map_cons] at h
    obtain ⟨E, hE, Es, hEs, h'⟩ := h
    simp only [List.cons.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨hE, decEs_map_rel2 (by simp only [decEs]; exact hEs)⟩

/-- A type pin on handles (name handle, type handle) and its con-leche pair. -/
def TPRel (st : Store) (p : Handle × Handle) (q : Name × Expr) : Prop :=
  st.decodeN p.1 = some q.1 ∧ st.decodeE p.2 = some q.2

theorem TPRel.ext {st st' : Store} (hx : Ext st st') {p : Handle × Handle} {q : Name × Expr}
    (h : TPRel st p q) : TPRel st' p q :=
  ⟨decodeN_ext hx h.1, decodeE_ext hx h.2⟩

/-- A substituted certificate statement on handles and its con-leche (unsubstituted) statement. -/
def SRel (N : Name) (Val : Expr) (st : Store) (p : List Handle × Handle) (q : List Expr × Expr) : Prop :=
  st.decEs p.1 = some (q.1.map (Expr.substConst0 N Val)) ∧
    st.decodeE p.2 = some (Expr.substConst0 N Val q.2)

theorem SRel.ext {N : Name} {Val : Expr} {st st' : Store} (hx : Ext st st') {p : List Handle × Handle}
    {q : List Expr × Expr} (h : SRel N Val st p q) : SRel N Val st' p q :=
  ⟨decEs_ext hx h.1, decodeE_ext hx h.2⟩

/-- A substituted certificate proof on handles and its con-leche (unsubstituted) proof. -/
def PRel (N : Name) (Val : Expr) (st : Store) (sp : Handle) (proof : Expr) : Prop :=
  st.decodeE sp = some (Expr.substConstAll N Val proof)

theorem PRel.ext {N : Name} {Val : Expr} {st st' : Store} (hx : Ext st st') {sp : Handle} {proof : Expr}
    (h : PRel N Val st sp proof) : PRel N Val st' sp proof :=
  decodeE_ext hx h

/-- The `Bool`-typed lookups of `divModEnvGuard` (its inline `match`es, named). -/
def tyIsC (env : Env) (n : Name) (T : Expr) : Bool :=
  match env.find? n with
  | some ci => ci.toConstantVal.type == T
  | none => false

theorem divModEnvGuard_eq (env2 : Env) (c : Name) :
    divModEnvGuard env2 c = (natOpGuard env2 c && natOpStoredOk env2 c && (env2.find? eqName).isSome &&
      tyIsC env2 boolTrueName (.const boolName []) && tyIsC env2 boolFalseName (.const boolName [])) := by
  unfold divModEnvGuard tyIsC
  rfl

/-- One type pin's guard conjunct of `divModPinGuard`. -/
def tpOk (env : Env) (p : Name × Expr) : Bool :=
  (env.find? p.1).isSome && !(typePinStored env p.1).hasFvar && p.2.looseBVarsBounded 0 &&
    !p.2.hasFvar && p.2.constsResolve env

theorem divModPinGuard_eq (ps : NatOpPinSet) (env : Env) (c : Name) :
    divModPinGuard ps env c = (((divModDeclPin ps c).looseBVarsBounded 0 && !(divModDeclPin ps c).hasFvar &&
      (divModDeclPin ps c).allLevelParamsDefined [] && (divModDeclPin ps c).constsResolve env) &&
      (divModTypePins ps c).all (tpOk env)) := by
  unfold divModPinGuard tpOk
  rfl

theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

section DivModGuards

variable {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} {V : EnvV} {env : Env}

theorem findThen_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {n : Name} {T : Expr}
    {b : Bool} {k : Option CInfoH → WM C.CS Bool}
    (hks : ∀ ci, k (some ci) = isExpr C ci.cv.type T) (hkn : k none = pure false)
    (hk : KOK s V env) (hD : Den (C.store s) V env W envW) (hr : (findN C W n >>= k) s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = tyIsC envW n T := by
  obtain ⟨o, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, ho⟩ := findN_spec A hk hD h₁
  unfold tyIsC
  match o, envW.find? n, ho with
  | none, none, _ =>
    rw [hkn] at h₂
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨hs₁, rfl⟩
  | none, some _, h => exact h.elim
  | some _, none, h => exact h.elim
  | some c, some ci, hci =>
    rw [hks] at h₂
    obtain ⟨-, -, hty⟩ := decCV_parts (decCI_cv hci)
    obtain ⟨hs₂, hb⟩ := isExpr_spec A hs₁.1 hty h₂
    exact ⟨hs₁.trans hs₂, hb⟩

/-- `divModEnvGuardH` is `divModEnvGuard`. -/
theorem divModEnvGuardH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {N : Name}
    {c : Handle} {b : Bool} (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hc : (C.store s).decodeN c = some N) (hr : divModEnvGuardH C W N c s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = divModEnvGuard envW N := by
  unfold divModEnvGuardH at hr
  rw [divModEnvGuard_eq]
  obtain ⟨g₁, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, hg₁⟩ := natOpGuardH_spec A hk hD h₁
  subst hg₁
  cases hG : natOpGuard envW N
  · (try rw [hG] at h₂); rw [ite_bool_false] at h₂
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨hs₁, rfl⟩
  · (try rw [hG] at h₂); rw [ite_bool_true] at h₂
    obtain ⟨g₂, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨hs₂, hg₂⟩ := natOpStoredOkH_spec A hs₁.1 (hD.ext hs₁.2) (decodeN_ext hs₁.2 hc) h₃
    have hs₁₂ := hs₁.trans hs₂
    subst hg₂
    cases hS : natOpStoredOk envW N
    · (try rw [hS] at h₄); rw [ite_bool_false] at h₄
      obtain ⟨rfl, rfl⟩ := wm_pure h₄
      exact ⟨hs₁₂, rfl⟩
    · (try rw [hS] at h₄); rw [ite_bool_true] at h₄
      obtain ⟨o, s₃, h₅, h₆⟩ := wm_bind h₄
      obtain ⟨hs₃, ho⟩ := findN_spec A hs₁₂.1 (hD.ext hs₁₂.2) h₅
      have hs₁₃ := hs₁₂.trans hs₃
      have hiso := ho.isSome
      cases hq : o.isSome
      · (try rw [hq] at h₆); rw [ite_bool_false] at h₆
        obtain ⟨rfl, rfl⟩ := wm_pure h₆
        (try rw [hq] at hiso)
        exact ⟨hs₁₃, by simp only [← hiso, Bool.and_false, Bool.false_and]⟩
      · (try rw [hq] at h₆); rw [ite_bool_true] at h₆
        (try rw [hq] at hiso)
        dsimp only at h₆
        obtain ⟨t₁, s₄, h₇, h₈⟩ := wm_bind h₆
        obtain ⟨hs₄, ht₁⟩ := findThen_spec A (fun _ => rfl) rfl hs₁₃.1 (hD.ext hs₁₃.2) h₇
        have hs₁₄ := hs₁₃.trans hs₄
        subst ht₁
        cases hT : tyIsC envW boolTrueName (.const boolName [])
        · (try rw [hT] at h₈); rw [ite_bool_false] at h₈
          obtain ⟨rfl, rfl⟩ := wm_pure h₈
          exact ⟨hs₁₄, by simp only [← hiso, Bool.and_false, Bool.false_and, Bool.true_and]⟩
        · (try rw [hT] at h₈); rw [ite_bool_true] at h₈
          obtain ⟨hs₅, ht₂⟩ := findThen_spec A (fun _ => rfl) rfl hs₁₄.1 (hD.ext hs₁₄.2) h₈
          exact ⟨hs₁₄.trans hs₅, by simp only [← hiso, Bool.true_and, ht₂]⟩

/-- `stmtsSubstH.go`: the statements interned and substituted. -/
theorem stmtsGo_spec (A : ArmEnv C KOK) {N : Name} {c value' : Handle} {Val : Expr} :
    ∀ (l : List (List Expr × Expr)) {s s' : C.CS} {out : List (List Handle × Handle)},
      KOK s V env → (C.store s).decodeN c = some N → (C.store s).decodeE value' = some Val →
      stmtsSubstH.go C c value' l s = .ok (out, s') →
      Step C KOK V env s s' ∧ Rel2 (SRel N Val (C.store s')) out l
  | [], s, s', out, hk, _, _, hr => by
    simp only [stmtsSubstH.go] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, trivial⟩
  | (hyps, eqE) :: rest, s, s', out, hk, hc, hv, hr => by
    simp only [stmtsSubstH.go] at hr
    obtain ⟨hs, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hf₁⟩ := lift_spec A hk (fun st' hi => (internExprsT_spec (A.ctx hk) (A.wf hk) hi).1) h₁
    have hdhs := (internExprsT_spec (A.ctx hk) (A.wf hk) hf₁).2
    obtain ⟨hs', s₂, h₃, h₄⟩ := wm_bind h₂
    have hwf₁ := A.wf hs₁.1
    have hc₁ := decodeN_ext hs₁.2 hc
    have hv₁ := decodeE_ext hs₁.2 hv
    obtain ⟨hs₂, hf₂⟩ := lift_spec A hs₁.1
      (fun st' hi => (substConst0ListH_spec hs hwf₁ hc₁ hv₁ hdhs hi).1) h₃
    have hdhs' := (substConst0ListH_spec hs hwf₁ hc₁ hv₁ hdhs hf₂).2
    have hs₁₂ := hs₁.trans hs₂
    obtain ⟨q, s₃, h₅, h₆⟩ := wm_bind h₄
    obtain ⟨hs₃, hdq⟩ := exprH_spec A hs₁₂.1 h₅
    have hs₁₃ := hs₁₂.trans hs₃
    obtain ⟨q', s₄, h₇, h₈⟩ := wm_bind h₆
    have hwf₃ := A.wf hs₁₃.1
    have hc₃ := decodeN_ext hs₁₃.2 hc
    have hv₃ := decodeE_ext hs₁₃.2 hv
    obtain ⟨hs₄, hf₄⟩ := lift_spec A hs₁₃.1
      (fun st' hi => (substConst0H_spec q hwf₃ hc₃ hv₃ hdq hi).1) h₇
    have hdq' := (substConst0H_spec q hwf₃ hc₃ hv₃ hdq hf₄).2
    have hs₁₄ := hs₁₃.trans hs₄
    obtain ⟨tl, s₅, h₉, h₁₀⟩ := wm_bind h₈
    obtain ⟨hs₅, htl⟩ := stmtsGo_spec A rest hs₁₄.1 (decodeN_ext hs₁₄.2 hc) (decodeE_ext hs₁₄.2 hv) h₉
    obtain ⟨rfl, rfl⟩ := wm_pure h₁₀
    refine ⟨hs₁₄.trans hs₅, ?_, htl⟩
    exact ⟨decEs_ext hs₅.2 (decEs_ext hs₄.2 (decEs_ext hs₃.2 hdhs')), decodeE_ext hs₅.2 hdq'⟩

/-- `typePinsInternH`: the type pins interned. -/
theorem typePinsInternH_spec (A : ArmEnv C KOK) :
    ∀ (l : List (Name × Expr)) {s s' : C.CS} {out : List (Handle × Handle)},
      KOK s V env → typePinsInternH C l s = .ok (out, s') →
      Step C KOK V env s s' ∧ Rel2 (TPRel (C.store s')) out l
  | [], s, s', out, hk, hr => by
    simp only [typePinsInternH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, trivial⟩
  | p :: rest, s, s', out, hk, hr => by
    simp only [typePinsInternH] at hr
    obtain ⟨hn, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hdn⟩ := nameH_spec A hk h₁
    obtain ⟨ht, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨hs₂, hdt⟩ := exprH_spec A hs₁.1 h₃
    obtain ⟨tl, s₃, h₅, h₆⟩ := wm_bind h₄
    obtain ⟨hs₃, htl⟩ := typePinsInternH_spec A rest hs₂.1 h₅
    obtain ⟨rfl, rfl⟩ := wm_pure h₆
    refine ⟨(hs₁.trans hs₂).trans hs₃, ?_, htl⟩
    exact ⟨decodeN_ext hs₃.2 (decodeN_ext hs₂.2 hdn), decodeE_ext hs₃.2 hdt⟩

/-- `typePinStoredH` is `typePinStored`. -/
theorem typePinStoredH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env} {hn : Handle}
    {n : Name} {h : Handle} (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hdn : (C.store s).decodeN hn = some n) (hr : typePinStoredH C W hn s = .ok (h, s')) :
    Step C KOK V env s s' ∧ (C.store s').decodeE h = some (typePinStored envW n) := by
  unfold typePinStoredH at hr
  obtain ⟨o, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, ho⟩ := findHd_spec A hk hD hdn h₁
  rw [hs₁] at h₂
  unfold typePinStored
  match o, envW.find? n, ho with
  | none, none, _ => exact exprH_spec A hk h₂
  | none, some _, h => exact h.elim
  | some _, none, h => exact h.elim
  | some c, some ci, hci =>
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨Step.refl hk, (decCV_parts (decCI_cv hci)).2.2⟩

/-- `typePinsGuardH` is the type-pin conjunct of `divModPinGuard`. -/
theorem typePinsGuardH_spec (A : ArmEnv C KOK) {W : EnvV} {envW : Env} {fl : Bool × Bool × Bool}
    (hfl : fl = (natLitFlag envW, strLitFlag envW)) :
    ∀ (tps : List (Handle × Handle)) (l : List (Name × Expr)) {s s' : C.CS} {b : Bool},
      (∀ p ∈ l, ResEq envW p.2) → KOK s V env → Den (C.store s) V env W envW → Rel2 (TPRel (C.store s)) tps l →
      typePinsGuardH C W fl tps s = .ok (b, s') →
      Step C KOK V env s s' ∧ b = l.all (tpOk envW)
  | [], [], s, s', b, _, hk, _, _, hr => by
    simp only [typePinsGuardH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | [], _ :: _, _, _, _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, _, _, _, h, _ => h.elim
  | (hn, ht) :: rest, (n, T) :: l, s, s', b, hE, hk, hD, ⟨⟨hdn, hdt⟩, hrest⟩, hr => by
    simp only [typePinsGuardH] at hr
    obtain ⟨ok, s₁, h₁, h₂⟩ := wm_bind hr
    have hok : Step C KOK V env s s₁ ∧ ok = tpOk envW (n, T) := by
      unfold tpOk
      dsimp only
      obtain ⟨o, s₀, h₃, h₄⟩ := wm_bind h₁
      obtain ⟨hs₀, ho⟩ := findHd_spec A hk hD hdn h₃
      rw [hs₀] at h₄
      have hiso := ho.isSome
      cases hq : o.isSome
      · (try rw [hq] at h₄); rw [ite_bool_false] at h₄
        obtain ⟨rfl, rfl⟩ := wm_pure h₄
        (try rw [hq] at hiso)
        exact ⟨Step.refl hk, by simp only [← hiso, Bool.false_and]⟩
      · (try rw [hq] at h₄); rw [ite_bool_true] at h₄
        (try rw [hq] at hiso)
        obtain ⟨hst, s₅, h₅, h₆⟩ := wm_bind h₄
        obtain ⟨hs₅, hdst⟩ := typePinStoredH_spec A hk hD hdn h₅
        obtain ⟨b₁, s₆, h₇, h₈⟩ := wm_bind h₆
        obtain ⟨hs₆, hb₁⟩ := noFvarH_spec A hs₅.1 hdst h₇
        rw [hs₆] at h₈
        subst hb₁
        cases hF : (typePinStored envW n).hasFvar
        · (try rw [hF] at h₈); rw [Bool.not_false, ite_bool_true] at h₈
          have hdt₅ := decodeE_ext hs₅.2 hdt
          obtain ⟨b₂, s₇, h₉, h₁₀⟩ := wm_bind h₈
          obtain ⟨hs₇, hb₂⟩ := closed0H_spec A hs₅.1 hdt₅ h₉
          rw [hs₇] at h₁₀
          subst hb₂
          cases hL : T.looseBVarsBounded 0
          · (try rw [hL] at h₁₀); rw [ite_bool_false] at h₁₀
            obtain ⟨rfl, rfl⟩ := wm_pure h₁₀
            exact ⟨hs₅, by simp only [← hiso, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.and_false]⟩
          · (try rw [hL] at h₁₀); rw [ite_bool_true] at h₁₀
            obtain ⟨b₃, s₈, h₁₁, h₁₂⟩ := wm_bind h₁₀
            obtain ⟨hs₈, hb₃⟩ := noFvarH_spec A hs₅.1 hdt₅ h₁₁
            rw [hs₈] at h₁₂
            subst hb₃
            cases hF2 : T.hasFvar
            · (try rw [hF2] at h₁₂); rw [Bool.not_false, ite_bool_true] at h₁₂
              obtain ⟨rfl, hb₄⟩ := constsResolveH_spec A hs₅.1 (hD.ext hs₅.2) hfl
                (hE _ List.mem_cons_self) hdt₅ h₁₂
              exact ⟨hs₅, by simp only [← hiso, Bool.not_false, Bool.true_and, hb₄]⟩
            · (try rw [hF2] at h₁₂); rw [Bool.not_true, ite_bool_false] at h₁₂
              obtain ⟨rfl, rfl⟩ := wm_pure h₁₂
              exact ⟨hs₅, by simp only [← hiso, Bool.not_false, Bool.not_true, Bool.true_and,
                Bool.false_and, Bool.and_false]⟩
        · (try rw [hF] at h₈); rw [Bool.not_true, ite_bool_false] at h₈
          obtain ⟨rfl, rfl⟩ := wm_pure h₈
          exact ⟨hs₅, by simp only [← hiso, Bool.not_true, Bool.false_and,
            Bool.and_false]⟩
    obtain ⟨hs₁, hok⟩ := hok
    subst hok
    simp only [List.all_cons]
    cases hO : tpOk envW (n, T)
    · (try rw [hO] at h₂); rw [ite_bool_false] at h₂
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      exact ⟨hs₁, rfl⟩
    · (try rw [hO] at h₂); rw [ite_bool_true] at h₂
      obtain ⟨hs₂, hb⟩ := typePinsGuardH_spec A hfl rest l
        (fun p hp => hE p (List.mem_cons_of_mem _ hp)) hs₁.1 (hD.ext hs₁.2)
        (hrest.mono (fun _ _ h => TPRel.ext hs₁.2 h)) h₂
      exact ⟨hs₁.trans hs₂, by rw [hb]; rfl⟩

/-- `divModPinGuardH` is `divModPinGuard` (on the interned pin and type pins). -/
theorem divModPinGuardH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env}
    {fl : Bool × Bool × Bool} {pin : Handle} {P : Expr} {tps : List (Handle × Handle)} {l : List (Name × Expr)}
    {b : Bool} (hk : KOK s V env) (hD : Den (C.store s) V env W envW)
    (hfl : fl = (natLitFlag envW, strLitFlag envW)) (hP : ResEq envW P) (hl : ∀ p ∈ l, ResEq envW p.2)
    (hp : (C.store s).decodeE pin = some P)
    (ht : Rel2 (TPRel (C.store s)) tps l) (hr : divModPinGuardH C W fl pin tps s = .ok (b, s')) :
    Step C KOK V env s s' ∧ b = ((P.looseBVarsBounded 0 && !P.hasFvar && P.allLevelParamsDefined [] &&
      P.constsResolve envW) && l.all (tpOk envW)) := by
  unfold divModPinGuardH at hr
  obtain ⟨g, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, hg⟩ := termGuardH_spec A hk hD hfl hP hp h₁
  rw [hs₁] at h₂
  subst hg
  cases hT : (P.looseBVarsBounded 0 && !P.hasFvar && P.allLevelParamsDefined [] && P.constsResolve envW)
  · (try rw [hT] at h₂); rw [ite_bool_false] at h₂
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨Step.refl hk, rfl⟩
  · (try rw [hT] at h₂); rw [ite_bool_true] at h₂
    obtain ⟨hs₂, hb⟩ := typePinsGuardH_spec A hfl tps l hl hk hD ht h₂
    exact ⟨hs₂, by rw [hb]; rfl⟩

/-- `allResolveH` is `List.all constsResolve`. -/
theorem allResolveH_spec (A : ArmEnv C KOK) {W : EnvV} {envW : Env} {fl : Bool × Bool × Bool}
    (hfl : fl = (natLitFlag envW, strLitFlag envW)) :
    ∀ (hs : List Handle) (Es : List Expr) {s s' : C.CS} {b : Bool}, (∀ E ∈ Es, ResEq envW E) →
      KOK s V env → Den (C.store s) V env W envW → (C.store s).decEs hs = some Es →
      allResolveH C W fl hs s = .ok (b, s') →
      s' = s ∧ b = Es.all (fun h => h.constsResolve envW)
  | [], Es, s, s', b, _, hk, _, hd, hr => by
    simp only [decEs, List.mapM_nil, Option.pure_def, Option.some.injEq] at hd
    subst hd
    simp only [allResolveH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨rfl, rfl⟩
  | h :: hs, Es, s, s', b, hEq, hk, hD, hd, hr => by
    simp only [decEs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd
    obtain ⟨E, hE, Es', hEs, rfl⟩ := hd
    simp only [allResolveH] at hr
    obtain ⟨b₁, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hb₁⟩ := constsResolveH_spec A hk hD hfl (hEq E List.mem_cons_self) hE h₁
    rw [hs₁] at h₂
    subst hb₁
    simp only [List.all_cons]
    cases hR : E.constsResolve envW
    · (try rw [hR] at h₂); rw [ite_bool_false] at h₂
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      exact ⟨rfl, rfl⟩
    · (try rw [hR] at h₂); rw [ite_bool_true] at h₂
      obtain ⟨hs₂, hb⟩ := allResolveH_spec A hfl hs Es' (fun x hx => hEq x (List.mem_cons_of_mem _ hx)) hk hD (by simp only [decEs]; exact hEs) h₂
      exact ⟨hs₂, by rw [hb]; rfl⟩

/-- `divModCertGuardH` is `divModCertGuard` (on the substituted handles). -/
theorem divModCertGuardH_spec (A : ArmEnv C KOK) {s s' : C.CS} {W : EnvV} {envW : Env}
    {fl : Bool × Bool × Bool} {hyps' : List Handle} {eqE' sp : Handle} {N : Name} {Val : Expr}
    {hyps : List Expr} {eqE proof : Expr} {b : Bool}
    (hk : KOK s V env) (hD : Den (C.store s) V env W envW) (hfl : fl = (natLitFlag envW, strLitFlag envW))
    (hvr : resolves envW Val = true) (hns : (∀ h ∈ hyps, noStrE h = true) ∧ noStrE eqE = true)
    (hnp : noStrE proof = true)
    (hsr : SRel N Val (C.store s) (hyps', eqE') (hyps, eqE)) (hpr : PRel N Val (C.store s) sp proof)
    (hr : divModCertGuardH C W fl hyps' eqE' sp s = .ok (b, s')) :
    s' = s ∧ b = divModCertGuard envW N Val hyps eqE proof := by
  unfold divModCertGuardH at hr
  unfold divModCertGuard
  obtain ⟨g, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, hg⟩ := termGuardH_spec A hk hD hfl (.substConstAll hvr hnp) hpr h₁
  rw [hs₁] at h₂
  subst hg
  cases hT : ((Expr.substConstAll N Val proof).looseBVarsBounded 0 &&
      !(Expr.substConstAll N Val proof).hasFvar &&
      (Expr.substConstAll N Val proof).allLevelParamsDefined [] &&
      (Expr.substConstAll N Val proof).constsResolve envW)
  · (try rw [hT] at h₂); rw [ite_bool_false] at h₂
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    exact ⟨rfl, by simp only [Bool.false_and]⟩
  · (try rw [hT] at h₂); rw [ite_bool_true] at h₂
    obtain ⟨g₂, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨hs₂, hg₂⟩ := allResolveH_spec A hfl hyps' _ (fun E hE => by
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hE
      exact .substConst0 hvr (hns.1 h hh)) hk hD hsr.1 h₃
    rw [hs₂] at h₄
    subst hg₂
    cases hA : (hyps.map (Expr.substConst0 N Val)).all (fun h => h.constsResolve envW)
    · (try rw [hA] at h₄); rw [ite_bool_false] at h₄
      obtain ⟨rfl, rfl⟩ := wm_pure h₄
      exact ⟨rfl, by simp only [Bool.true_and, Bool.false_and]⟩
    · (try rw [hA] at h₄); rw [ite_bool_true] at h₄
      obtain ⟨rfl, hb⟩ := constsResolveH_spec A hk hD hfl (.substConst0 hvr hns.2) hsr.2 h₄
      exact ⟨rfl, by simp only [Bool.true_and, hb]⟩

/-- `certsGuardH` over the zip is `divModCertsGuard`'s `all` over the zip. -/
theorem certsGuardH_spec (A : ArmEnv C KOK) {W : EnvV} {envW : Env} {fl : Bool × Bool × Bool} {N : Name}
    {Val : Expr} (hfl : fl = (natLitFlag envW, strLitFlag envW)) (hvr : resolves envW Val = true) :
    ∀ (stS : List (List Handle × Handle)) (stmts : List (List Expr × Expr)) (sps : List Handle)
      (proofs : List Expr) {s s' : C.CS} {b : Bool},
      (∀ st ∈ stmts, (∀ h ∈ st.1, noStrE h = true) ∧ noStrE st.2 = true) → (∀ p ∈ proofs, noStrE p = true) →
      KOK s V env → Den (C.store s) V env W envW → Rel2 (SRel N Val (C.store s)) stS stmts →
      Rel2 (PRel N Val (C.store s)) sps proofs →
      certsGuardH C W fl (stS.zip sps) s = .ok (b, s') →
      s' = s ∧ b = (stmts.zip proofs).all (fun p => divModCertGuard envW N Val p.1.1 p.1.2 p.2)
  | [], [], sps, proofs, s, s', b, _, _, hk, _, _, _, hr => by
    simp only [List.zip_nil_left, certsGuardH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨rfl, by simp only [List.zip_nil_left, List.all_nil]⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, _, _, _, _, _, _, _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], [], s, s', b, _, _, hk, _, _, _, hr => by
    simp only [List.zip_nil_right, certsGuardH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨rfl, by simp only [List.zip_nil_right, List.all_nil]⟩
  | _ :: _, _ :: _, [], _ :: _, _, _, _, _, _, _, _, _, h, _ => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, h, _ => h.elim
  | (hy', q') :: stS, (hy, q) :: stmts, sp :: sps, proof :: proofs, s, s', b, hns, hnp, hk, hD,
      ⟨hsr, hsrs⟩, ⟨hpr, hprs⟩, hr => by
    simp only [List.zip_cons_cons, certsGuardH] at hr
    obtain ⟨g, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hg⟩ := divModCertGuardH_spec A hk hD hfl hvr (hns _ List.mem_cons_self)
      (hnp _ List.mem_cons_self) hsr hpr h₁
    rw [hs₁] at h₂
    subst hg
    simp only [List.zip_cons_cons, List.all_cons]
    cases hG : divModCertGuard envW N Val hy q proof
    · (try rw [hG] at h₂); rw [ite_bool_false] at h₂
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      exact ⟨rfl, rfl⟩
    · (try rw [hG] at h₂); rw [ite_bool_true] at h₂
      obtain ⟨hs₂, hb⟩ := certsGuardH_spec A hfl hvr stS stmts sps proofs
        (fun st h => hns st (List.mem_cons_of_mem _ h)) (fun p h => hnp p (List.mem_cons_of_mem _ h)) hk hD hsrs hprs h₂
      exact ⟨hs₂, by rw [hb]; rfl⟩

/-- A lift of a store function that grows the store and returns a handle decoding to `E`. -/
theorem liftG_spec (A : ArmEnv C KOK) {f : Store → Option (Handle × Store)} {s s' : C.CS} {h : Handle}
    {E : Expr} (hk : KOK s V env)
    (hf : ∀ st', f (C.store s) = some (h, st') → Grows (C.store s) st' ∧ st'.decodeE h = some E)
    (hr : C.liftStore f s = .ok (h, s')) : Step C KOK V env s s' ∧ (C.store s').decodeE h = some E := by
  obtain ⟨hs, hf'⟩ := lift_spec A hk (fun st' hi => (hf st' hi).1) hr
  exact ⟨hs, (hf _ hf').2⟩

theorem decEs_cons_inv {st : Store} {a : Handle} {l : List Handle} {Es : List Expr}
    (h : st.decEs (a :: l) = some Es) :
    ∃ E Es', Es = E :: Es' ∧ st.decodeE a = some E ∧ st.decEs l = some Es' := by
  simp only [decEs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨E, hE, Es', hEs, rfl⟩ := h
  exact ⟨E, Es', rfl, hE, hEs⟩

theorem decEs_nil_inv {st : Store} {Es : List Expr} (h : st.decEs [] = some Es) : Es = [] := by
  simp only [decEs, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
  exact h.symm

/-- `certAppliedH` is `divModCertApplied`. -/
theorem certAppliedH_spec (A : ArmEnv C KOK) {s s' : C.CS} {sp : Handle} {hyps' : List Handle}
    {SP : Expr} {Hs : List Expr} {ap : Handle} (hk : KOK s V env)
    (hsp : (C.store s).decodeE sp = some SP) (hhy : (C.store s).decEs hyps' = some Hs)
    (hr : certAppliedH C sp hyps' s = .ok (ap, s')) :
    Step C KOK V env s s' ∧ (C.store s').decodeE ap = some (divModCertApplied SP Hs) := by
  unfold certAppliedH at hr
  obtain ⟨nt, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, hdnt⟩ := exprH_spec A hk h₁
  obtain ⟨x, s₂, h₃, h₄⟩ := wm_bind h₂
  obtain ⟨hs₂, hdx⟩ := liftG_spec A hs₁.1 (fun st' hi => mkFVar_grows (A.ctx hs₁.1) (A.wf hs₁.1) hdnt hi) h₃
  obtain ⟨y, s₃, h₅, h₆⟩ := wm_bind h₄
  obtain ⟨hs₃, hdy⟩ := liftG_spec A hs₂.1
    (fun st' hi => mkFVar_grows (A.ctx hs₂.1) (A.wf hs₂.1) (decodeE_ext hs₂.2 hdnt) hi) h₅
  have hs₁₃ := (hs₁.trans hs₂).trans hs₃
  obtain ⟨b₁, s₄, h₇, h₈⟩ := wm_bind h₆
  obtain ⟨hs₄, hdb₁⟩ := liftG_spec A hs₃.1
    (fun st' hi => mkApp_grows (A.wf hs₃.1) (decodeE_ext hs₁₃.2 hsp) (decodeE_ext hs₃.2 hdx) hi) h₇
  obtain ⟨base, s₅, h₉, h₁₀⟩ := wm_bind h₈
  obtain ⟨hs₅, hdbase⟩ := liftG_spec A hs₄.1
    (fun st' hi => mkApp_grows (A.wf hs₄.1) hdb₁ (decodeE_ext hs₄.2 hdy) hi) h₉
  have hs₁₅ := (hs₁₃.trans hs₄).trans hs₅
  have hhy₅ := decEs_ext hs₁₅.2 hhy
  unfold divModCertApplied
  match hyps', Hs, hhy₅, h₁₀ with
  | [], Hs, hh, h₁₀ =>
    rw [decEs_nil_inv hh]
    obtain ⟨rfl, rfl⟩ := wm_pure h₁₀
    exact ⟨hs₁₅, hdbase⟩
  | [a], Hs, hh, h₁₀ =>
    obtain ⟨E, Es', rfl, hE, hEs⟩ := decEs_cons_inv hh
    rw [decEs_nil_inv hEs]
    obtain ⟨v2, s₆, h₁₁, h₁₂⟩ := wm_bind h₁₀
    obtain ⟨hs₆, hdv2⟩ := liftG_spec A hs₁₅.1 (fun st' hi => mkFVar_grows (A.ctx hs₁₅.1) (A.wf hs₁₅.1) hE hi) h₁₁
    obtain ⟨hs₇, hd⟩ := liftG_spec A hs₆.1
      (fun st' hi => mkApp_grows (A.wf hs₆.1) (decodeE_ext hs₆.2 hdbase) hdv2 hi) h₁₂
    exact ⟨(hs₁₅.trans hs₆).trans hs₇, hd⟩
  | [a, a₂], Hs, hh, h₁₀ =>
    obtain ⟨E, Es₁, rfl, hE, hEs⟩ := decEs_cons_inv hh
    obtain ⟨E₂, Es₂, rfl, hE₂, hEs₂⟩ := decEs_cons_inv hEs
    rw [decEs_nil_inv hEs₂]
    obtain ⟨v2, s₆, h₁₁, h₁₂⟩ := wm_bind h₁₀
    obtain ⟨hs₆, hdv2⟩ := liftG_spec A hs₁₅.1 (fun st' hi => mkFVar_grows (A.ctx hs₁₅.1) (A.wf hs₁₅.1) hE hi) h₁₁
    obtain ⟨a₁, s₇, h₁₃, h₁₄⟩ := wm_bind h₁₂
    obtain ⟨hs₇, hda₁⟩ := liftG_spec A hs₆.1
      (fun st' hi => mkApp_grows (A.wf hs₆.1) (decodeE_ext hs₆.2 hdbase) hdv2 hi) h₁₃
    have hs₆₇ := hs₆.trans hs₇
    obtain ⟨v3, s₈, h₁₅, h₁₆⟩ := wm_bind h₁₄
    obtain ⟨hs₈, hdv3⟩ := liftG_spec A hs₇.1
      (fun st' hi => mkFVar_grows (A.ctx hs₇.1) (A.wf hs₇.1) (decodeE_ext hs₆₇.2 hE₂) hi) h₁₅
    obtain ⟨hs₉, hd⟩ := liftG_spec A hs₈.1
      (fun st' hi => mkApp_grows (A.wf hs₈.1) (decodeE_ext hs₈.2 hda₁) hdv3 hi) h₁₆
    exact ⟨((hs₁₅.trans hs₆₇).trans hs₈).trans hs₉, hd⟩
  | a :: a₂ :: a₃ :: rest, Hs, hh, h₁₀ =>
    obtain ⟨E, Es₁, rfl, -, hEs⟩ := decEs_cons_inv hh
    obtain ⟨E₂, Es₂, rfl, -, hEs₂⟩ := decEs_cons_inv hEs
    obtain ⟨E₃, Es₃, rfl, -, -⟩ := decEs_cons_inv hEs₂
    obtain ⟨rfl, rfl⟩ := wm_pure h₁₀
    exact ⟨hs₁₅, hdbase⟩

/-- `checkDivModCertsH` is `checkDivModCerts` of the pure operations at `env` (on scoped statements). -/
theorem checkDivModCertsH_spec (A : ArmEnv C KOK) {fl : Bool × Bool × Bool} {N : Name} {Val : Expr}
    (hfl : fl = (natLitFlag env, strLitFlag env)) (hvf : Val.hasFvar = false)
    (hvr : resolves env Val = true) :
    ∀ (stS : List (List Handle × Handle)) (stmts : List (List Expr × Expr)) (sps : List Handle)
      (proofs : List Expr) {s s' : C.CS} {b : Bool},
      KOK s V env → Rel2 (SRel N Val (C.store s)) stS stmts → Rel2 (PRel N Val (C.store s)) sps proofs →
      (∀ st ∈ stmts, (∀ hyp ∈ st.1, hyp.wscopedB 2 = true) ∧ st.2.wscopedB 4 = true) →
      (∀ st ∈ stmts, (∀ h ∈ st.1, noStrE h = true) ∧ noStrE st.2 = true) → (∀ p ∈ proofs, noStrE p = true) →
      checkDivModCertsH C V fl stS sps s = .ok (b, s') →
      Step C KOK V env s s' ∧
        checkDivModCerts (pureOps .verified) env N Val stmts proofs = .ok b
  | [], [], [], [], s, s', b, hk, _, _, _, _, _, hr => by
    simp only [checkDivModCertsH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | [], [], _ :: _, _ :: _, s, s', b, hk, _, _, _, _, _, hr => by
    simp only [checkDivModCertsH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | _ :: _, _ :: _, [], [], s, s', b, hk, _, _, _, _, _, hr => by
    simp only [checkDivModCertsH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | [], _ :: _, _, _, _, _, _, _, h, _, _, _, _, _ => h.elim
  | _ :: _, [], _, _, _, _, _, _, h, _, _, _, _, _ => h.elim
  | _, _, [], _ :: _, _, _, _, _, _, h, _, _, _, _ => h.elim
  | _, _, _ :: _, [], _, _, _, _, _, h, _, _, _, _ => h.elim
  | (hy', q') :: stS, (hy, q) :: stmts, sp :: sps, proof :: proofs, s, s', b, hk,
      ⟨hsr, hsrs⟩, ⟨hpr, hprs⟩, hsc, hns, hnp, hr => by
    simp only [checkDivModCertsH] at hr
    obtain ⟨g, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hg⟩ := divModCertGuardH_spec A hk (Den.base _ V env) hfl hvr (hns _ List.mem_cons_self)
      (hnp _ List.mem_cons_self) hsr hpr h₁
    rw [hs₁] at h₂
    subst hg
    have hsc₀ := hsc (hy, q) List.mem_cons_self
    cases hG : divModCertGuard env N Val hy q proof
    · (try rw [hG] at h₂); rw [ite_bool_false] at h₂
      obtain ⟨rfl, rfl⟩ := wm_pure h₂
      refine ⟨Step.refl hk, ?_⟩
      simp only [checkDivModCerts, hG]
      rfl
    · (try rw [hG] at h₂); rw [ite_bool_true] at h₂
      obtain ⟨ap, s₂, h₃, h₄⟩ := wm_bind h₂
      obtain ⟨hs₂, hdap⟩ := certAppliedH_spec A hk hpr hsr.1 h₃
      obtain ⟨tp, s₃, h₅, h₆⟩ := wm_bind h₄
      have hwap := Cached.divModCertApplied_wscoped (env := env) hvf hsc₀.1 hG
      obtain ⟨hk₃, hx₃, v, hdv, hwv, hinf⟩ := A.infer hs₂.1 hdap hwap h₅
      have hs₁₃ : Step C KOK V env s s₃ := hs₂.trans ⟨hk₃, hx₃⟩
      obtain ⟨x, s₄, h₇, h₈⟩ := wm_bind h₆
      have hweq : Expr.WScoped 4 (Expr.substConst0 N Val q) :=
        Expr.WScoped.of_wscopedB (wscopedB_substConst0 hvf q hsc₀.2)
      obtain ⟨hk₄, hx₄, hdef⟩ := A.defeq hk₃ hdv (decodeE_ext hs₁₃.2 hsr.2) hwv hweq h₇
      have hs₁₄ : Step C KOK V env s s₄ := hs₁₃.trans ⟨hk₄, hx₄⟩
      cases x
      · rw [ite_bool_false] at h₈
        obtain ⟨rfl, rfl⟩ := wm_pure h₈
        refine ⟨hs₁₄, ?_⟩
        simp only [checkDivModCerts, hG, hinf, ↓reduceIte, except_ok_bind, hdef, ite_bool_false]
        rfl
      · rw [ite_bool_true] at h₈
        obtain ⟨hs₅, hrest⟩ := checkDivModCertsH_spec A hfl hvf hvr stS stmts sps proofs hk₄
          (hsrs.mono (fun _ _ h => SRel.ext hs₁₄.2 h)) (hprs.mono (fun _ _ h => PRel.ext hs₁₄.2 h))
          (fun st hst => hsc st (List.mem_cons_of_mem _ hst))
          (fun st h => hns st (List.mem_cons_of_mem _ h)) (fun p h => hnp p (List.mem_cons_of_mem _ h)) h₈
        refine ⟨hs₁₄.trans hs₅, ?_⟩
        simp only [checkDivModCerts, hG, hinf, ↓reduceIte, except_ok_bind, hdef]
        exact hrest

/-- `checkTypePinsH` is `checkTypePins` of the pure operations at `env` (on closed type pins). -/
theorem checkTypePinsH_spec (A : ArmEnv C KOK) :
    ∀ (tps : List (Handle × Handle)) (l : List (Name × Expr)) {s s' : C.CS} {b : Bool},
      KOK s V env → Rel2 (TPRel (C.store s)) tps l →
      (∀ p ∈ l, (typePinStored env p.1).hasFvar = false ∧ p.2.hasFvar = false) →
      checkTypePinsH C V tps s = .ok (b, s') →
      Step C KOK V env s s' ∧ checkTypePins (pureOps .verified) env l = .ok b
  | [], [], s, s', b, hk, _, _, hr => by
    simp only [checkTypePinsH] at hr
    obtain ⟨rfl, rfl⟩ := wm_pure hr
    exact ⟨Step.refl hk, rfl⟩
  | [], _ :: _, _, _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, _, _, h, _, _ => h.elim
  | (hn, ht) :: rest, (n, T) :: l, s, s', b, hk, ⟨⟨hdn, hdt⟩, hrest⟩, hcl, hr => by
    simp only [checkTypePinsH] at hr
    obtain ⟨sty, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hdsty⟩ := typePinStoredH_spec A hk (Den.base _ V env) hdn h₁
    obtain ⟨x, s₂, h₃, h₄⟩ := wm_bind h₂
    have hcl₀ := hcl (n, T) List.mem_cons_self
    obtain ⟨hk₂, hx₂, hdef⟩ := A.defeq hs₁.1 hdsty (decodeE_ext hs₁.2 hdt)
      (Expr.WScoped.of_not_hasFvar hcl₀.1) (Expr.WScoped.of_not_hasFvar hcl₀.2) h₃
    have hs₁₂ : Step C KOK V env s s₂ := hs₁.trans ⟨hk₂, hx₂⟩
    cases x
    · rw [ite_bool_false] at h₄
      obtain ⟨rfl, rfl⟩ := wm_pure h₄
      refine ⟨hs₁₂, ?_⟩
      simp only [checkTypePins, hdef]
      rfl
    · rw [ite_bool_true] at h₄
      obtain ⟨hs₃, hq⟩ := checkTypePinsH_spec A rest l hk₂
        (hrest.mono (fun _ _ h => TPRel.ext hs₁₂.2 h)) (fun p hp => hcl p (List.mem_cons_of_mem _ hp)) h₄
      refine ⟨hs₁₂.trans hs₃, ?_⟩
      simp only [checkTypePins, hdef]
      exact hq

/-- `checkDivModPinAtH` is `checkDivModPinAt` of the pure operations at `env` (the variant's guards hold). -/
theorem checkDivModPinAtH_spec (A : ArmEnv C KOK) {fl : Bool × Bool × Bool} {N : Name} {Val : Expr}
    {ps : NatOpPinSet} (hfl : fl = (natLitFlag env, strLitFlag env)) (hvf : Val.hasFvar = false)
    (hvr : resolves env Val = true) (hps : PinNoStr ps) (hN : N ∈ natDivModNames) {s s' : C.CS} {value' pin : Handle} {tps : List (Handle × Handle)}
    {stS : List (List Handle × Handle)} {sps : List Handle} {b : Bool}
    (hk : KOK s V env) (hv : (C.store s).decodeE value' = some Val)
    (hp : (C.store s).decodeE pin = some (divModDeclPin ps N))
    (ht : Rel2 (TPRel (C.store s)) tps (divModTypePins ps N))
    (hst : Rel2 (SRel N Val (C.store s)) stS (divModCertStmts N))
    (hsp : Rel2 (PRel N Val (C.store s)) sps (divModCertProofs ps N))
    (hg : (divModPinGuard ps env N && divModCertsGuard ps env N Val) = true)
    (hr : checkDivModPinAtH C V fl value' pin tps stS sps s = .ok (b, s')) :
    Step C KOK V env s s' ∧ checkDivModPinAt (pureOps .verified) env N Val ps = .ok b := by
  unfold checkDivModPinAtH at hr
  obtain ⟨x, s₁, h₁, h₂⟩ := wm_bind hr
  obtain ⟨hs₁, hx⟩ := checkTypePinsH_spec A tps _ hk ht (Cached.divModTypePins_hasFvar hg) h₁
  unfold checkDivModPinAt
  cases x
  · rw [ite_bool_false] at h₂
    obtain ⟨rfl, rfl⟩ := wm_pure h₂
    refine ⟨hs₁, ?_⟩
    simp only [hx, except_ok_bind, ite_bool_false]
    rfl
  · rw [ite_bool_true] at h₂
    obtain ⟨y, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨hk₂, hx₂, hdef⟩ := A.defeq hs₁.1 (decodeE_ext hs₁.2 hv) (decodeE_ext hs₁.2 hp)
      (Expr.WScoped.of_not_hasFvar hvf) (Expr.WScoped.of_not_hasFvar (Cached.divModDeclPin_hasFvar hg)) h₃
    have hs₁₂ : Step C KOK V env s s₂ := hs₁.trans ⟨hk₂, hx₂⟩
    cases y
    · rw [ite_bool_false] at h₄
      obtain ⟨rfl, rfl⟩ := wm_pure h₄
      refine ⟨hs₁₂, ?_⟩
      simp only [hx, except_ok_bind, hdef, ite_bool_false]
      rfl
    · rw [ite_bool_true] at h₄
      obtain ⟨hs₃, hc⟩ := checkDivModCertsH_spec A hfl hvf hvr stS _ sps _ hk₂
        (hst.mono (fun _ _ h => SRel.ext hs₁₂.2 h)) (hsp.mono (fun _ _ h => PRel.ext hs₁₂.2 h))
        (divModCertStmts_wscopedB hN) (certStmts_noStrE hN) (hps.proofs N) h₄
      refine ⟨hs₁₂.trans hs₃, ?_⟩
      simp only [hx, except_ok_bind, hdef]
      exact hc

/-- **The variant loop** (`divModLoopH`) is `checkDivModPinLoop` of the pure operations at `env`: an accepted
run (some variant matched) is con-leche's `.ok ()`, for any list of reasons already collected. -/
theorem divModLoopH_spec (A : ArmEnv C KOK) {fl : Bool × Bool × Bool} {N : Name} {c value' : Handle} {Val : Expr}
    {stS : List (List Handle × Handle)} {inl : Handle × Handle} (hfl : fl = (natLitFlag env, strLitFlag env))
    (hvf : Val.hasFvar = false) (hvr : resolves env Val = true) (hN : N ∈ natDivModNames) :
    ∀ (pins : List NatOpPinSet) (k : Nat) (pst : Pins.PinSt) (tried : List String) {s s' : C.CS}
      {pst' : Pins.PinSt}, PinsNoStr pins →
      KOK s V env → InlineOK (C.store s) inl.1 inl.2 →
      (C.store s).decodeN c = some N → (C.store s).decodeE value' = some Val →
      Rel2 (SRel N Val (C.store s)) stS (divModCertStmts N) →
      divModLoopH C V fl N c value' stS inl k pst pins s = .ok (pst', s') →
      Step C KOK V env s s' ∧ checkDivModPinLoop (pureOps .verified) env N Val pins tried = .ok ()
  | [], k, pst, tried, s, s', pst', _, hk, hin, hc, hv, hst, hr => by
    simp only [divModLoopH] at hr
    obtain ⟨⟨r, p⟩, s₀, h₀, h₁⟩ := wm_bind hr
    cases r <;> exact (wm_exit h₁).elim
  | ps :: rest, k, pst, tried, s, s', pst', hpns, hk0, hin0, hc0, hv0, hst0, hr0 => by
    have hps : PinNoStr ps := hpns ps List.mem_cons_self
    have hrns : PinsNoStr rest := fun q hq => hpns q (List.mem_cons_of_mem _ hq)
    simp only [divModLoopH] at hr0
    obtain ⟨⟨r, pst₁⟩, s₀, h₀, hr⟩ := wm_bind hr0
    obtain ⟨hsP, hin⟩ := pnVariantW_spec A hk0 hin0 h₀
    cases r with
    | none => exact (wm_exit hr).elim
    | some _ =>
    simp only at hr
    have hk := hsP.1
    have hc := decodeN_ext hsP.2 hc0
    have hv := decodeE_ext hsP.2 hv0
    have hst := hst0.mono (fun _ _ h => SRel.ext hsP.2 h)
    obtain ⟨pin, s₁, h₁, h₂⟩ := wm_bind hr
    obtain ⟨hs₁, hdp⟩ := exprH_spec A hk h₁
    obtain ⟨tps, s₂, h₃, h₄⟩ := wm_bind h₂
    obtain ⟨hs₂, htps⟩ := typePinsInternH_spec A _ hs₁.1 h₃
    have hs₁₂ := hs₁.trans hs₂
    obtain ⟨prs, s₃, h₅, h₆⟩ := wm_bind h₄
    obtain ⟨hs₃, hf₃⟩ := lift_spec A hs₁₂.1
      (fun st' hi => (internExprsT_spec (A.ctx hs₁₂.1) (A.wf hs₁₂.1) hi).1) h₅
    have hdprs := (internExprsT_spec (A.ctx hs₁₂.1) (A.wf hs₁₂.1) hf₃).2
    have hs₁₃ := hs₁₂.trans hs₃
    obtain ⟨sps, s₄, h₇, h₈⟩ := wm_bind h₆
    have hwf₃ := A.wf hs₁₃.1
    have hc₃ := decodeN_ext hs₁₃.2 hc
    have hv₃ := decodeE_ext hs₁₃.2 hv
    obtain ⟨hs₄, hf₄⟩ := lift_spec A hs₁₃.1
      (fun st' hi => (substConstAllListH_spec hwf₃ hc₃ hv₃ hdprs hi).1) h₇
    have hdsps := (substConstAllListH_spec hwf₃ hc₃ hv₃ hdprs hf₄).2
    have hs₁₄ := hs₁₃.trans hs₄
    have hst₄ := hst.mono (fun _ _ h => SRel.ext hs₁₄.2 h)
    have htps₄ := htps.mono (fun _ _ h => TPRel.ext (Ext.trans hs₃.2 hs₄.2) h)
    have hdp₄ := decodeE_ext (Ext.trans hs₂.2 (Ext.trans hs₃.2 hs₄.2)) hdp
    have hsps₄ : Rel2 (PRel N Val (C.store s₄)) sps (divModCertProofs ps N) := decEs_map_rel2 hdsps
    obtain ⟨g, s₅, h₉, h₁₀⟩ := wm_bind h₈
    have hg : Step C KOK V env s₄ s₅ ∧ g = (divModPinGuard ps env N && divModCertsGuard ps env N Val) := by
      obtain ⟨g₁, s₆, h₁₁, h₁₂⟩ := wm_bind h₉
      obtain ⟨hs₆, hg₁⟩ := divModPinGuardH_spec A hs₁₄.1 (Den.base _ V env) hfl
        (.of_noStrE (hps.declPin N)) (fun p hp => .of_noStrE (hps.typePins N p hp)) hdp₄ htps₄ h₁₁
      rw [← divModPinGuard_eq] at hg₁
      subst hg₁
      cases hP : divModPinGuard ps env N
      · (try rw [hP] at h₁₂); rw [ite_bool_false] at h₁₂
        obtain ⟨rfl, rfl⟩ := wm_pure h₁₂
        exact ⟨hs₆, rfl⟩
      · (try rw [hP] at h₁₂); rw [ite_bool_true] at h₁₂
        obtain ⟨rfl, hb⟩ := certsGuardH_spec A hfl hvr stS _ sps _ (certStmts_noStrE hN) (hps.proofs N) hs₆.1 (Den.base _ V env)
          (hst₄.mono (fun _ _ h => SRel.ext hs₆.2 h)) (hsps₄.mono (fun _ _ h => PRel.ext hs₆.2 h)) h₁₂
        exact ⟨hs₆, by rw [hb]; rfl⟩
    obtain ⟨hs₅, hg⟩ := hg
    have hs₁₅ := hs₁₄.trans hs₅
    subst hg
    simp only [checkDivModPinLoop]
    cases hG : (divModPinGuard ps env N && divModCertsGuard ps env N Val)
    · (try rw [hG] at h₁₀); rw [ite_bool_false] at h₁₀
      rw [ite_bool_false]
      obtain ⟨hs₆, hl⟩ := divModLoopH_spec A hfl hvf hvr hN rest (k + 1) pst₁ _ hrns hs₁₅.1 (hin.ext hs₁₅.2)
        (decodeN_ext hs₁₅.2 hc) (decodeE_ext hs₁₅.2 hv) (hst.mono (fun _ _ h => SRel.ext hs₁₅.2 h)) h₁₀
      exact ⟨hsP.trans (hs₁₅.trans hs₆), hl⟩
    · (try rw [hG] at h₁₀); rw [ite_bool_true] at h₁₀
      rw [ite_bool_true]
      obtain ⟨b, s₆, h₁₁, h₁₂⟩ := wm_bind h₁₀
      obtain ⟨hs₆, hat⟩ := checkDivModPinAtH_spec A hfl hvf hvr hps hN hs₁₅.1 (decodeE_ext hs₁₅.2 hv)
        (decodeE_ext hs₅.2 hdp₄) (htps₄.mono (fun _ _ h => TPRel.ext hs₅.2 h))
        (hst.mono (fun _ _ h => SRel.ext hs₁₅.2 h)) (hsps₄.mono (fun _ _ h => PRel.ext hs₅.2 h)) hG h₁₁
      have hs₁₆ := hs₁₅.trans hs₆
      cases b
      · rw [ite_bool_false] at h₁₂
        obtain ⟨hs₇, hl⟩ := divModLoopH_spec A hfl hvf hvr hN rest (k + 1) pst₁ _ hrns hs₁₆.1 (hin.ext hs₁₆.2)
          (decodeN_ext hs₁₆.2 hc) (decodeE_ext hs₁₆.2 hv) (hst.mono (fun _ _ h => SRel.ext hs₁₆.2 h)) h₁₂
        refine ⟨hsP.trans (hs₁₆.trans hs₇), ?_⟩
        simp only [hat, except_ok_bind, ite_bool_false]
        exact hl
      · rw [ite_bool_true] at h₁₂
        obtain ⟨-, rfl⟩ := wm_pure h₁₂
        refine ⟨hsP.trans hs₁₆, ?_⟩
        simp only [hat, except_ok_bind]
        rfl

end DivModGuards

end ConLecheX86.Link.NatPins

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins ConLecheX86.Link.NatPins

theorem checkDivModPinH_link {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} (A : ArmEnv C KOK)
    {pins : List NatOpPinSet} {pst pst' : Pins.PinSt} {inl : Handle × Handle} {s s' : C.CS} {V : EnvV}
    {env : Env} {ci : CInfoH} {c : Handle}
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (hk : KOK s V env) (hin : InlineOK (C.store s) inl.1 inl.2)
    (hci : (C.store s).decCI ci = some (.defnInfo cv value hint))
    (hc : (C.store s).decodeN c = some cv.name) (hN : cv.name ∈ natDivModNames)
    (hvf : value.hasFvar = false) (hvr : resolves env value = true) (hpins : PinsNoStr pins)
    (hrun : checkDivModPinH C pins pst inl V ci c s = .ok (pst', s')) :
    KOK s' V env ∧ (C.store s).Ext (C.store s') ∧
      checkDivModPin (pureOps .verified) pins env ⟨.defnInfo cv value hint :: env.consts, env.tables⟩
        cv.name = .ok () := by
  unfold checkDivModPinH at hrun
  obtain ⟨N, s₀, h₀, h₁⟩ := wm_bind hrun
  obtain ⟨hcN, hs₀⟩ := nameOf_ok h₀
  rw [hc] at hcN
  cases hcN
  rw [hs₀] at h₁
  have hD₂ : Den (C.store s) V env (V.pushOvl ci) ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ :=
    .inr ⟨ci, _, rfl, rfl, hci⟩
  obtain ⟨g, s₁, h₂, h₃⟩ := wm_bind h₁
  obtain ⟨hs₁, hg⟩ := divModEnvGuardH_spec A hk hD₂ hc h₂
  subst hg
  unfold checkDivModPin
  cases hG : divModEnvGuard ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name
  · (try rw [hG] at h₃); rw [ite_bool_false] at h₃
    exact (wm_exit h₃).elim
  (try rw [hG] at h₃); rw [ite_bool_true] at h₃
  obtain ⟨o, s₂, h₄, h₅⟩ := wm_bind h₃
  obtain ⟨hs₂, ho⟩ := findHd_spec A hs₁.1 (hD₂.ext hs₁.2) (decodeN_ext hs₁.2 hc) h₄
  rw [hs₂] at h₅
  have hfind := find?_cons_self (.defnInfo cv value hint) env
  simp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hfind
  rw [hfind] at ho
  match o, ho with
  | none, h => exact h.elim
  | some c', hc' =>
    have htag := decCI_tag hc'
    cases c' <;> simp only [ciHTag, ciTag] at htag <;>
      first
        | exact absurd htag (by decide)
        | skip
    case defnInfo v' x' hh' =>
    obtain ⟨cv', e', heq, -, hx'⟩ := decCI_defn hc'
    simp only [ConstantInfo.defnInfo.injEq] at heq
    obtain ⟨rfl, rfl, -⟩ := heq
    dsimp only at h₅
    obtain ⟨fl, s₃, h₆, h₇⟩ := wm_bind h₅
    obtain ⟨hs₃, hfl⟩ := litFlagsH_spec A hs₁.1 (Den.base _ V env) h₆
    have hs₁₃ := hs₁.trans hs₃
    obtain ⟨stS, s₄, h₈, h₉⟩ := wm_bind h₇
    unfold stmtsSubstH at h₈
    obtain ⟨hs₄, hst⟩ := stmtsGo_spec A _ hs₁₃.1 (decodeN_ext hs₁₃.2 hc) (decodeE_ext hs₃.2 hx') h₈
    have hs₁₄ := hs₁₃.trans hs₄
    obtain ⟨hs₅, hl⟩ := divModLoopH_spec A hfl hvf hvr hN pins 0 pst [] hpins hs₁₄.1 (hin.ext hs₁₄.2)
      (decodeN_ext hs₁₄.2 hc) (decodeE_ext (Ext.trans hs₃.2 hs₄.2) hx') hst h₉
    have hs₁₅ := hs₁₄.trans hs₅
    refine ⟨hs₁₅.1, hs₁₅.2, ?_⟩
    simp only [hfind]
    exact hl

theorem defnPinsH_link {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} (A : ArmEnv C KOK)
    {pins : List NatOpPinSet} {pst pst' : Pins.PinSt} {inl : Handle × Handle} {s s' : C.CS} {V : EnvV}
    {env : Env} {ci : CInfoH} {c : Handle}
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (hk : KOK s V env) (hin : InlineOK (C.store s) inl.1 inl.2)
    (hci : (C.store s).decCI ci = some (.defnInfo cv value hint))
    (hc : (C.store s).decodeN c = some cv.name) (hvf : value.hasFvar = false)
    (hvr : resolves env value = true) (hpins : PinsNoStr pins)
    (hrun : defnPinsH C pins pst inl V ci c s = .ok (pst', s')) :
    KOK s' V env ∧ (C.store s).Ext (C.store s') ∧
      (natOpNames.contains cv.name = true →
        natOpGuard ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name = true ∧
        natOpStoredOk ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name = true ∧
        certifyEqs ((pureOps .verified).isDefEq env) 2
          ((natOpEquations 0 cv.name).map fun eq =>
            (Expr.substConst0 cv.name value eq.1, Expr.substConst0 cv.name value eq.2)) = .ok true) ∧
      (natDivModNames.contains cv.name = true →
        checkDivModPin (pureOps .verified) pins env ⟨.defnInfo cv value hint :: env.consts, env.tables⟩
          cv.name = .ok ()) := by
  unfold defnPinsH at hrun
  obtain ⟨N, s₀, h₀, h₁⟩ := wm_bind hrun
  obtain ⟨hcN, hs₀⟩ := nameOf_ok h₀
  rw [hc] at hcN
  cases hcN
  rw [hs₀] at h₁
  dsimp only at h₁
  have hseg2 : ∀ s₁, Step C KOK V env s s₁ →
      (if natDivModNames.contains cv.name = true then checkDivModPinH C pins pst inl V ci c else pure pst) s₁ =
        .ok (pst', s') →
      Step C KOK V env s s' ∧ (natDivModNames.contains cv.name = true →
        checkDivModPin (pureOps .verified) pins env ⟨.defnInfo cv value hint :: env.consts, env.tables⟩
          cv.name = .ok ()) := by
    intro s₁ hs₁ h₃
    cases hM : natDivModNames.contains cv.name
    · (try rw [hM] at h₃); rw [ite_bool_false] at h₃
      obtain ⟨-, rfl⟩ := wm_pure h₃
      exact ⟨hs₁, fun h => nomatch h⟩
    · (try rw [hM] at h₃); rw [ite_bool_true] at h₃
      obtain ⟨hk₂, hx₂, hdm⟩ := checkDivModPinH_link A hs₁.1 (hin.ext hs₁.2) (decCI_ext hs₁.2 hci)
        (decodeN_ext hs₁.2 hc) (List.contains_iff_mem.mp hM) hvf hvr hpins h₃
      exact ⟨hs₁.trans ⟨hk₂, hx₂⟩, fun _ => hdm⟩
  cases hO : natOpNames.contains cv.name
  · (try rw [hO] at h₁); rw [ite_bool_false] at h₁
    obtain ⟨hs, hdm⟩ := hseg2 s (Step.refl hk) h₁
    exact ⟨hs.1, hs.2, (fun h => nomatch h), hdm⟩
  · (try rw [hO] at h₁); rw [ite_bool_true] at h₁
    obtain ⟨u, s₁, h₂, h₃⟩ := wm_bind h₁
    obtain ⟨hk₁, hx₁, hr⟩ := natOpArmH_link A hk hci hc (List.contains_iff_mem.mp hO) hvf h₂
    obtain ⟨hs, hdm⟩ := hseg2 s₁ ⟨hk₁, hx₁⟩ h₃
    exact ⟨hs.1, hs.2, fun _ => hr, hdm⟩

theorem opaquePinH_link {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} (A : ArmEnv C KOK)
    {s s' : C.CS} {V : EnvV} {env : Env} {ci : CInfoH} {c value : Handle} {Ci : ConstantInfo} {Val : Expr}
    (hk : KOK s V env) (hci : (C.store s).decCI ci = some Ci) (hc : (C.store s).decodeN c = some Ci.name)
    (hv : (C.store s).decodeE value = some Val) (hvf : Val.hasFvar = false)
    (hrun : opaquePinH C V ci c value s = .ok ((), s')) :
    KOK s' V env ∧ (C.store s).Ext (C.store s') ∧
      (reduceOpNames.contains Ci.name = true →
        checkReducePin (pureOps .verified) env ⟨Ci :: env.consts, env.tables⟩ Ci.name Val = .ok ()) := by
  unfold opaquePinH at hrun
  obtain ⟨N, s₀, h₀, h₁⟩ := wm_bind hrun
  obtain ⟨hcN, hs₀⟩ := nameOf_ok h₀
  rw [hc] at hcN
  cases hcN
  rw [hs₀] at h₁
  cases hR : reduceOpNames.contains Ci.name
  · (try rw [hR] at h₁); rw [ite_bool_false] at h₁
    obtain ⟨-, rfl⟩ := wm_pure h₁
    exact ⟨hk, Ext.refl _, fun h => nomatch h⟩
  · (try rw [hR] at h₁); rw [ite_bool_true] at h₁
    obtain ⟨hk', hx', hr⟩ := checkReducePinH_link A hk hci hc hv hvf h₁
    exact ⟨hk', hx', fun _ => hr⟩

end ConLecheX86.Link

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins ConLecheX86.Link.NatPins

/-- The integration's invariant (the core's `KOKP P env V s` at a fixed prefix `P`, with `EnvWF env`), in
`ArmEnv`'s argument order. -/
def NatPins.KOKd {C : CoreI} (KOKP : Env → Env → EnvV → C.CS → Prop) (P : Env) : C.CS → EnvV → Env → Prop :=
  fun s V env => KOKP P env V s ∧ EnvWF env

/-- `natOpArmH_link` in the integration's shape. -/
theorem natOpArmH_pa {C : CoreI} {KOKP : Env → Env → EnvV → C.CS → Prop} {P : Env}
    (A : ArmEnv C (KOKd KOKP P)) {V : EnvV} {s s' : C.CS} {c : CInfoH} {v : ConstantVal} {e : Expr}
    {hint : ReducibilityHint}
    (hP : EnvWF P) (hk : KOKP P P V s) (hci : (C.store s).decCI c = some (.defnInfo v e hint))
    (hn : natOpNames.contains v.name = true) (hf : e.hasFvar = false)
    (hrun : natOpArmH C V c c.cv.name s = .ok ((), s')) :
    KOKP P P V s' ∧ (C.store s).Ext (C.store s') ∧
      natOpGuard ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = true ∧
      natOpStoredOk ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = true ∧
      certifyEqs ((pureOps .verified).isDefEq P) 2
        ((natOpEquations 0 v.name).map fun eq =>
          (Expr.substConst0 v.name e eq.1, Expr.substConst0 v.name e eq.2)) = .ok true := by
  obtain ⟨hk', hx, hr⟩ := natOpArmH_link A (env := P) ⟨hk, hP⟩ hci (decCI_name hci)
    (List.contains_iff_mem.mp hn) hf hrun
  exact ⟨hk'.1, hx, hr⟩

/-- `checkDivModPinH_link` in the integration's shape. -/
theorem checkDivModPinH_pa {C : CoreI} {KOKP : Env → Env → EnvV → C.CS → Prop} {P : Env}
    (A : ArmEnv C (KOKd KOKP P)) {V : EnvV} {s s' : C.CS} {pins : List NatOpPinSet} {pst pst' : Pins.PinSt}
    {inl : Handle × Handle} {c : CInfoH} {v : ConstantVal} {e : Expr} {hint : ReducibilityHint}
    (hP : EnvWF P) (hk : KOKP P P V s) (hin : InlineOK (C.store s) inl.1 inl.2)
    (hci : (C.store s).decCI c = some (.defnInfo v e hint))
    (hn : natDivModNames.contains v.name = true) (hf : e.hasFvar = false)
    (hvr : resolves P e = true) (hpins : PinsNoStr pins)
    (hrun : checkDivModPinH C pins pst inl V c c.cv.name s = .ok (pst', s')) :
    KOKP P P V s' ∧ (C.store s).Ext (C.store s') ∧
      checkDivModPin (pureOps .verified) pins P ⟨.defnInfo v e hint :: P.consts, P.tables⟩ v.name = .ok () := by
  obtain ⟨hk', hx, hr⟩ := checkDivModPinH_link A (env := P) ⟨hk, hP⟩ hin hci (decCI_name hci)
    (List.contains_iff_mem.mp hn) hf hvr hpins hrun
  exact ⟨hk'.1, hx, hr⟩

/-- `checkReducePinH_link` in the integration's shape. -/
theorem checkReducePinH_pa {C : CoreI} {KOKP : Env → Env → EnvV → C.CS → Prop} {P : Env}
    (A : ArmEnv C (KOKd KOKP P)) {V : EnvV} {s s' : C.CS} {c : CInfoH} {v : ConstantVal}
    {x : Handle} {e : Expr}
    (hP : EnvWF P) (hk : KOKP P P V s) (hci : (C.store s).decCI c = some (.axiomInfo v))
    (hx : (C.store s).decodeE x = some e) (_hn : reduceOpNames.contains v.name = true)
    (hf : e.hasFvar = false)
    (hrun : checkReducePinH C V c c.cv.name x s = .ok ((), s')) :
    KOKP P P V s' ∧ (C.store s).Ext (C.store s') ∧
      checkReducePin (pureOps .verified) P ⟨.axiomInfo v :: P.consts, P.tables⟩ v.name e = .ok () := by
  obtain ⟨hk', hx', hr⟩ := checkReducePinH_link A (env := P) ⟨hk, hP⟩ hci (decCI_name hci) hx hf hrun
  exact ⟨hk'.1, hx', hr⟩

end ConLecheX86.Link
