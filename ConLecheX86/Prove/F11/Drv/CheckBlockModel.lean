-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Some lemmas follow Batteries (https://github.com/leanprover-community/batteries, commit b4b25a3).
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.G4Callees

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.CheckBlock

/-! ## The overlay grown by pushes -/

/-- `fe'` is `fe` with constants consed in front of its overlay; nothing else differs. -/
def OvlX (fe fe' : EnvV) : Prop := ∃ cs : List CInfoH, fe' = { fe with ovl := cs ++ fe.ovl }

theorem OvlX.refl (fe : EnvV) : OvlX fe fe := ⟨[], by cases fe; rfl⟩

theorem OvlX.trans {a b c : EnvV} (h1 : OvlX a b) (h2 : OvlX b c) : OvlX a c := by
  obtain ⟨cs1, rfl⟩ := h1
  obtain ⟨cs2, rfl⟩ := h2
  exact ⟨cs2 ++ cs1, by simp only [List.append_assoc]⟩

theorem OvlX.push (fe : EnvV) (c : CInfoH) : OvlX fe (fe.push c) := ⟨[c], rfl⟩

theorem OvlX.popOvlTo {fe fe' : EnvV} (h : OvlX fe fe') : fe'.popOvlTo fe.ovl.length = fe := by
  obtain ⟨cs, rfl⟩ := h
  cases fe
  simp only [EnvV.popOvlTo, List.length_append, Nat.add_sub_cancel, List.drop_left]

/-! ## The model's runs -/

section ModelRuns

variable {σ : Type}

theorem cb_am_bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

theorem cb_am_pure_ok {α : Type} {a b : α} {s s' : σ} (h : (Pure.pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem cb_am_bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α} (h : x s = .ok (a, s₁)) :
    (x >>= f) s = f a s₁ := by
  show (x s >>= fun p => f p.1 p.2) = _
  rw [h]; rfl

end ModelRuns

/-! ## Postconditions of successful runs -/

section Post

variable {σ : Type}

/-- Every successful run of `x` answers a value satisfying `P`. -/
def cbPost {α : Type} (x : AM σ α) (P : α → Prop) : Prop := ∀ s a s', x s = .ok (a, s') → P a

theorem cbPost_bind {α β : Type} {x : AM σ α} {f : α → AM σ β} {Q : α → Prop} {P : β → Prop}
    (hx : cbPost x Q) (hf : ∀ a, Q a → cbPost (f a) P) : cbPost (x >>= f) P := by
  intro s b s' h
  obtain ⟨a, s₁, h1, h2⟩ := cb_am_bind_ok h
  exact hf a (hx s a s₁ h1) s₁ b s' h2

theorem cbPost_any {α : Type} (x : AM σ α) : cbPost x (fun _ => True) := fun _ _ _ _ => trivial

theorem cbPost_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : cbPost (Pure.pure a : AM σ α) P := by
  intro s b s' hr
  obtain ⟨rfl, -⟩ := cb_am_pure_ok hr
  exact h

theorem cbPost_mono {α : Type} {x : AM σ α} {P Q : α → Prop} (h : cbPost x P) (hPQ : ∀ a, P a → Q a) :
    cbPost x Q := fun s a s' hr => hPQ a (h s a s' hr)

theorem cbPost_fail {α : Type} (e : CheckError) (P : α → Prop) : cbPost (fail e : AM σ α) P := by
  intro s a s' h
  have e' : (fail e : AM σ α) s = .error e.exit := rfl
  rw [e'] at h
  exact nomatch h

theorem cbPost_fail_bind {α β : Type} (e : CheckError) (f : α → AM σ β) (P : β → Prop) :
    cbPost (fail e >>= f) P :=
  cbPost_bind (cbPost_fail e (fun _ => False)) (fun _ h => h.elim)

end Post

/-! ## The pushes, counted -/

theorem consBlockRecsBareTemp_ovl (p : BlockShape) :
    ∀ (m : Nat) (out : List (CValH × TargetMajor × List Handle)) (fe : EnvV)
      (prevs : List (Handle × Option CInfoH)),
      ∃ cs : List CInfoH, (consBlockRecsBareTemp p m out fe prevs).1 = { fe with ovl := cs ++ fe.ovl } ∧
        (consBlockRecsBareTemp p m out fe prevs).2.length = cs.length + prevs.length
  | _, [], fe, prevs => ⟨[], by cases fe; rfl, by simp only [consBlockRecsBareTemp, List.length_nil, Nat.zero_add]⟩
  | m, (cv, _, _) :: rest, fe, prevs => by
    obtain ⟨cs, h1, h2⟩ := consBlockRecsBareTemp_ovl p (m + 1) rest
      (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false [])) (prevs ++ [(cv.name, none)])
    refine ⟨cs ++ [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []], ?_, ?_⟩
    · rw [consBlockRecsBareTemp, h1]
      simp only [EnvV.push, EnvV.pushOvl, List.append_assoc, List.singleton_append]
    · rw [consBlockRecsBareTemp, h2]
      simp only [List.length_append, List.length_singleton]
      omega

theorem classFeR_go_ovl (p : BlockShape) :
    ∀ (m : Nat) (xs : List (CValH × Nat)) (fe : EnvV) (prevs : List (Handle × Option CInfoH)),
      ∃ cs : List CInfoH, (classFeR.go p m xs fe prevs).1 = { fe with ovl := cs ++ fe.ovl } ∧
        (classFeR.go p m xs fe prevs).2.length = cs.length + prevs.length
  | _, [], fe, prevs => ⟨[], by cases fe; rfl, by simp only [classFeR.go, List.length_nil, Nat.zero_add]⟩
  | m, (cv, _) :: rest, fe, prevs => by
    obtain ⟨cs, h1, h2⟩ := classFeR_go_ovl p (m + 1) rest
      (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false [])) (prevs ++ [(cv.name, none)])
    refine ⟨cs ++ [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []], ?_, ?_⟩
    · rw [classFeR.go, h1]
      simp only [EnvV.push, EnvV.pushOvl, List.append_assoc, List.singleton_append]
    · rw [classFeR.go, h2]
      simp only [List.length_append, List.length_singleton]
      omega

/-- Pushes counted by `prevs`, then popped by the fold over `prevs` and the flags set: the environment before. -/
theorem pop_pushed {fe feR : EnvV} {cs : List CInfoH} {prevs : List (Handle × Option CInfoH)}
    (h1 : feR = { fe with ovl := cs ++ fe.ovl }) (h2 : prevs.length = cs.length + 0) (nl sl : Bool) :
    (prevs.foldr (fun (n, prev) acc => acc.popTemp n prev) feR).setFlags nl sl = fe := by
  rw [EnvV.foldr_popTemp, h1, h2]
  cases fe
  simp only [EnvV.setFlags, Nat.add_zero, List.drop_left]

theorem consSumCtors_ovl (nP : Nat) (T : Handle) :
    ∀ (cs : List (CValH × Nat)) (fe : EnvV), OvlX fe (consSumCtors nP T cs fe)
  | [], fe => OvlX.refl fe
  | c :: cs, fe => by
    rw [consSumCtors]
    exact (OvlX.push fe _).trans (consSumCtors_ovl nP T cs _)

theorem consBlockCtors_ovl (nP : Nat) :
    ∀ (gs : List (Handle × List (CValH × Nat))) (fe : EnvV), OvlX fe (consBlockCtors nP gs fe)
  | [], fe => OvlX.refl fe
  | (T, cl) :: gs, fe => by
    rw [consBlockCtors]
    exact (consSumCtors_ovl nP T cl fe).trans (consBlockCtors_ovl nP gs _)

section
variable {σ : Type} [IndCtx σ]

theorem consBlockInds_post (p₁ : BlockShape) (isRec : Bool) :
    ∀ (cvs : List CValH) (i : Nat) (fe : EnvV), cbPost (consBlockInds p₁ isRec cvs i fe : AM σ EnvV) (OvlX fe)
  | [], i, fe => by
    rw [consBlockInds]
    exact cbPost_pure (OvlX.refl fe)
  | cv :: rest, i, fe => by
    rw [consBlockInds]
    refine cbPost_bind (cbPost_any _) fun caps _ => ?_
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    exact cbPost_mono (consBlockInds_post p₁ isRec rest (i + 1) _) fun fe' h => (OvlX.push fe _).trans h

theorem checkBlockInds_post (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    cbPost (checkBlockInds mode fe p isRec : AM σ _) (fun r => OvlX fe r.1) := by
  unfold checkBlockInds
  split
  · exact cbPost_fail _ _
  · dsimp only
    refine cbPost_bind (cbPost_any _) ?_
    rintro ⟨cvTa₀, s₀⟩ -
    dsimp only
    refine cbPost_bind (cbPost_any _) fun cvs _ => ?_
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    refine cbPost_bind (cbPost_any _) fun p₁ _ => ?_
    refine cbPost_bind (consBlockInds_post _ _ _ _ _) fun fe₁ h => ?_
    exact cbPost_pure h

theorem checkBlockPass_post (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    cbPost (checkBlockPass mode fe p isRec : AM σ BlockPass) (fun q => OvlX fe q.env1) := by
  unfold checkBlockPass
  refine cbPost_bind (checkBlockInds_post mode fe p isRec) ?_
  rintro ⟨fe₁, p₁⟩ h
  dsimp only at h ⊢
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨ctx, holes⟩ -
  dsimp only
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨rd, ms⟩ -
  dsimp only
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨outs, pos⟩ -
  dsimp only
  refine cbPost_bind (cbPost_any _) fun seeds _ => ?_
  refine cbPost_bind (cbPost_any _) fun ns _ => ?_
  exact cbPost_pure h

theorem checkBlockPass_ovl {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {isRec : Bool}
    {s s' : σ} {q : BlockPass} (h : checkBlockPass mode fe p isRec s = .ok (q, s')) : OvlX fe q.env1 :=
  checkBlockPass_post mode fe p isRec s q s' h

theorem genRecCheck_post (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (nestedBit : Bool)
    (params : List Handle) (tbl : List NestCtorNf) (rd : ClassRead) (ms : List TargetMajor)
    (block : List CInfoH) :
    cbPost (genRecCheck mode fe p nestedBit params tbl rd ms block : AM σ _) (fun r => r.1 = fe) := by
  unfold genRecCheck
  dsimp only
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun cvRis _ => ?_
  split
  · exact cbPost_fail_bind _ _ _
  split
  focus
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    split
    rotate_left
    exact cbPost_fail_bind _ _ _
  all_goals
    refine cbPost_bind (cbPost_any _) fun ms2 _ => ?_
    refine cbPost_bind (cbPost_any _) fun ctors _ => ?_
    split
    rotate_left
    · exact cbPost_fail_bind _ _ _
    refine cbPost_bind (cbPost_any _) fun formerTysC _ => ?_
    refine cbPost_bind (cbPost_any _) fun elim _ => ?_
    refine cbPost_bind (cbPost_any _) fun opre _ => ?_
    cases opre with
    | none => exact cbPost_fail _ _
    | some pre =>
      dsimp only
      refine cbPost_bind (cbPost_any _) fun cvGs _ => ?_
      obtain ⟨cs, h1, h2⟩ := classFeR_go_ovl p 0 (cvGs.zip rd.recCls) fe []
      have h1' : (classFeR p cvGs rd.recCls fe).1 = { fe with ovl := cs ++ fe.ovl } := h1
      have h2' : (classFeR p cvGs rd.recCls fe).2.length = cs.length + ([] : List (Handle × Option CInfoH)).length := h2
      clear h1 h2
      generalize classFeR p cvGs rd.recCls fe = r at h1' h2'
      obtain ⟨feR, prevs⟩ := r
      dsimp only at h1' h2' ⊢
      refine cbPost_bind (cbPost_any _) fun _ _ => ?_
      refine cbPost_bind (cbPost_any _) fun _ _ => ?_
      refine cbPost_bind (cbPost_any _) fun out _ => ?_
      refine cbPost_bind (cbPost_any _) fun _ _ => ?_
      refine cbPost_bind (cbPost_any _) fun _ _ => ?_
      refine cbPost_pure ?_
      dsimp only
      exact pop_pushed h1' h2' _ _

theorem checkBlockTail_post (mode : ConLeche.CheckMode) (block : List CInfoH) (q : BlockPass)
    (Q : List ProjTableH) :
    cbPost (checkBlockTail mode block q Q : AM σ EnvV) (fun fe₃ => OvlX q.env1 fe₃) := by
  unfold checkBlockTail
  dsimp only
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  unfold checkBlockRec
  refine cbPost_bind (genRecCheck_post _ _ _ _ _ _ _ _ _) ?_
  rintro ⟨fe₂b, out⟩ h
  dsimp only at h ⊢
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  obtain ⟨cs, h1, h2⟩ := consBlockRecsBareTemp_ovl q.p 0 out fe₂b []
  generalize consBlockRecsBareTemp q.p 0 out fe₂b [] = r at h1 h2
  obtain ⟨feB, prevs⟩ := r
  dsimp only at h1 h2 ⊢
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_pure ?_
  rw [pop_pushed h1 h2, h]
  exact consBlockCtors_ovl _ _ _

theorem checkBlockTail_ovl {mode : ConLeche.CheckMode} {block : List CInfoH} {q : BlockPass}
    {Q : List ProjTableH} {s s' : σ} {fe₃ : EnvV} (h : checkBlockTail mode block q Q s = .ok (fe₃, s')) :
    OvlX q.env1 fe₃ :=
  checkBlockTail_post mode block q Q s fe₃ s' h

/-! ## The members' formers reduced: only the type of each `cvT` changes -/

inductive cbForall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : cbForall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → cbForall₂ R as bs → cbForall₂ R (a :: as) (b :: bs)

theorem reducedFormer_post (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH) (n : Nat) :
    cbPost (reducedFormer mode fe cv n : AM σ CValH) (fun cvR => ∃ ty, cvR = { cv with type := ty }) := by
  unfold reducedFormer
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨bs, s⟩ -
  dsimp only
  refine cbPost_bind (cbPost_any _) fun srt _ => ?_
  refine cbPost_bind (cbPost_any _) fun ty _ => ?_
  exact cbPost_pure ⟨ty, rfl⟩

theorem reduceMember_post (mode : ConLeche.CheckMode) (fe : EnvV) (ms : MemberShape) (nP : Nat) :
    cbPost (reduceMember mode fe ms nP : AM σ MemberShape)
      (fun m' => ∃ ty, m' = { ms with cvT := { ms.cvT with type := ty } }) := by
  unfold reduceMember
  refine cbPost_bind (cbPost_any _) fun hd _ => ?_
  split
  · refine cbPost_bind (cbPost_any _) fun ds _ => ?_
    split
    · exact cbPost_fail _ _
    · refine cbPost_bind (cbPost_any _) fun _ _ => ?_
      refine cbPost_bind (reducedFormer_post mode fe ms.cvT _) ?_
      rintro cvR ⟨ty, rfl⟩
      refine cbPost_bind (cbPost_any _) fun b _ => ?_
      dsimp only
      split
      · exact cbPost_pure ⟨ty, rfl⟩
      · exact cbPost_fail_bind _ _ _
  · exact cbPost_pure ⟨ms.cvT.type, rfl⟩

theorem reduceMembers_post (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) :
    ∀ ms : List MemberShape, cbPost (reduceMembers mode fe nP ms : AM σ (List MemberShape))
      (fun ms' => cbForall₂ (fun m m' => ∃ ty, m' = { m with cvT := { m.cvT with type := ty } }) ms ms')
  | [] => by
    rw [reduceMembers]
    exact cbPost_pure cbForall₂.nil
  | m :: rest => by
    rw [reduceMembers]
    refine cbPost_bind (cbPost_any _) fun _ _ => ?_
    refine cbPost_bind (reduceMember_post mode fe m nP) fun m' hm => ?_
    refine cbPost_bind (reduceMembers_post mode fe nP rest) fun rest' hr => ?_
    exact cbPost_pure (cbForall₂.cons hm hr)

theorem reduceMembers_shape {mode : ConLeche.CheckMode} {fe : EnvV} {nP : Nat} {ms ms' : List MemberShape}
    {s s' : σ} (h : reduceMembers mode fe nP ms s = .ok (ms', s')) :
    cbForall₂ (fun m m' => ∃ ty, m' = { m with cvT := { m.cvT with type := ty } }) ms ms' :=
  reduceMembers_post mode fe nP ms s ms' s' h

/-! ## `checkBlockQ`'s run -/

theorem checkBlockQ_run {mode : ConLeche.CheckMode} {fe : EnvV} {block : List CInfoH} {p : BlockShape}
    {s0 s1 s2 s3 s4 s5 s6 : σ} {bt bf : Handle} {ms : List MemberShape} {isRec : Bool} {q : BlockPass}
    {Q : List ProjTableH} {fe₃ : EnvV}
    (hc : nameNodup (p.allCtors.map (·.1.name)) = true) (hm : nameNodup p.memberNames = true)
    (hbt : (pinBoolTrue : AM σ Handle) s0 = .ok (bt, s0)) (hbf : (pinBoolFalse : AM σ Handle) s0 = .ok (bf, s0))
    (hnt : p.memberNames.contains bt = false) (hnf : p.memberNames.contains bf = false)
    (hr : reduceMembers mode fe p.nP p.members s0 = .ok (ms, s1))
    (hi : blockIsRec p s1 = .ok (isRec, s2))
    (hp : checkBlockPass mode fe { p with members := ms } isRec s2 = .ok (q, s3))
    (ht : blockTables p p.projMembers s3 = .ok (some Q, s4))
    (hl : checkBlockTail mode block q Q s4 = .ok (fe₃, s5))
    (hb : (bumpLGenN (if fe.ovl.length < fe₃.ovl.length then 1 else 0) : AM σ Unit) s5
      = .ok ((), s6)) :
    checkBlockQ mode fe block p s0 = .ok (Q, s6) := by
  unfold checkBlockQ
  try dsimp only
  rw [hc, hm, ite_eq_right (by decide)]
  rw [cb_am_bind_run hbt]
  try dsimp only
  rw [cb_am_bind_run hbf]
  try dsimp only
  rw [hnt, hnf, ite_eq_right (by decide)]
  rw [cb_am_bind_run hr]
  try dsimp only
  rw [cb_am_bind_run (x := flushCaches) rfl]
  try dsimp only
  rw [cb_am_bind_run hi]
  try dsimp only
  rw [cb_am_bind_run hp]
  try dsimp only
  rw [cb_am_bind_run ht]
  try dsimp only
  rw [cb_am_bind_run (x := unwrapOr (some Q) _) rfl]
  try dsimp only
  rw [cb_am_bind_run hl]
  try dsimp only
  rw [cb_am_bind_run hb]
  rfl

end

/-! ## Liveness kept when the store grows -/

theorem CVLiveN.ext {st st' : Store} {cv : CValH} (hx : st.Ext st') (h : G2.CVLiveN st cv) : G2.CVLiveN st' cv :=
  ⟨h.1.ext hx, Leaf.LiveNm.ext hx h.2.1, fun n hn => Leaf.LiveNm.ext hx (h.2.2 n hn)⟩

theorem ShapeLive.ext {st st' : Store} {p : BlockShape} (hx : st.Ext st') (h : G2.ShapeLive st p) :
    G2.ShapeLive st' p :=
  ⟨fun ms hms => ⟨CVLiveN.ext hx (h.1 ms hms).1, (h.1 ms hms).2.1.ext hx,
      fun c hc => CVLiveN.ext hx ((h.1 ms hms).2.2 c hc)⟩,
    Leaf.LiveL.ext hx h.2.1, fun n hn => Leaf.LiveNm.ext hx (h.2.2 n hn)⟩

end ConLecheX86.Prove.F11.Drv.CheckBlock
