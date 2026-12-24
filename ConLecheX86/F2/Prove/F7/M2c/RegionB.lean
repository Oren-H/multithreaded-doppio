import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.F2.Prove.F7.M2c.Cuts
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.M2c.RegionB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The model's reads as runs (the state unchanged) -/

section Runs

variable {σ : RState}

theorem readS_ok {α : Type} {f : Store → Option α} {a : α} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  simp [Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem view_ok {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) : Red.view h σ = .ok (v, σ) :=
  readS_ok (f := fun st => st.viewE? h) hv

theorem appFn_ok {h a : Handle} (ha : Red.appFnS σ.store h = some a) : Red.appFn h σ = .ok (a, σ) :=
  readS_ok (f := fun st => Red.appFnS st h) ha

theorem appArgs_ok {h : Handle} {as : List Handle} (ha : Red.appArgsAccS σ.store h [] = some as) :
    Red.appArgs h σ = .ok (as, σ) :=
  readS_ok (f := fun st => Red.appArgsAccS st h []) ha

theorem lsLen_ok {h : Handle} {us : List Handle} (hv : σ.store.viewLs? h = some us) :
    Red.lsLen h σ = .ok (us.length, σ) :=
  readS_ok (f := fun st => st.lsLen? h) (by simp [Store.lsLen?, hv])

theorem lsView_ok {h : Handle} {us : List Handle} (hv : σ.store.viewLs? h = some us) :
    Red.lsView h σ = .ok (us, σ) :=
  readS_ok (f := fun st => st.viewLs? h) hv

end Runs

/-! ## The spine: `appArgs` and `spine_len`'s count -/

theorem appArgsAccS_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h)
    (acc : List Handle) : Red.appArgsAccS st h acc = Red.appArgsAccS st f (a :: acc) := by
  rw [Red.appArgsAccS, hv]; simp only [hf, ite_true]

theorem appArgsAccS_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) (acc : List Handle) : Red.appArgsAccS st h acc = some acc := by
  rw [Red.appArgsAccS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

theorem numArgsS_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h)
    (n : Nat) : Red.numArgsS st h n = Red.numArgsS st f (n + 1) := by
  rw [Red.numArgsS, hv]; simp only [hf, ite_true]

theorem numArgsS_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) (n : Nat) : Red.numArgsS st h n = some n := by
  rw [Red.numArgsS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

/-- The arguments of a spine and its count are read by the same walk: `appArgsAccS` succeeds exactly where
`numArgsS` does, with the count of the arguments it pushes. -/
theorem appArgs_len (st : Store) : ∀ (h : Handle) (acc : List Handle),
    (Red.appArgsAccS st h acc).map List.length = Red.numArgsS st h acc.length := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc
    cases hv : st.viewE? h with
    | none =>
      rw [Red.appArgsAccS, Red.numArgsS, hv]; rfl
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hf : f < h
        · rw [appArgsAccS_app hv hf, numArgsS_app hv hf,
            ih f hf (a :: acc)]
          rfl
        · rw [Red.appArgsAccS, Red.numArgsS, hv]; simp [hf]
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [appArgsAccS_other hv hna,
          numArgsS_other hv hna]
        rfl

/-- `spine_len`'s count `k` is the number of the model's arguments. -/
theorem appArgs_of_numArgs {st : Store} {h : Handle} {k : Nat} (hk : Red.numArgsS st h 0 = some k) :
    ∃ margs, Red.appArgsAccS st h [] = some margs ∧ margs.length = k := by
  have e := appArgs_len st h []
  rw [show ([] : List Handle).length = 0 from rfl, hk] at e
  cases ha : Red.appArgsAccS st h [] with
  | none => rw [ha] at e; cases e
  | some margs =>
    rw [ha] at e
    exact ⟨margs, rfl, Option.some.inj e⟩

/-! ## The head node and its level list (lemma L6) -/

/-- A constant node `const n us`: units `h + 2`, `h + 3` read as one word are `pack n us`,
both below `2^32`, and `us` is a level-list node. -/
theorem viewE_const {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h n us : Handle}
    (hv : st.viewE? h = some (.const n us)) :
    u64At img.us (h + 2) = pack n us ∧ n < 2 ^ 32 ∧ us < 2 ^ 32 ∧ ∃ l, st.viewLs? us = some l := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  dsimp only at hd
  have hn : (st.decodeN n).isSome := by
    cases h1 : st.decodeN n <;> cases h2 : st.decodeLs us <;> simp_all [opt2]
  have hl : (st.decodeLs us).isSome := by
    cases h1 : st.decodeN n <;> cases h2 : st.decodeLs us <;> simp_all [opt2]
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨hs, hvs, -, -⟩ := ConLecheX86.Link.decodeLs_inv hL
  have hus : us < 2 ^ 32 := (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewLs hvs)).2
  have hh : h < 2 ^ 32 := (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewE hv)).2
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  have hnlt : n < h := by
    have hE : st.decodeE h = some (.const N L) := by
      rw [ConLecheX86.Link.decodeE_of_view hok.wf hv]; dsimp only; rw [hN, hL]; rfl
    obtain ⟨nh, ush, hv', hlt, -, -, -⟩ := ConLecheX86.Link.decodeE_const_inv hE
    rw [hv] at hv'
    cases hv'
    exact hlt
  refine ⟨?_, Nat.lt_trans hnlt hh, hus, hs, hvs⟩
  obtain ⟨ent, he, hnode⟩ := viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hnode] at hf
  exact hf

/-- **Lemma L6.** Units `us + 2`, `us + 3` of a level-list node are its count (`lsLen`),
below `2^32`. -/
theorem viewLs_count {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Handle} {l : List Handle}
    (hv : st.viewLs? us = some l) :
    u64At img.us (us + 2) = BitVec.ofNat 64 l.length ∧ l.length < 2 ^ 32 := by
  obtain ⟨ent, he, hnode⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewLs hv)
  have hf := (hok.arena.node us ent he).2
  rw [hnode] at hf
  have hfit := hok.wf.fits us ent he
  rw [hnode] at hfit
  exact ⟨hf.1, by simpa [Node.fits] using hfit⟩

/-- A live expression node whose tag byte is `E_CONST` (4) is a constant node. -/
theorem const_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (ht : BitVec.setWidth 8 (img.us.getD h 0#32) = 4#8) :
    ∃ n us, v = .const n us := by
  have h8 : (BitVec.setWidth 8 (img.us.getD h 0#32)).toNat = tagOf (.e v) := viewE_tag8 hok hv
  rw [ht] at h8
  cases v <;> simp [tagOf] at h8 ⊢

/-- A live expression node whose tag byte is not `E_CONST` is no constant node. -/
theorem not_const_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (ht : (BitVec.setWidth 8 (img.us.getD h 0#32) == 4#8) = false) :
    ∀ n us, v ≠ .const n us := by
  have h8 : (BitVec.setWidth 8 (img.us.getD h 0#32)).toNat = tagOf (.e v) := viewE_tag8 hok hv
  intro n us he
  subst he
  simp only [tagOf] at h8
  have : BitVec.setWidth 8 (img.us.getD h 0#32) = 4#8 := BitVec.eq_of_toNat_eq (by rw [h8]; rfl)
  rw [this] at ht
  exact absurd ht (by decide)

/-! ## The environment's lookups are fixed by the view (a knot call keeps them) -/

/-! ## The words of a constant record and of a projection table -/

/-- The count word of a CREC's level-parameter list (`[base + 8 [C+12]]`): the number of its level parameters. -/
theorem crec_lps_count {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c) :
    fld (ws.getD (fld (ws.getD (o + 1) 0) 32 32) 0) 0 32 = c.cv.lps.length := by
  have h := hc.2.2.1.2.1
  unfold u32At at h
  simpa using h

theorem table_fields {ws : List (BitVec 64)} {p : Nat} {c : CInfoH} {t : ProjTableH} (ht : tableAt ws p c = t) :
    fld (ws.getD p 0) 0 32 = t.ctor ∧ fld (ws.getD p 0) 32 32 = t.numFields ∧
      fld (ws.getD (p + 1) 0) 0 32 = t.numParams := by
  subst ht
  exact ⟨rfl, rfl, rfl⟩

section Tails

open_if_ns ConLecheX86.F2.Prove.F7.M2c

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {major : Handle}

/-- The spine of the major's whnf as the text reads it (`spine_len` and the head node), at the store `st`. -/
structure Spine (st : Store) (tm hd : Handle) (v : NodeE) (margs : List Handle) : Prop where
  fn : Red.appFnS st tm = some hd
  view : st.viewE? hd = some v
  args : Red.appArgsAccS st tm [] = some margs

/-- The K tail: the head is no constant node. -/
theorem kTail_notConst {rlc : Handle} {cvj : CValH} {cnP : Nat} {T : Handle} {σ σ₂ : RState} {tm hd : Handle}
    {v : NodeE} {margs : List Handle} {t0 : Handle} {σ₁ : RState} (h1 : asks (k.inferIO d major) σ = .ok (t0, σ₁)) (h2 : k.whnf d t0 σ₁ = .ok (tm, σ₂)) (hs : Spine σ₂.store tm hd v margs)
    (hnc : ∀ n us, v ≠ .const n us) :
    kTail fe eager k d major rlc cvj cnP T σ = (pure (.stuck major) : RM MajorViewH) σ₂ := by
  unfold kTail
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (appFn_ok hs.fn), RM.bind_ok (view_ok hs.view)]
  cases v <;> first | rfl | exact absurd rfl (hnc _ _)

/-- The K tail at a constant head `T' ust`: a test fails (the family, the level count, the parameters). -/
theorem kTail_stuck {rlc : Handle} {cvj : CValH} {cnP : Nat} {T : Handle} {σ σ₂ : RState} {tm hd : Handle}
    {T' ust : Handle} {us margs : List Handle} {t0 : Handle} {σ₁ : RState} (h1 : asks (k.inferIO d major) σ = .ok (t0, σ₁)) (h2 : k.whnf d t0 σ₁ = .ok (tm, σ₂))
    (hs : Spine σ₂.store tm hd (.const T' ust) margs) (hus : σ₂.store.viewLs? ust = some us)
    (hno : ¬ (T' = T ∧ cvj.lps.length = us.length ∧ cnP ≤ margs.length)) :
    kTail fe eager k d major rlc cvj cnP T σ = (pure (.stuck major) : RM MajorViewH) σ₂ := by
  unfold kTail
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (appFn_ok hs.fn), RM.bind_ok (view_ok hs.view)]
  dsimp only
  rw [RM.bind_ok (lsLen_ok hus)]
  by_cases hc1 : (T' == T) = true ∧ cvj.lps.length = us.length
  · rw [if_pos hc1, RM.bind_ok (appArgs_ok hs.args)]
    have hc2 : ¬ cnP ≤ margs.length := fun h => hno ⟨beq_iff_eq.mp hc1.1, hc1.2, h⟩
    rw [if_neg hc2]
  · rw [if_neg hc1]

theorem kTail_buf {rlc : Handle} {cvj : CValH} {cnP : Nat} {T : Handle} {σ σ₂ : RState} {tm hd : Handle}
    {ust : Handle} {us margs : List Handle} {t0 : Handle} {σ₁ : RState} (h1 : asks (k.inferIO d major) σ = .ok (t0, σ₁)) (h2 : k.whnf d t0 σ₁ = .ok (tm, σ₂))
    (hs : Spine σ₂.store tm hd (.const T ust) margs) (hus : σ₂.store.viewLs? ust = some us)
    (hl : cvj.lps.length = us.length) (hp : cnP ≤ margs.length) :
    kTail fe eager k d major rlc cvj cnP T σ = bufRest fe eager k d major 0 0 rlc T ust margs cnP tm σ₂ := by
  unfold kTail
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (appFn_ok hs.fn), RM.bind_ok (view_ok hs.view)]
  dsimp only
  rw [RM.bind_ok (lsLen_ok hus)]
  rw [if_pos ⟨beq_self_eq_true T, hl⟩, RM.bind_ok (appArgs_ok hs.args), if_pos hp]
  rfl

/-- The η tail: the head is no constant node. -/
theorem etaTail_notConst {T : Handle} {cvT : CValH} {tbl : ProjTableH} {σ σ₂ : RState}
    {tm hd : Handle} {v : NodeE} {margs : List Handle} {t0 : Handle} {σ₁ : RState} (h1 : asks (k.inferIO d major) σ = .ok (t0, σ₁)) (h2 : k.whnf d t0 σ₁ = .ok (tm, σ₂))
    (hs : Spine σ₂.store tm hd v margs) (hnc : ∀ n us, v ≠ .const n us) :
    etaTail fe k d major T cvT tbl σ = (pure (.stuck major) : RM MajorViewH) σ₂ := by
  unfold etaTail
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (appFn_ok hs.fn), RM.bind_ok (view_ok hs.view)]
  cases v <;> first | rfl | exact absurd rfl (hnc _ _)

/-- The η tail at a constant head `T' ust`: a test fails (the family, the parameters, the level count). -/
theorem etaTail_stuck {T : Handle} {cvT : CValH} {tbl : ProjTableH} {σ σ₂ : RState}
    {tm hd T' ust : Handle} {us margs : List Handle} {t0 : Handle} {σ₁ : RState} (h1 : asks (k.inferIO d major) σ = .ok (t0, σ₁)) (h2 : k.whnf d t0 σ₁ = .ok (tm, σ₂))
    (hs : Spine σ₂.store tm hd (.const T' ust) margs) (hus : σ₂.store.viewLs? ust = some us)
    (hno : ¬ (T' = T ∧ margs.length = tbl.numParams ∧ us.length = cvT.lps.length)) :
    etaTail fe k d major T cvT tbl σ = (pure (.stuck major) : RM MajorViewH) σ₂ := by
  unfold etaTail
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (appFn_ok hs.fn), RM.bind_ok (view_ok hs.view)]
  dsimp only
  rw [RM.bind_ok (appArgs_ok hs.args), RM.bind_ok (lsView_ok hus)]
  have hc1 : ¬ ((T' == T) = true ∧ margs.length = tbl.numParams ∧ us.length = cvT.lps.length) :=
    fun h => hno ⟨beq_iff_eq.mp h.1, h.2⟩
  rw [if_neg hc1]

theorem etaTail_buf {T : Handle} {cvT : CValH} {tbl : ProjTableH} {σ σ₂ : RState}
    {tm hd ust : Handle} {us margs : List Handle} {rlc : Handle} {cnP : Nat} {t0 : Handle} {σ₁ : RState}
    (h1 : asks (k.inferIO d major) σ = .ok (t0, σ₁)) (h2 : k.whnf d t0 σ₁ = .ok (tm, σ₂))
    (hs : Spine σ₂.store tm hd (.const T ust) margs) (hus : σ₂.store.viewLs? ust = some us)
    (hp : margs.length = tbl.numParams) (hl : us.length = cvT.lps.length) (hc : tbl.ctor = rlc) :
    etaTail fe k d major T cvT tbl σ = bufRest fe eager k d major 1 tbl.numFields rlc T ust margs cnP tm σ₂ := by
  unfold etaTail
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok (appFn_ok hs.fn), RM.bind_ok (view_ok hs.view)]
  dsimp only
  rw [RM.bind_ok (appArgs_ok hs.args), RM.bind_ok (lsView_ok hus)]
  rw [if_pos ⟨beq_self_eq_true T, hp, hl⟩]
  subst hc; rfl

end Tails

/-! ## The helpers of the stepped region (`xenterB_at`, the stuck tails in any mode, `Com.step`) -/

open Lean Meta Elab Tactic in
open X86WP.Loop.Tac in
/-- `xenterB_at hk "label" hm`: `xenter` after the cut's memory fact was destructured. -/
elab "xenterB_at " hk:term:max lab:str hm:ident : tactic => withMainContext do
  let hkE ← Term.elabTerm hk none
  let bs ← blocksOf hkE
  let l ← normLabel (mkStrLit lab.getString)
  let some j := bs.byLabel[l]? |
    throwError "xenterB_at: no block of the function starts with the label {lab.getString}"
  let bl := bs.arr[j]!
  let hb ← Term.exprToSyntax bl.hb
  let he ← Term.exprToSyntax bl.hend
  let g ← getMainGoal
  let g ← g.withContext do
    let some d := (← getLCtx).findFromUserName? hm.getId | throwError "xenterB_at: no hypothesis {hm.getId}"
    let ctx ← X86WP.Tac.mkNormCtx
    let (ty', p?) ← X86WP.Tac.normExpr ctx (← instantiateMVars d.type)
    match ← applySimpResultToLocalDecl g d.fvarId { expr := ty', proof? := p? } (mayCloseGoal := false) with
    | some (_, g') => return g'
    | none => return g
  replaceMainGoal [g]
  withMainContext do
    evalTactic (← `(tactic| show X86WP.Runs (Kraken.Labels.label! $lab) _ _))
    evalTactic (← `(tactic|
      refine X86WP.Loop.region_enter_at $hb (X86WP.Loop.label_head $hb rfl) $he $hm ?_))

theorem endB_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

section Help

open_if_ns ConLecheX86.F2.Prove.F7.M2c

theorem ix0B {r : BitVec 64} {w : Nat} (hr : r.toNat = w) (hw : w < 2 ^ 32) : (r * 8#64).toNat / 8 = w := by
  rw [BitVec.toNat_mul, hr]; simp only [BitVec.toNat_ofNat]; lia

/-- A level-list node spans four units. -/
theorem viewLs_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Handle} {l : List Handle}
    (hv : st.viewLs? us = some l) : (us : Nat) + 4 ≤ img.us.length := by
  have hnd : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnd
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at h1
  have hu : 4 ≤ (Node.ls l).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false]
    lia
  simp only [Handle] at h1 ⊢
  lia

/-- A unit that holds `a < 2^32`, zero-extended into a 64-bit register. -/
theorem zx_unitB {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD j 0#32) = BitVec.ofNat 64 a :=
  BitVec.eq_of_toNat_eq (by rw [unit_val hf ha, BitVec.toNat_ofNat]; lia)

/-- `movl 8(%r15,%rdx,4), %ecx` at a constant node `rdx = h`: unit `h + 2`, its name. -/
theorem const_nameU {us : List (BitVec 32)} {r : BitVec 64} {h n m : Nat} (hr : r.toNat = h)
    (hp : u64At us (h + 2) = pack n m) (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD (r.toNat + 2) 0#32) = BitVec.ofNat 64 n := by
  rw [hr]; exact zx_unitB (u64At_pack hp hn hm).1 hn

/-- `movl 12(%r15,%rdx,4), %ecx` at a constant node `rdx = h`: unit `h + 3`, its level list. -/
theorem const_lpsU {us : List (BitVec 32)} {r : BitVec 64} {h n m : Nat} (hr : r.toNat = h)
    (hp : u64At us (h + 2) = pack n m) (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD (r.toNat + 3) 0#32) = BitVec.ofNat 64 m := by
  rw [hr]; exact zx_unitB (u64At_pack hp hn hm).2 hm

theorem const_lpsU_toNat {us : List (BitVec 32)} {r : BitVec 64} {h n m : Nat} (hr : r.toNat = h)
    (hp : u64At us (h + 2) = pack n m) (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 3) 0#32)).toNat = m := by
  rw [const_lpsU hr hp hn hm, BitVec.toNat_ofNat]; lia

/-- `movl 8(%r15,%rcx,4), %r8d` at a level-list node `rcx = j`: unit `j + 2`, its count. -/
theorem count_U {us : List (BitVec 32)} {j c : Nat} (hc : u64At us (j + 2) = BitVec.ofNat 64 c)
    (hl : c < 2 ^ 32) : (BitVec.setWidth 64 (us.getD (j + 2) 0#32)).toNat = c := by
  have h1 := ConLecheX86.Prove.Store.u64At_low us (j + 2)
  rw [hc, BitVec.toNat_ofNat] at h1
  rw [BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl, ← h1]
  lia

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {major : Handle}

/-- `tailAt` by its mode. -/
theorem tailAt_cases {mode : Nat} {rlc : Handle} {cvj : CValH} {cnP : Nat} {T : Handle} {cvT : CValH}
    {tb? : Option ProjTableH} (P : RM MajorViewH → Prop) (hm : mode ≤ 1)
    (htb : mode = 1 → ∃ tbl, tb? = some tbl)
    (h0 : mode = 0 → P (kTail fe eager k d major rlc cvj cnP T))
    (h1 : ∀ tbl, mode = 1 → tb? = some tbl → P (etaTail fe k d major T cvT tbl)) :
    P (tailAt fe eager k d major mode rlc cvj cnP T cvT tb?) := by
  rcases mode with _ | _ | m
  · exact h0 rfl
  · cases tb? with
    | none => obtain ⟨tbl, h⟩ := htb rfl; cases h
    | some tbl => exact h1 tbl rfl rfl
  · lia

/-- The word index of `8(%rcx)` for `rcx = EB + 8p`, as the stepper leaves it. -/
theorem ixT1 {p : Nat} (h : 8 * p + 8 < 2 ^ 64) :
    (BitVec.ofNat 64 (8 * p) + 8#64).toNat / 8 = p + 1 := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia

/-- The high half of the table's word `p` (`movl 4(%rcx)`, `rcx = EB + 8p`): its field count. -/
theorem tbl_w0hi {ws : List (BitVec 64)} {p : Nat} (h : 8 * p < 2 ^ 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (((BitVec.ofNat 64 (8 * p)).toNat + 4) / 8) 0#64 >>>
      (8 * (((BitVec.ofNat 64 (8 * p)).toNat + 4) % 8))))).toNat = fld (ws.getD p 0) 32 32 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    show (8 * p + 4) / 8 = p by lia, show 8 * ((8 * p + 4) % 8) = 32 by lia]
  exact ConLecheX86.Prove.Env.TblWord.sw_hi _

theorem tailAt_eta_stuck {rlc : Handle} {cvj : CValH} {cnP : Nat} {T : Handle} {cvT : CValH}
    {tbl : ProjTableH} {σ σ₂ : RState} {tm hd T' ust : Handle} {us margs : List Handle} {t0 : Handle}
    {σ₁ : RState} (h1 : asks (k.inferIO d major) σ = .ok (t0, σ₁)) (h2 : k.whnf d t0 σ₁ = .ok (tm, σ₂))
    (hs : Spine σ₂.store tm hd (.const T' ust) margs) (hus : σ₂.store.viewLs? ust = some us)
    (hno : ¬ (T' = T ∧ margs.length = tbl.numParams ∧ us.length = cvT.lps.length)) :
    tailAt fe eager k d major 1 rlc cvj cnP T cvT (some tbl) σ = (pure (.stuck major) : RM MajorViewH) σ₂ :=
  etaTail_stuck h1 h2 hs hus hno

theorem tailAt_eta_buf {rlc : Handle} {cvj : CValH} {cnP : Nat} {T : Handle} {cvT : CValH}
    {tbl : ProjTableH} {σ σ₂ : RState} {tm hd ust : Handle} {us margs : List Handle}
    {t0 : Handle} {σ₁ : RState} (h1 : asks (k.inferIO d major) σ = .ok (t0, σ₁))
    (h2 : k.whnf d t0 σ₁ = .ok (tm, σ₂)) (hs : Spine σ₂.store tm hd (.const T ust) margs)
    (hus : σ₂.store.viewLs? ust = some us) (hp : margs.length = tbl.numParams)
    (hl : us.length = cvT.lps.length) (hc : tbl.ctor = rlc) :
    tailAt fe eager k d major 1 rlc cvj cnP T cvT (some tbl) σ =
      bufRest fe eager k d major 1 tbl.numFields rlc T ust margs cnP tm σ₂ :=
  etaTail_buf h1 h2 hs hus hp hl hc

theorem tailAt_notConst {mode : Nat} {rlc : Handle} {cvj : CValH} {cnP : Nat} {T : Handle} {cvT : CValH}
    {tb? : Option ProjTableH} {σ σ₂ : RState} {tm hd : Handle} {v : NodeE}
    {margs : List Handle} {t0 : Handle} {σ₁ : RState} (hm : mode ≤ 1) (htb : mode = 1 → ∃ tbl, tb? = some tbl)
    (h1 : asks (k.inferIO d major) σ = .ok (t0, σ₁)) (h2 : k.whnf d t0 σ₁ = .ok (tm, σ₂))
    (hs : Spine σ₂.store tm hd v margs) (hnc : ∀ n us, v ≠ .const n us) :
    tailAt fe eager k d major mode rlc cvj cnP T cvT tb? σ = (pure (.stuck major) : RM MajorViewH) σ₂ :=
  tailAt_cases (fun r => r σ = (pure (.stuck major) : RM MajorViewH) σ₂) hm htb
    (fun _ => kTail_notConst h1 h2 hs hnc) (fun _ _ _ => etaTail_notConst h1 h2 hs hnc)

theorem tailAt_neT {mode : Nat} {rlc : Handle} {cvj : CValH} {cnP : Nat} {T : Handle} {cvT : CValH}
    {tb? : Option ProjTableH} {σ σ₂ : RState} {tm hd T' ust : Handle} {us margs : List Handle}
    {t0 : Handle} {σ₁ : RState} (hm : mode ≤ 1) (htb : mode = 1 → ∃ tbl, tb? = some tbl)
    (h1 : asks (k.inferIO d major) σ = .ok (t0, σ₁)) (h2 : k.whnf d t0 σ₁ = .ok (tm, σ₂))
    (hs : Spine σ₂.store tm hd (.const T' ust) margs) (hus : σ₂.store.viewLs? ust = some us) (hne : T' ≠ T) :
    tailAt fe eager k d major mode rlc cvj cnP T cvT tb? σ = (pure (.stuck major) : RM MajorViewH) σ₂ :=
  tailAt_cases (fun r => r σ = (pure (.stuck major) : RM MajorViewH) σ₂) hm htb
    (fun _ => kTail_stuck h1 h2 hs hus (fun h => hne h.1)) (fun _ _ _ => etaTail_stuck h1 h2 hs hus (fun h => hne h.1))

end Help

section HelpC

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

local notation "VW" => ConLecheX86.F2.Prove.F7.KView.withEnv W

open_if_ns ConLecheX86.F2.Prove.F7.M2c

/-- `Com` from a cut's state to a later state of its region. -/
theorem Com.step {n : Nat} {y : KArgs VW MTA} {t : MachineData} {σ σ' : RState} {x x' : KImg VW} {φ φ' : Nat}
    {rest rest' : RM MajorViewH} {s s' : MachineData} (h : Com W K n y t σ x φ rest s)
    (hr : rest σ = rest' σ') (hrep : KRep VW y.fe x' σ') (hg : KGeom VW x x') (he : σ.store.Ext σ'.store)
    (hφ : φ' ≤ φ) (he_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ'.store x.img x'.img) (hbp : s'.regs.rbp = s.regs.rbp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hk : Kept t s') :
    Com W K n y t σ' x' φ' rest' s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, b1, b2, b3, -, -, c1, -, c3, c4, c5, c6⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, by rw [hbp]; exact b1, by rw [h14]; exact b2,
    by rw [h15]; exact b3, hdf, hk, c1.trans hr, hrep, c3.trans hg, c4.trans he, Nat.le_trans hφ c5,
    ConLecheX86.F2.Prove.F7.KPadsKept.trans c4 he c6 he_pk⟩

/-- A give-up of a callee is `major_to_ctor`'s (`rmC.out_end_of` through `rmCX.outcome_eq`). -/
theorem mtc_end_of {n : Nat} {y : KArgs VW MTA} {R : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ R) :
    (majorToCtorC W K n).Outcome 0 y R ra t ⟨st, pc⟩ := by
  rw [majorToCtorC, ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]; exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ h h14 h15 hk hm

end HelpC

theorem crec_caseB [XHost] {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {C b : BitVec 64}
    (hr : EnvRep st fe img e) (hacc : EnvAcc e) (h : CRecAt e c C b) :
    ∃ ws lim o, ((b = e.eb ∧ ws = e.ews ∧ lim = e.et) ∨ (b = e.rb ∧ ws = e.rws ∧ lim = e.rt)) ∧
      C = b + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧ RdOK b (8 * ws.length) ∧
      0 < b.toNat ∧ b.toNat + 8 * ws.length ≤ 2 ^ 64 := by
  obtain ⟨o, ⟨hC, hb, hc⟩ | ⟨hC, hb, hc⟩⟩ := h
  · refine ⟨e.ews, e.et, o, Or.inl ⟨hb, rfl, rfl⟩, hb ▸ hC, hc, hr.et_le, ?_, ?_, ?_⟩
    · rw [hb]; exact RdOK.of_wr hacc.1
    · rw [hb]; exact hr.eb_geom.1
    · rw [hb]; exact hr.eb_geom.2
  · refine ⟨e.rws, e.rt, o, Or.inr ⟨hb, rfl, rfl⟩, hb ▸ hC, hc, hr.rt_le, ?_, ?_, ?_⟩
    · rw [hb]; exact RdOK.of_wr hacc.2.2.2
    · rw [hb]; exact hr.rb_geom.1
    · rw [hb]; exact Nat.le_of_lt hr.rb_geom.2

theorem tab_readB [XHost] {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {t : ProjTableH}
    {tw rdx rcx : BitVec 64} (hr : EnvRep st fe img e) (hacc : EnvAcc e) (h : TableAt e t tw rdx rcx) :
    ∃ p, tw = e.eb + BitVec.ofNat 64 (8 * p) ∧ 0 < p ∧ p + 2 ≤ e.ews.length ∧ RdOK e.eb (8 * e.ews.length) ∧
      0 < e.eb.toNat ∧ e.eb.toNat + 8 * e.ews.length ≤ 2 ^ 64 ∧ fld (e.ews.getD p 0) 0 32 = t.ctor ∧
      fld (e.ews.getD p 0) 32 32 = t.numFields ∧ fld (e.ews.getD (p + 1) 0) 0 32 = t.numParams := by
  obtain ⟨o, p, c, -, -, htw, -, -, -, -, hp0, hpw, htab⟩ := h
  have het := hr.et_le
  unfold tableWords at hpw
  exact ⟨p, htw, hp0, by lia, RdOK.of_wr hacc.1, hr.eb_geom.1, hr.eb_geom.2, table_fields htab⟩

theorem crec_w1hi {ws : List (BitVec 64)} {o : Nat} (h : 8 * o < 2 ^ 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (((BitVec.ofNat 64 (8 * o)).toNat + 12) / 8) 0#64 >>>
      (8 * (((BitVec.ofNat 64 (8 * o)).toNat + 12) % 8))))).toNat = fld (ws.getD (o + 1) 0) 32 32 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    show (8 * o + 12) / 8 = o + 1 by lia, show 8 * ((8 * o + 12) % 8) = 32 by lia]
  exact ConLecheX86.Prove.Env.TblWord.sw_hi _

theorem ult_trueB {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simpa [BitVec.ult] using h

theorem ult_falseB {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp [BitVec.ult] at h; lia

theorem ne_of_beqB {a b : BitVec 64} (h : (a == b) = false) : a ≠ b := by
  intro e; subst e; simp at h

theorem mode_of {mode j : Nat} (hm : mode ≤ 1) (hj : j ≤ 1) (h : BitVec.ofNat 64 mode = BitVec.ofNat 64 j) :
    mode = j := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  lia

theorem numArgs_le (st : Store) : ∀ (h n k : Nat), Red.numArgsS st h n = some k → k ≤ n + h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n k hk
    rw [Red.numArgsS] at hk
    split at hk
    · split at hk
      · next f a hv hf =>
        have h3 := ih f hf _ _ hk
        simp only [handle_eq] at h3 hf ⊢
        lia
      · cases hk
    · cases hk; lia
    · cases hk

set_option hygiene false in
macro "mem_stuck_j" : tactic => `(tactic| (
  refine ⟨{ l with
    w64 := BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)
    w112 := BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rdx.toBitVec.toNat + 3) 0#32)
    w120 := s3.regs.rax.toBitVec }, hla.2.2.1, ?_⟩
  simp only [MemF, Fr, Saved, LocCells, KCells, StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
  dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
  simp only [EnvCells]
  rw [← hbp, hB, hlr.1, hC, hlr.2.1, ← hb, ← hws]
  rw [hspb] at hm
  xsep hm))

end ConLecheX86.F2.Prove.F7.M2c.RegionB
