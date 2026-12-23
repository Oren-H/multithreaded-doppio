import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P4MajorsModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P4

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## What every ok run answers -/

/-! ## The reads keep the state -/

section Reads

variable (T : TierI)

theorem tagOf_inv {σ σ' : RState} {h : Handle} {tg : ETag} (e : @tagOf RState T.I h σ = .ok (tg, σ')) :
    σ' = σ ∧ (tg = .app → ∃ f a, σ.store.viewE? h = some (.app f a)) := by
  cases hv : σ.store.viewE? h with
  | none =>
    simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.pure, Except.bind] at e
    cases e
  | some w =>
    cases w <;>
    simp only [tagOf, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at e <;>
    obtain ⟨rfl, rfl⟩ := e <;> simp

theorem viewApp_inv {σ σ' : RState} {h : Handle} {o : Option (Handle × Handle)}
    (e : @viewApp RState T.I h σ = .ok (o, σ')) :
    σ' = σ ∧ ∀ f a, o = some (f, a) → σ.store.viewE? h = some (.app f a) := by
  cases hv : σ.store.viewE? h with
  | none =>
    simp only [viewApp, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e; simp
  | some w =>
    cases w <;>
    simp only [viewApp, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at e <;>
    obtain ⟨rfl, rfl⟩ := e <;> simp

theorem viewConst_inv {σ σ' : RState} {h : Handle} {o : Option (Handle × Handle)}
    (e : @viewConst RState T.I h σ = .ok (o, σ')) :
    σ' = σ ∧ ∀ n us, o = some (n, us) → σ.store.viewE? h = some (.const n us) := by
  cases hv : σ.store.viewE? h with
  | none =>
    simp only [viewConst, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e; simp
  | some w =>
    cases w <;>
    simp only [viewConst, getStore, T.store_eq, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at e <;>
    obtain ⟨rfl, rfl⟩ := e <;> simp

theorem getAppFn_inv {σ : RState} : ∀ (fuel : Nat) {h r : Handle} {σ' : RState},
    @getAppFn RState T.I fuel h σ = .ok (r, σ') → σ' = σ
  | 0, _, _, _, e => by cases e
  | fuel + 1, h, r, σ', e => by
    rw [@getAppFn.eq_2 RState T.I] at e
    cases ht : @tagOf RState T.I h σ with
    | error err => rw [RM.bind_err ht] at e; cases e
    | ok p =>
      obtain ⟨tg, σ1⟩ := p
      obtain ⟨hσ1, -⟩ := tagOf_inv T ht
      rw [RM.bind_ok ht, hσ1] at e
      split at e
      · cases hva : @viewApp RState T.I h σ with
        | error err => rw [RM.bind_err hva] at e; cases e
        | ok q =>
          obtain ⟨o, σ2⟩ := q
          obtain ⟨hσ2, -⟩ := viewApp_inv T hva
          rw [RM.bind_ok hva, hσ2] at e
          split at e
          · cases e
          · exact getAppFn_inv fuel e
      · have e' := Except.ok.inj e
        simp only [Prod.mk.injEq] at e'
        exact e'.2.symm

theorem getAppArgs_inv {σ : RState} (hwf : σ.store.WF) : ∀ (fuel : Nat) {h : Handle} {as : List Handle}
    {σ' : RState}, @getAppArgs RState T.I fuel h σ = .ok (as, σ') → σ' = σ ∧ ∀ a ∈ as, LiveE σ.store a
  | 0, _, _, _, e => by cases e
  | fuel + 1, h, as, σ', e => by
    rw [@getAppArgs.eq_2 RState T.I] at e
    cases ht : @tagOf RState T.I h σ with
    | error err => rw [RM.bind_err ht] at e; cases e
    | ok p =>
      obtain ⟨tg, σ1⟩ := p
      obtain ⟨hσ1, -⟩ := tagOf_inv T ht
      rw [RM.bind_ok ht, hσ1] at e
      split at e
      · cases hva : @viewApp RState T.I h σ with
        | error err => rw [RM.bind_err hva] at e; cases e
        | ok q =>
          obtain ⟨o, σ2⟩ := q
          obtain ⟨hσ2, hvo⟩ := viewApp_inv T hva
          rw [RM.bind_ok hva, hσ2] at e
          split at e
          · cases e
          · rename_i f a
            have hv := hvo f a rfl
            obtain ⟨-, ha, -, -⟩ := echild2 hwf hv (Or.inl rfl)
            cases hr : @getAppArgs RState T.I fuel f σ with
            | error err => rw [RM.bind_err hr] at e; cases e
            | ok q =>
              obtain ⟨as', σ3⟩ := q
              obtain ⟨hσ3, hl⟩ := getAppArgs_inv hwf fuel hr
              rw [RM.bind_ok hr, hσ3] at e
              have e' := Except.ok.inj e
              simp only [Prod.mk.injEq] at e'
              obtain ⟨rfl, rfl⟩ := e'
              refine ⟨rfl, fun x hx => ?_⟩
              rcases List.mem_append.1 hx with hx | hx
              · exact hl x hx
              · rw [List.mem_singleton.1 hx]; exact ha
      · have e' := Except.ok.inj e
        simp only [Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        exact ⟨rfl, fun x hx => by cases hx⟩

end Reads

/-! ## Runs from one state -/

/-! ## The outside major -/

section Outside

variable (T : TierI)

/-- **An outside major, read off the model**: every ok run of `targetMajorOf` from a well-formed store whose answer
is no member has a constant node `M.ind.{M.lvls}` and the live parameters `M.ds` (`M.nPc` of them) in the entry
store. -/
theorem tmo_outside {σ : RState} (hwf : σ.store.WF) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (pfvs fvs : List Handle) (mty : Handle) :
    ConLecheX86.Prove.F11.G4.P4.PostS (@targetMajorOfF2 RState T.I mode fe p pfvs fvs mty) σ (fun M => M.member = none → ConLecheX86.Prove.F11.G4.P4.OutsideOK σ.store M) := by
  unfold targetMajorOfF2
  refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun args σ1 hA => ?_
  obtain ⟨hσ1, hl⟩ := getAppArgs_inv T hwf _ hA
  subst σ1
  refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun hd σ2 hF => ?_
  have hσ2 := getAppFn_inv T _ hF
  subst σ2
  refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun tg σ3 ht => ?_
  obtain ⟨hσ3, -⟩ := tagOf_inv T ht
  subst σ3
  split
  · refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun o σ4 hvc => ?_
    obtain ⟨hσ4, hvo⟩ := viewConst_inv T hvc
    subst σ4
    split
    · exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'
    · rename_i I us
      have hv := hvo I us rfl
      split
      · refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun _ _ _ => ?_
        refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun _ _ _ => ?_
        dsimp only
        split
        · exact ConLecheX86.Prove.F11.G4.P4.PostS.pure' (fun hm => by cases hm)
        · exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'
      · refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun _ _ _ => ?_
        split
        · exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'
        · refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun _ _ _ => ?_
          split
          · exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'
          · rename_i nPc ctors _
            dsimp only
            split
            · exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'
            · rename_i hlen
              repeat (first
                | exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'
                | exact ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun _ _ h => by cases h
                | exact ConLecheX86.Prove.F11.G4.P4.PostS.pure' (fun _ => ⟨⟨hd, hv⟩, fun d hd' => hl d (List.mem_of_mem_take hd'),
                    by simpa using hlen⟩)
                | refine ConLecheX86.Prove.F11.G4.P4.PostS.bind' fun _ _ _ => ?_
                | ((try dsimp only); split))
  · exact ConLecheX86.Prove.F11.G4.P4.PostS.fail'

end Outside

/-! ## The rest of a run (`Cont`) and `classMajors` one step at a time -/

section Majors

variable (T : TierI) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (params : List Handle)

/-- The rest of one key after its major `m`: the pins, the other keys. -/
noncomputable def KRest (ks : List ClassKey) (m : TargetMajor) : AM RState (List TargetMajor) := do
  @targetMajorPinsF2 RState T.I mode fe p.nP m
  let ms ← @classMajorsF2 RState T.I mode fe p params ks
  pure (m :: ms)

/-- The rest of one key after its opened type `mty`. -/
noncomputable def AfterMty (ks : List ClassKey) (mty : Handle) : AM RState (List TargetMajor) := do
  let m ← @targetMajorOfF2 RState T.I mode fe p params params mty
  KRest T mode fe p params ks m

/-- **The key loop's model fact** after the majors `msd` (one per key done): every ok run of the model on the rest of
the keys from `σi` is the end of a run of the whole model from `σ0`. -/
noncomputable def MjDone (keys : List ClassKey) (σ0 : RState) (msd : List TargetMajor) (σi : RState) : Prop :=
  ConLecheX86.Prove.F11.G4.P4.Cont (@classMajorsF2 RState T.I mode fe p params (keys.drop msd.length)) σi
    (fun v σ' => @classMajorsF2 RState T.I mode fe p params keys σ0 = .ok (msd ++ v, σ'))

theorem MjDone.zero (keys : List ClassKey) (σ0 : RState) : MjDone T mode fe p params keys σ0 [] σ0 :=
  fun v σ' e => by simpa using e

theorem MjDone.last {keys : List ClassKey} {σ0 σn : RState} {msd : List TargetMajor}
    (h : MjDone T mode fe p params keys σ0 msd σn) (hl : msd.length = keys.length) :
    @classMajorsF2 RState T.I mode fe p params keys σ0 = .ok (msd, σn) := by
  have := h [] σn (by rw [hl, List.drop_length]; rfl)
  simpa using this

/-- The goal of key `i`'s steps. -/
noncomputable def MjGoal (keys : List ClassKey) (σ0 : RState) (msd : List TargetMajor) : List TargetMajor → RState → Prop :=
  fun v σ' => @classMajorsF2 RState T.I mode fe p params keys σ0 = .ok (msd ++ v, σ')

/-- **A key's first step**: the constant `ind.{lvls}` interned; the rest is the spine of the ds, then the major. -/
theorem MjDone.const {keys : List ClassKey} {σ0 σi σ1 : RState} {msd : List TargetMajor} {hd : Handle}
    (h : MjDone T mode fe p params keys σ0 msd σi) (hi : msd.length < keys.length)
    (hc : @internEF2 RState T.I (.const (keys[msd.length]).ind (keys[msd.length]).lvls) σi = .ok (hd, σ1)) :
    ConLecheX86.Prove.F11.G4.P4.Cont (@mkAppNF2 RState T.I hd ((keys[msd.length]).ds.drop 0) >>=
        AfterMty T mode fe p params (keys.drop (msd.length + 1))) σ1 (MjGoal T mode fe p params keys σ0 msd) := by
  have e : keys.drop msd.length = keys[msd.length] :: keys.drop (msd.length + 1) := List.drop_eq_getElem_cons hi
  unfold MjDone at h
  rw [e] at h
  have h2 := ConLecheX86.Prove.F11.G4.P4.Cont.step h hc
  intro v σ' e2
  refine h2 v σ' ?_
  simp only [List.drop_zero] at e2
  exact e2

/-- **An application step** of the spine: `acc ds[j]` interned. -/
theorem mkAppN_step {β : Type} {ds : List Handle} {j : Nat} {acc g : Handle} {σ σ1 : RState}
    {F : Handle → AM RState β} {G : β → RState → Prop}
    (h : ConLecheX86.Prove.F11.G4.P4.Cont (@mkAppNF2 RState T.I acc (ds.drop j) >>= F) σ G) (hj : j < ds.length)
    (ha : @internEF2 RState T.I (.app acc ds[j]) σ = .ok (g, σ1)) :
    ConLecheX86.Prove.F11.G4.P4.Cont (@mkAppNF2 RState T.I g (ds.drop (j + 1)) >>= F) σ1 G := by
  rw [List.drop_eq_getElem_cons hj] at h
  have h' : ConLecheX86.Prove.F11.G4.P4.Cont ((@internEF2 RState T.I (.app acc ds[j]) >>= fun g => @mkAppNF2 RState T.I g (ds.drop (j + 1))) >>= F)
      σ G := h
  rw [bind_assoc] at h'
  exact ConLecheX86.Prove.F11.G4.P4.Cont.step (f := fun g => @mkAppNF2 RState T.I g (ds.drop (j + 1)) >>= F) h' ha

/-- The spine's end: the opened type is the last application. -/
theorem mkAppN_end {β : Type} {ds : List Handle} {acc : Handle} {σ : RState} {F : Handle → AM RState β}
    {G : β → RState → Prop} (h : ConLecheX86.Prove.F11.G4.P4.Cont (@mkAppNF2 RState T.I acc (ds.drop ds.length) >>= F) σ G) :
    ConLecheX86.Prove.F11.G4.P4.Cont (F acc) σ G := by
  rw [List.drop_length] at h
  intro v σ' e
  exact h v σ' ((RM.bind_ok (m := @mkAppNF2 RState T.I acc []) (f := F) rfl).trans e)

/-- **The major's step**: `targetMajorOf` ran. -/
theorem AfterMty.step {ks : List ClassKey} {mty : Handle} {σ σ1 : RState} {m : TargetMajor}
    {G : List TargetMajor → RState → Prop} (h : ConLecheX86.Prove.F11.G4.P4.Cont (AfterMty T mode fe p params ks mty) σ G)
    (hm : @targetMajorOfF2 RState T.I mode fe p params params mty σ = .ok (m, σ1)) :
    ConLecheX86.Prove.F11.G4.P4.Cont (KRest T mode fe p params ks m) σ1 G :=
  ConLecheX86.Prove.F11.G4.P4.Cont.step h hm

/-- The rest of a key after its pins. -/
noncomputable def NextKey (ks : List ClassKey) (m : TargetMajor) : AM RState (List TargetMajor) := do
  let ms ← @classMajorsF2 RState T.I mode fe p params ks
  pure (m :: ms)

/-- At a member major the pins are nothing. -/
theorem KRest.member {ks : List ClassKey} {m : TargetMajor} {t : Nat} {σ : RState}
    {G : List TargetMajor → RState → Prop} (h : ConLecheX86.Prove.F11.G4.P4.Cont (KRest T mode fe p params ks m) σ G)
    (hm : m.member = some t) : ConLecheX86.Prove.F11.G4.P4.Cont (NextKey T mode fe p params ks m) σ G := by
  intro v σ' e
  refine h v σ' ?_
  unfold KRest
  have : @targetMajorPinsF2 RState T.I mode fe p.nP m = pure () := by
    unfold targetMajorPinsF2; rw [hm]
  rw [this]
  exact (RM.bind_ok (show (pure () : AM RState Unit) σ = .ok ((), σ) from rfl)).trans e

/-- The pins of an outside major from its parameter `j` on, then the family check. -/
noncomputable def PinsFrom (m : TargetMajor) (j : Nat) : AM RState Unit := do
  @targetPinTys RState T.I mode fe p.nP (m.ds.drop j)
  @familyKeyCheckF2 RState T.I mode fe p.nP m.ind m.lvls m.ds

/-- At an outside major the pins start at parameter 0. -/
theorem KRest.outside {ks : List ClassKey} {m : TargetMajor} {σ : RState}
    {G : List TargetMajor → RState → Prop} (h : ConLecheX86.Prove.F11.G4.P4.Cont (KRest T mode fe p params ks m) σ G)
    (hm : m.member = none) :
    ConLecheX86.Prove.F11.G4.P4.Cont (PinsFrom T mode fe p m 0 >>= fun _ => NextKey T mode fe p params ks m) σ G := by
  intro v σ' e
  refine h v σ' ?_
  unfold KRest
  have : @targetMajorPinsF2 RState T.I mode fe p.nP m = PinsFrom T mode fe p m 0 := by
    unfold targetMajorPinsF2 PinsFrom; rw [hm, List.drop_zero]
  rw [this]
  exact e

/-- **A pin step**: parameter `j`'s type inferred at the rule prefix (`inferTypeCore` at depth `nP`). -/
theorem PinsFrom.step {β : Type} {m : TargetMajor} {j : Nat} {σ σ1 : RState} {r : Handle}
    {F : Unit → AM RState β} {G : β → RState → Prop}
    (h : ConLecheX86.Prove.F11.G4.P4.Cont (PinsFrom T mode fe p m j >>= F) σ G) (hj : j < m.ds.length)
    (hi : @inferTypeCore RState T.I mode fe checkFuel p.nP m.ds[j] σ = .ok (r, σ1)) :
    ConLecheX86.Prove.F11.G4.P4.Cont (PinsFrom T mode fe p m (j + 1) >>= F) σ1 G := by
  unfold PinsFrom at h ⊢
  rw [List.drop_eq_getElem_cons hj] at h
  have h' : ConLecheX86.Prove.F11.G4.P4.Cont (((@inferTypeCore RState T.I mode fe checkFuel p.nP m.ds[j] >>= fun _ =>
      @targetPinTys RState T.I mode fe p.nP (m.ds.drop (j + 1))) >>= fun _ =>
        @familyKeyCheckF2 RState T.I mode fe p.nP m.ind m.lvls m.ds) >>= F) σ G := h
  simp only [bind_assoc] at h'
  have h2 := ConLecheX86.Prove.F11.G4.P4.Cont.step h' hi
  intro v σ' e
  refine h2 v σ' ?_
  simpa only [bind_assoc] using e

/-- **The family check** at the end of the pins, as the text's one-name `familyKeyChecks` call. -/
theorem PinsFrom.fkc {β : Type} {m : TargetMajor} {σ σ1 : RState} {F : Unit → AM RState β}
    {G : β → RState → Prop} (h : ConLecheX86.Prove.F11.G4.P4.Cont (PinsFrom T mode fe p m m.ds.length >>= F) σ G)
    (hf : @familyKeyChecksF2 RState T.I mode fe p.nP m.lvls m.ds [m.ind] σ = .ok ((), σ1)) :
    ConLecheX86.Prove.F11.G4.P4.Cont (F ()) σ1 G := by
  unfold PinsFrom at h
  rw [List.drop_length] at h
  have hk : @familyKeyCheckF2 RState T.I mode fe p.nP m.ind m.lvls m.ds σ = .ok ((), σ1) := by
    have hf' : (@familyKeyCheckF2 RState T.I mode fe p.nP m.ind m.lvls m.ds >>= fun _ => (pure () : AM RState Unit)) σ =
        .ok ((), σ1) := hf
    cases hc : @familyKeyCheckF2 RState T.I mode fe p.nP m.ind m.lvls m.ds σ with
    | error err => rw [RM.bind_err hc] at hf'; cases hf'
    | ok q =>
      obtain ⟨u, σ2⟩ := q
      rw [RM.bind_ok hc] at hf'
      have e3 : (((), σ2) : Unit × RState) = ((), σ1) := Except.ok.inj hf'
      cases u
      injection e3 with _ e4
      first | done | (subst e4; rfl) | exact e4 ▸ rfl
  intro v σ' e
  refine h v σ' ?_
  have h3 : (((pure () : AM RState Unit) >>= fun _ =>
      @familyKeyCheckF2 RState T.I mode fe p.nP m.ind m.lvls m.ds) >>= F) σ = .ok (v, σ') := by
    rw [bind_assoc, RM.bind_ok (m := (pure () : AM RState Unit)) rfl, RM.bind_ok hk]; exact e
  exact h3

/-- **The next key**: the major `m` appended to the done ones. -/
theorem NextKey.done {keys : List ClassKey} {σ0 σ : RState} {msd : List TargetMajor} {m : TargetMajor}
    (h : ConLecheX86.Prove.F11.G4.P4.Cont (NextKey T mode fe p params (keys.drop (msd.length + 1)) m) σ (MjGoal T mode fe p params keys σ0 msd)) :
    MjDone T mode fe p params keys σ0 (msd ++ [m]) σ := by
  intro v σ' e
  have := h (m :: v) σ' (by
    unfold NextKey
    exact (RM.bind_ok (by simpa using e)).trans rfl)
  simpa [MjGoal] using this

end Majors

end ConLecheX86.F2.Prove.F11.G4.P4
