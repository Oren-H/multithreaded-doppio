import ConLecheX86.Prove.F9.PinsC.PinsV
import ConLecheX86.Prove.F9.PinsC.CrGlue
import ConLecheX86.Prove.F9.PinsC.BiSlots
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.Whole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Model.Arms ConLecheX86.Prove.F9.Arms

namespace ConLecheX86.Prove.F9.PinsC.DmCertCheck

/-! ## The hypotheses -/

/-- **The core's store laws** (the concrete core: `rfl`). -/
structure CoreLaws (C : CoreI) : Prop where
  ws : ∀ s : C.CS, C.withStore s (C.store s) = s
  sw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st

/-- **A call that changes only the core's state keeps the layout's view**. -/
def FvLift [XHost] (A : ArmsI) : Prop :=
  ∀ (σ : DS A.C) (g : A.G) (c : A.C.CS) (g' : A.G), A.Grows σ g { σ with core := c } g' →
    A.fv { σ with core := c } g' = A.fv σ g

def MkQ (T : Tables) : Prop :=
  ∀ (x : QX T) (f a h : Handle) (st' : Store) (img' : StoreImg), QRep x → x.st.mkApp f a = some (h, st') →
    StoreImgOK st' img' → Grow x.img img' → Fresh0 x.img img' h 2 → T.ok st' img' x.tv →
    QRep { x with st := st', img := img' } ∧ MakeStep x { x with st := st', img := img' }

/-- **Around `st_mk_fvar`**: the other tables `T` hold T_GEN (`GenCells` and a rest `Rt`, the views and access facts
`st_mk_fvar` asks), and after the maker's post an image `tv'` of the other tables, with T_GEN's new image and the same
rest, stands for the new state; the change is a store step. -/
def MkFQ [XHost] (T : Tables) : Prop :=
  ∀ x : QX T, QRep x → ∃ (g : GenImg) (Rt : SepProp),
    T.cells x.S x.tv = (GenCells x.S g ∗ Rt) ∧ GenOK x.st g ∧ PayloadOK x.st x.img.ws ∧
    (T.acc x.S x.tv → GenAcc g) ∧
    ∀ (i ty h : Nat) (st' : Store) (img' : StoreImg) (g' : GenImg),
      x.st.mkFVar i ty = some (h, st') → StoreImgOK st' img' → GenOK st' g' → PayloadOK st' img'.ws →
      Grow x.img img' → g'.base = g.base → g'.lg = g.lg → Fresh0 x.img img' h 2 →
      ∃ tv' : T.Img, T.cells x.S tv' = (GenCells x.S g' ∗ Rt) ∧
        QRep { x with st := st', img := img', tv := tv' } ∧ MakeStep x { x with st := st', img := img', tv := tv' }

/-! ## The guard: `dmCertGuardM` is `divModCertGuardH` -/

section Guard

variable {T : Tables} {env : Env}

theorem crAllM_glue (x : QX T) (C : CoreI) {s : C.CS} (hs : C.store s = x.st) (hwf : x.st.WF)
    (henv : EnvOKV x.st x.V env) (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK env x.st) :
    ∀ (hs' : List Handle) {b : Bool}, crAllM x hs' = some b →
      NatPins.allResolveH C x.V (litN x, litS x) hs' s = .ok (b, s)
  | [], b, hb => by
    simp only [crAllM, Option.some.injEq] at hb
    subst hb; rfl
  | h :: rest, b, hb => by
    unfold crAllM at hb
    unfold NatPins.allResolveH
    have hg := crM_glue x C hs hwf henv hR h
    cases hc : crM x h with
    | none => rw [hc] at hb; cases hb
    | some c =>
      rw [hc] at hb hg
      rw [wm_bind_ok hg]
      cases c with
      | false =>
        simp only [Option.some.injEq] at hb
        subst hb; rfl
      | true =>
        simp only at hb
        simp only [↓reduceIte]
        exact crAllM_glue x C hs hwf henv hR rest hb

/-- **`dm_cert_guard`'s model is NatPins' guard** on a state whose store is the cells' store, at the cells' view with
the flags `(litN x, litS x)`, the state unchanged. -/
theorem dmCertGuard_glue (x : QX T) (C : CoreI) {s : C.CS} (hs : C.store s = x.st) (hwf : x.st.WF)
    (henv : EnvOKV x.st x.V env) (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK env x.st) (a : DCArgs) {b : Bool}
    (hb : dmCertGuardM x a = some b) :
    NatPins.divModCertGuardH C x.V (litN x, litS x) (dcHyps a) a.eq.toNat a.sp s = .ok (b, s) := by
  unfold dmCertGuardM at hb
  unfold NatPins.divModCertGuardH
  have hg := termGuardH_glue x C hs hwf henv hR a.sp
  cases ht : termGuardM x a.sp with
  | none => rw [ht] at hb; cases hb
  | some c =>
    rw [ht] at hb hg
    rw [wm_bind_ok hg]
    cases c with
    | false =>
      simp only [Option.some.injEq] at hb
      subst hb; rfl
    | true =>
      simp only at hb
      simp only [↓reduceIte]
      cases ha : crAllM x (dcHyps a) with
      | none => rw [ha] at hb; cases hb
      | some c =>
        rw [ha] at hb
        rw [wm_bind_ok (crAllM_glue x C hs hwf henv hR (dcHyps a) ha)]
        cases c with
        | false =>
          simp only [Option.some.injEq] at hb
          subst hb; rfl
        | true =>
          simp only at hb
          simp only [↓reduceIte]
          rw [crM_glue x C hs hwf henv hR a.eq.toNat, hb]

end Guard

/-! ## `certAppliedH` on the machine's chain of store steps -/

section Applied

variable {C : CoreI}

theorem liftStore_ok {α : Type} {f : Store → Option (α × Store)} {c : C.CS} {a : α} {st' : Store}
    (h : f (C.store c) = some (a, st')) : C.liftStore f c = .ok (a, C.withStore c st') := by
  simp only [CoreI.liftStore, h]

/-- The intern of `const Nat []` at a handle that decodes to it: a hit, the state unchanged. -/
theorem natTy_hit (hL : CoreLaws C) {c : C.CS} {n : Handle} (hwf : (C.store c).WF)
    (hd : (C.store c).decodeE n = some (.const natName [])) :
    NatPins.exprH C (.const natName []) c = .ok (n, c) := by
  unfold NatPins.exprH
  rw [liftStore_ok (internExprT_hit hwf hd), hL.ws]

/-- The hypotheses' part of `certAppliedH`, after `base` (its `match`). -/
def hypsPart (C : CoreI) (base : Handle) : List Handle → WM C.CS Handle
  | [h1] => do
    let v2 ← C.liftStore (fun st => st.mkFVar 2 h1)
    C.liftStore (fun st => st.mkApp base v2)
  | [h1, h2] => do
    let v2 ← C.liftStore (fun st => st.mkFVar 2 h1)
    let a₁ ← C.liftStore (fun st => st.mkApp base v2)
    let v3 ← C.liftStore (fun st => st.mkFVar 3 h2)
    C.liftStore (fun st => st.mkApp a₁ v3)
  | _ => pure base

/-- **`certAppliedH`** up to `base` on the machine's steps: the BI_NAT hit, `x`, `y`, `b1`, `base`; then the
hypotheses' part on the state of the four makes. -/
theorem certApplied_run (hL : CoreLaws C) {sp : Handle} {hyps : List Handle} {c0 : C.CS} {n : Handle}
    (hwf : (C.store c0).WF) (hd : (C.store c0).decodeE n = some (.const natName []))
    {fx fy b1 base : Handle} {st1 st2 st3 st4 : Store}
    (h1 : (C.store c0).mkFVar 0 n = some (fx, st1)) (h2 : st1.mkFVar 1 n = some (fy, st2))
    (h3 : st2.mkApp sp fx = some (b1, st3)) (h4 : st3.mkApp b1 fy = some (base, st4)) :
    NatPins.certAppliedH C sp hyps c0 =
      hypsPart C base hyps (C.withStore (C.withStore (C.withStore (C.withStore c0 st1) st2) st3) st4) := by
  unfold NatPins.certAppliedH
  rw [wm_bind_ok (natTy_hit hL hwf hd), wm_bind_ok (liftStore_ok h1),
    wm_bind_ok (liftStore_ok (by rw [hL.sw]; exact h2)),
    wm_bind_ok (liftStore_ok (by rw [hL.sw]; exact h3)),
    wm_bind_ok (liftStore_ok (by rw [hL.sw]; exact h4))]
  rcases hyps with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, t⟩⟩⟩ <;> rfl

/-- The part of no hypothesis. -/
theorem applied_nil {base : Handle} {c : C.CS} : hypsPart C base [] c = .ok (base, c) := rfl

/-- The part of one hypothesis. -/
theorem applied_one (hL : CoreLaws C) {base h1 v2 ap : Handle} {c : C.CS} {st5 st6 : Store}
    (h5 : (C.store c).mkFVar 2 h1 = some (v2, st5)) (h6 : st5.mkApp base v2 = some (ap, st6)) :
    hypsPart C base [h1] c = .ok (ap, C.withStore (C.withStore c st5) st6) := by
  simp only [hypsPart]
  rw [wm_bind_ok (liftStore_ok h5), liftStore_ok (by rw [hL.sw]; exact h6)]

/-- The part of two hypotheses. -/
theorem applied_two (hL : CoreLaws C) {base h1 h2 v2 a1 v3 ap : Handle} {c : C.CS} {st5 st6 st7 st8 : Store}
    (h5 : (C.store c).mkFVar 2 h1 = some (v2, st5)) (h6 : st5.mkApp base v2 = some (a1, st6))
    (h7 : st6.mkFVar 3 h2 = some (v3, st7)) (h8 : st7.mkApp a1 v3 = some (ap, st8)) :
    hypsPart C base [h1, h2] c =
      .ok (ap, C.withStore (C.withStore (C.withStore (C.withStore c st5) st6) st7) st8) := by
  simp only [hypsPart]
  rw [wm_bind_ok (liftStore_ok h5), wm_bind_ok (liftStore_ok (by rw [hL.sw]; exact h6)),
    wm_bind_ok (liftStore_ok (by rw [hL.sw]; exact h7)), liftStore_ok (by rw [hL.sw]; exact h8)]

end Applied

/-! ## The whole model -/

section Whole

variable [XHost] (A : ArmsI)

def AppOK (x : AArgs A DCArgs) (σ : DS A.C) (ap : Handle) : Prop :=
  NatPins.divModCertGuardH A.C (fvx A x) (flOf A x) (dcHyps x.a) x.a.eq.toNat x.a.sp x.σ.core =
      .ok (true, x.σ.core) ∧
    NatPins.certAppliedH A.C x.a.sp (dcHyps x.a) x.σ.core = .ok (ap, σ.core) ∧ σ = { x.σ with core := σ.core }

def BaseOK (x : AArgs A DCArgs) (σ : DS A.C) (base : Handle) : Prop :=
  NatPins.divModCertGuardH A.C (fvx A x) (flOf A x) (dcHyps x.a) x.a.eq.toNat x.a.sp x.σ.core =
      .ok (true, x.σ.core) ∧
    NatPins.certAppliedH A.C x.a.sp (dcHyps x.a) x.σ.core = hypsPart A.C base (dcHyps x.a) σ.core ∧
    σ = { x.σ with core := σ.core }

theorem appOK_of_base {x : AArgs A DCArgs} {σ : DS A.C} {base ap : Handle} {c : A.C.CS} (h : BaseOK A x σ base)
    (hp : hypsPart A.C base (dcHyps x.a) σ.core = .ok (ap, c)) : AppOK A x { σ with core := c } ap := by
  obtain ⟨hg, ha, hσ⟩ := h
  refine ⟨hg, ha.trans hp, ?_⟩
  rw [hσ]

/-- **`dm_cert_guard`'s answer is the model's guard** at the call's view (a split's ghost `x0` of the call's state). -/
theorem guard_view {T : Tables} (hP : PinsCI A T) {x : AArgs A DCArgs} {x0 : QX T} (hst : x0.st = stO A x.σ)
    (hV : x0.V = A.fv x.σ x.g) (hrep : QRep x0) (hv : VHeld A x.S x.B x.σ x.g) {b : Bool}
    (hb : dmCertGuardM x0 x.a = some b) :
    NatPins.divModCertGuardH A.C (fvx A x) (flOf A x) (dcHyps x.a) x.a.eq.toNat x.a.sp x.σ.core =
      .ok (b, x.σ.core) := by
  have hR : x0.V.ovl = [] → ConLecheX86.Link.ResOK x0.env x0.st := by
    intro h
    rw [hst]
    rw [hV] at h
    exact hP.res x.S x.B x.σ x.g hv x0.env (by rw [← hst, ← hV]; exact hrep.okv) h
  have h := dmCertGuard_glue x0 A.C (s := x.σ.core) hst.symm hrep.img.wf hrep.okv hR x.a hb
  simp only [litN, litS, hst, hV] at h
  exact h

/-- **The model when the guard passes**: `infer` and `defeq` at depth 4 after `certAppliedH`. -/
theorem dmCertCheckM_true {x : AArgs A DCArgs} {σ : DS A.C} {ap tp : Handle} {c2 c3 : A.C.CS} {b : Bool}
    (h : AppOK A x σ ap) (hi : A.C.infer (fvx A x) 4 ap σ.core = .ok (tp, c2))
    (hd : A.C.defeq (fvx A x) 4 tp x.a.eq.toNat c2 = .ok (b, c3)) :
    dmCertCheckM A x = .ok (b, { x.σ with core := c3 }) := by
  obtain ⟨hg, ha, -⟩ := h
  unfold dmCertCheckM liftC
  rw [wm_bind_ok hg]
  simp only [↓reduceIte]
  rw [wm_bind_ok ha, wm_bind_ok hi, hd]

/-- **The model when the guard fails**: `false`, the state unchanged. -/
theorem dmCertCheckM_false {x : AArgs A DCArgs}
    (hg : NatPins.divModCertGuardH A.C (fvx A x) (flOf A x) (dcHyps x.a) x.a.eq.toNat x.a.sp x.σ.core =
      .ok (false, x.σ.core)) :
    dmCertCheckM A x = .ok (false, x.σ) := by
  unfold dmCertCheckM liftC
  rw [wm_bind_ok hg]
  rfl

end Whole

end ConLecheX86.Prove.F9.PinsC.DmCertCheck
