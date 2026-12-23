import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.PinsC16.F9.PinsC.DmCertCheckModel
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.F9.PinsC.CrGlue
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinModel
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck
open_if_ns ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck

def MkQ (T : Tables2) : Prop :=
  ∀ (x : QX T) (f a h : Handle) (st' : Store) (img' : StoreImg2), QRep x → x.st.mkApp2 f a = some (h, st') →
    StoreImgOK2 st' img' → Grow2 x.img img' → T.ok st' img' x.tv →
    QRep { x with st := st', img := img' } ∧ MakeStep x { x with st := st', img := img' }

/-- **Around `st_mk_fvar`**: the other tables `T` hold T_GEN (`GenCells` and a rest `Rt`, the views and access facts
`st_mk_fvar` asks), and after the maker's post an image `tv'` of the other tables, with T_GEN's new image and the same
rest, stands for the new state; the change is a store step. -/
def MkFQ [XHost] (T : Tables2) : Prop :=
  ∀ x : QX T, QRep x → ∃ (g : GenImg) (Rt : SepProp),
    T.cells x.S x.tv = (GenCells x.S g ∗ Rt) ∧ GenOKx x.st g ∧ PayloadOK2 x.st x.img.us ∧
    (T.acc x.S x.tv → GenAcc g) ∧
    ∀ (i ty h : Nat) (st' : Store) (img' : StoreImg2) (g' : GenImg),
      x.st.mkFVar2 i ty = some (h, st') → StoreImgOK2 st' img' → GenOKx st' g' → PayloadOK2 st' img'.us →
      Grow2 x.img img' → g'.base = g.base → g'.lg = g.lg → Fresh02 x.img img' h 2 →
      Pad02 x.img img' h →
      ∃ tv' : T.Img, T.cells x.S tv' = (GenCells x.S g' ∗ Rt) ∧
        QRep { x with st := st', img := img', tv := tv' } ∧ MakeStep x { x with st := st', img := img', tv := tv' }

/-! ## The guard: `dmCertGuardM` is `divModCertGuardH` -/

section Guard

variable {T : Tables2} {env : Env}

theorem crAllM_glue (x : QX T) (C : CoreI) {s : C.CS} (hs : C.store s = x.st) (hwf : x.st.WF2)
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
theorem dmCertGuard_glue (x : QX T) (C : CoreI) {s : C.CS} (hs : C.store s = x.st) (hwf : x.st.WF2)
    (henv : EnvOKV x.st x.V env) (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK env x.st)
    (a : ConLecheX86.Prove.F9.PinsC.DCArgs) {b : Bool} (hb : dmCertGuardM x a = some b) :
    NatPins.divModCertGuardH C x.V (litN x, litS x) (ConLecheX86.Prove.F9.PinsC.dcHyps a) a.eq.toNat a.sp s =
      .ok (b, s) := by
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
      cases ha : crAllM x (ConLecheX86.Prove.F9.PinsC.dcHyps a) with
      | none => rw [ha] at hb; cases hb
      | some c =>
        rw [ha] at hb
        rw [wm_bind_ok (crAllM_glue x C hs hwf henv hR (ConLecheX86.Prove.F9.PinsC.dcHyps a) ha)]
        cases c with
        | false =>
          simp only [Option.some.injEq] at hb
          subst hb; rfl
        | true =>
          simp only at hb
          simp only [↓reduceIte]
          rw [crM_glue x C hs hwf henv hR a.eq.toNat, hb]

end Guard

/-! ## `certAppliedHF2` on the machine's chain of store steps -/

section Applied

variable {C : CoreI}

theorem liftStore_ok {α : Type} {f : Store → Option (α × Store)} {c : C.CS} {a : α} {st' : Store}
    (h : f (C.store c) = some (a, st')) : C.liftStore f c = .ok (a, C.withStore c st') := by
  simp only [CoreI.liftStore, h]

theorem natTy_hit (hexpr : ConLecheX86.F2.Prove.F9.PinsC.ReducePin.ExprHitF2) (hL : CoreLaws C) {c : C.CS}
    {n : Handle} (hwf : (C.store c).WF2) (hd : (C.store c).decodeE n = some (.const natName [])) :
    NatPins.exprHF2 C (.const natName []) c = .ok (n, c) := by
  unfold NatPins.exprHF2
  rw [liftStore_ok (hexpr hwf hd), hL.ws]

/-- The hypotheses' part of `certAppliedHF2`, after `base` (its `match`). -/
def hypsPart (C : CoreI) (base : Handle) : List Handle → WM C.CS Handle
  | [h1] => do
    let v2 ← C.liftStore (fun st => st.mkFVar2 2 h1)
    C.liftStore (fun st => st.mkApp2 base v2)
  | [h1, h2] => do
    let v2 ← C.liftStore (fun st => st.mkFVar2 2 h1)
    let a₁ ← C.liftStore (fun st => st.mkApp2 base v2)
    let v3 ← C.liftStore (fun st => st.mkFVar2 3 h2)
    C.liftStore (fun st => st.mkApp2 a₁ v3)
  | _ => pure base

/-- **`certAppliedHF2`** up to `base` on the machine's steps: the BI_NAT hit, `x`, `y`, `b1`, `base`; then the
hypotheses' part on the state of the four makes. -/
theorem certApplied_run (hexpr : ConLecheX86.F2.Prove.F9.PinsC.ReducePin.ExprHitF2) (hL : CoreLaws C)
    {sp : Handle} {hyps : List Handle} {c0 : C.CS} {n : Handle}
    (hwf : (C.store c0).WF2) (hd : (C.store c0).decodeE n = some (.const natName []))
    {fx fy b1 base : Handle} {st1 st2 st3 st4 : Store}
    (h1 : (C.store c0).mkFVar2 0 n = some (fx, st1)) (h2 : st1.mkFVar2 1 n = some (fy, st2))
    (h3 : st2.mkApp2 sp fx = some (b1, st3)) (h4 : st3.mkApp2 b1 fy = some (base, st4)) :
    NatPins.certAppliedHF2 C sp hyps c0 =
      hypsPart C base hyps (C.withStore (C.withStore (C.withStore (C.withStore c0 st1) st2) st3) st4) := by
  unfold NatPins.certAppliedHF2
  rw [wm_bind_ok (natTy_hit hexpr hL hwf hd), wm_bind_ok (liftStore_ok h1),
    wm_bind_ok (liftStore_ok (by rw [hL.sw]; exact h2)),
    wm_bind_ok (liftStore_ok (by rw [hL.sw]; exact h3)),
    wm_bind_ok (liftStore_ok (by rw [hL.sw]; exact h4))]
  rcases hyps with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, t⟩⟩⟩ <;> rfl

/-- The part of no hypothesis. -/
theorem applied_nil {base : Handle} {c : C.CS} : hypsPart C base [] c = .ok (base, c) := rfl

/-- The part of one hypothesis. -/
theorem applied_one (hL : CoreLaws C) {base h1 v2 ap : Handle} {c : C.CS} {st5 st6 : Store}
    (h5 : (C.store c).mkFVar2 2 h1 = some (v2, st5)) (h6 : st5.mkApp2 base v2 = some (ap, st6)) :
    hypsPart C base [h1] c = .ok (ap, C.withStore (C.withStore c st5) st6) := by
  simp only [hypsPart]
  rw [wm_bind_ok (liftStore_ok h5), liftStore_ok (by rw [hL.sw]; exact h6)]

/-- The part of two hypotheses. -/
theorem applied_two (hL : CoreLaws C) {base h1 h2 v2 a1 v3 ap : Handle} {c : C.CS} {st5 st6 st7 st8 : Store}
    (h5 : (C.store c).mkFVar2 2 h1 = some (v2, st5)) (h6 : st5.mkApp2 base v2 = some (a1, st6))
    (h7 : st6.mkFVar2 3 h2 = some (v3, st7)) (h8 : st7.mkApp2 a1 v3 = some (ap, st8)) :
    hypsPart C base [h1, h2] c =
      .ok (ap, C.withStore (C.withStore (C.withStore (C.withStore c st5) st6) st7) st8) := by
  simp only [hypsPart]
  rw [wm_bind_ok (liftStore_ok h5), wm_bind_ok (liftStore_ok (by rw [hL.sw]; exact h6)),
    wm_bind_ok (liftStore_ok (by rw [hL.sw]; exact h7)), liftStore_ok (by rw [hL.sw]; exact h8)]

end Applied

/-! ## The whole model -/

section Whole

variable [XHost] (A : ConLecheX86.F2.Prove.F9.Arms.ArmsI)

end Whole

end ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck
