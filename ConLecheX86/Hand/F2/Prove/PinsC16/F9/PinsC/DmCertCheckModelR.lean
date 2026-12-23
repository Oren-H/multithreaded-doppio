import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmCertCheckModel
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open X86WP X86WP.Heap SepProp

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.Prove.Env

open_if_ns ConLecheX86.F2.Prove.Env

open ConLecheX86.Model.Arms

open_if_ns ConLecheX86.F2.Prove.F9.Arms

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck

open_if_ns ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck

def FvLiftR [XHost] (A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR) : Prop :=
  ∀ (σ : DS A.C) (g : A.G) (c : A.C.CS) (g' : A.G), A.Grows σ g { σ with core := c } g' →
    A.fv { σ with core := c } g' = A.fv σ g

section Guard

variable {T : Tables2} {env : Env}

end Guard

section Applied

variable {C : CoreI}

end Applied

section Whole

variable [XHost] (A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR)

def AppOKR (x : AArgsR A ConLecheX86.Prove.F9.PinsC.DCArgs) (σ : DS A.C) (ap : Handle) : Prop :=
  NatPins.divModCertGuardH A.C (fvxR A x) (flOfR A x) (ConLecheX86.Prove.F9.PinsC.dcHyps x.a) x.a.eq.toNat x.a.sp
      x.σ.core = .ok (true, x.σ.core) ∧
    NatPins.certAppliedHF2 A.C x.a.sp (ConLecheX86.Prove.F9.PinsC.dcHyps x.a) x.σ.core = .ok (ap, σ.core) ∧
    σ = { x.σ with core := σ.core }

def BaseOKR (x : AArgsR A ConLecheX86.Prove.F9.PinsC.DCArgs) (σ : DS A.C) (base : Handle) : Prop :=
  NatPins.divModCertGuardH A.C (fvxR A x) (flOfR A x) (ConLecheX86.Prove.F9.PinsC.dcHyps x.a) x.a.eq.toNat x.a.sp
      x.σ.core = .ok (true, x.σ.core) ∧
    NatPins.certAppliedHF2 A.C x.a.sp (ConLecheX86.Prove.F9.PinsC.dcHyps x.a) x.σ.core =
      hypsPart A.C base (ConLecheX86.Prove.F9.PinsC.dcHyps x.a) σ.core ∧
    σ = { x.σ with core := σ.core }

theorem appOK_of_baseR {x : AArgsR A ConLecheX86.Prove.F9.PinsC.DCArgs} {σ : DS A.C} {base ap : Handle} {c : A.C.CS}
    (h : BaseOKR A x σ base)
    (hp : hypsPart A.C base (ConLecheX86.Prove.F9.PinsC.dcHyps x.a) σ.core = .ok (ap, c)) :
    AppOKR A x { σ with core := c } ap := by
  obtain ⟨hg, ha, hσ⟩ := h
  refine ⟨hg, ha.trans hp, ?_⟩
  rw [hσ]

theorem guard_viewR {T : Tables2} (hP : PinsCIR A T) {x : AArgsR A ConLecheX86.Prove.F9.PinsC.DCArgs} {x0 : QX T}
    (hst : x0.st = stOR A x.σ) (hV : x0.V = A.fv x.σ x.g) (hrep : QRep x0) (hv : VHeldR A x.S x.B x.σ x.g)
    {b : Bool} (hb : dmCertGuardM x0 x.a = some b) :
    NatPins.divModCertGuardH A.C (fvxR A x) (flOfR A x) (ConLecheX86.Prove.F9.PinsC.dcHyps x.a) x.a.eq.toNat x.a.sp
      x.σ.core = .ok (b, x.σ.core) := by
  have hR : x0.V.ovl = [] → ConLecheX86.Link.ResOK x0.env x0.st := by
    intro h
    rw [hst]
    rw [hV] at h
    exact hP.res x.S x.B x.σ x.g hv x0.env (by rw [← hst, ← hV]; exact hrep.okv) h
  have h := dmCertGuard_glue x0 A.C (s := x.σ.core) hst.symm hrep.img.wf2 hrep.okv hR x.a hb
  simp only [litN, litS, hst, hV] at h
  exact h

theorem dmCertCheckM_trueR {x : AArgsR A ConLecheX86.Prove.F9.PinsC.DCArgs} {σ : DS A.C} {ap tp : Handle}
    {c2 c3 : A.C.CS} {b : Bool}
    (h : AppOKR A x σ ap) (hi : A.C.infer (fvxR A x) 4 ap σ.core = .ok (tp, c2))
    (hd : A.C.defeq (fvxR A x) 4 tp x.a.eq.toNat c2 = .ok (b, c3)) :
    dmCertCheckMR A x = .ok (b, { x.σ with core := c3 }) := by
  obtain ⟨hg, ha, -⟩ := h
  unfold dmCertCheckMR liftC
  rw [wm_bind_ok hg]
  simp only [↓reduceIte]
  rw [wm_bind_ok ha, wm_bind_ok hi, hd]

theorem dmCertCheckM_falseR {x : AArgsR A ConLecheX86.Prove.F9.PinsC.DCArgs}
    (hg : NatPins.divModCertGuardH A.C (fvxR A x) (flOfR A x) (ConLecheX86.Prove.F9.PinsC.dcHyps x.a) x.a.eq.toNat
      x.a.sp x.σ.core = .ok (false, x.σ.core)) :
    dmCertCheckMR A x = .ok (false, x.σ) := by
  unfold dmCertCheckMR liftC
  rw [wm_bind_ok hg]
  rfl

end Whole

end ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck
