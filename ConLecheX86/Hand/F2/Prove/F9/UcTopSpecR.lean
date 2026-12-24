import ConLecheX86.F2.Prove.F9.UcTopSpec
import ConLecheX86.M4a.ResWalk
import ConLecheX86.F2.Prove.Kept.Fresh

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store X86WP.Heap X86WP.Mech X86WP.Loop ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.Uc.CrForm
open ConLecheX86.Prove.F9.Uc (exitLab ClassAt HSorry SorryLive)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)

namespace ConLecheX86.F2.Prove.F9.Uc

variable [XHost]

def cvExitM (x : CArgs) : Option Exit :=
  match resMarkH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h with
  | some (true, _) => none
  | some (false, st') => some ((ucExit { x with st := st' }).getD .exhausted)
  | none => some .exhausted

def CvCells (x : GArgs) (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) (nst : NumSt) (rsp : BitVec 64) : SepProp :=
  TopCells x.toCArgs gen aws f rsp ∗ (NumCells x.S nst ∗ memRegion (x.S + 3920#64) 8)

def cvCR : Contract GArgs where
  pre x t := CvCells x x.gen x.aws x.f x.nst t.regs.rsp.toBitVec
  args x t := TopArgs x.toCArgs t ∧ ConLecheX86.Prove.View.RBase x.st x.V ∧ NumOK x.nst ∧ x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ gen' : BitVec 32, ∃∗ aws' : List (BitVec 64), ∃∗ f' : Nat, ∃∗ nst' : NumSt,
    ⌜resMarkH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h = some (true, st') ∧
      StoreImgOK2 st' img' ∧ ConLecheX86.F2.Prove.Kept.Fresh.FreshWords x.st x.img img' ∧
      aws'.length = aWords ∧ StampsLe gen' aws' ∧ f' ≤ x.f ∧ NumOK nst'⌝ ∗
    CvCells { x with st := st', img := img' } gen' aws' f' nst' t.regs.rsp.toBitVec
  res x _ _ := ∃ st', resMarkH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h = some (true, st')
  ends x t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ ClassAt (cvExitM x.toCArgs) a
  acc x t := TopAcc x.toCArgs t ∧ NumAcc x.S

/-! ## The walk's answer as the model's -/

omit [XHost] in
/-- At a boundary view `resMarkH` is the walk `crGo` from the store's R set, with the R set it leaves written back
(the form of `res_walk`'s answer, `RwRes`). -/
theorem resMarkH_of_crGo {st : Store} {V : EnvV} {lN : Bool} {lS : Bool × Bool} {h : Handle} {b : Bool} {vis' : HSet}
    (hb : V.ovl = []) (hr : crGo { st with res := {} } V lN lS {} h st.res = some (b, vis')) :
    resMarkH st V lN lS h = some (b, { st with res := vis' }) := by
  simp only [resMarkH, hb, List.isEmpty_nil, ite_true, hr, Option.map_some]

omit [XHost] in
/-- Under an overlay `resMarkH` marks nothing: it is `constsResolveH` with the store kept. -/
theorem resMarkH_ovl {st : Store} {V : EnvV} {lN : Bool} {lS : Bool × Bool} {h : Handle} (hb : V.ovl ≠ []) :
    resMarkH st V lN lS h = (constsResolveH st V lN lS h).map fun b => (b, st) := by
  have e : V.ovl.isEmpty = false := by
    cases hv : V.ovl with
    | nil => exact absurd hv hb
    | cons _ _ => rfl
  simp only [resMarkH, e, Bool.false_eq_true, ite_false]

omit [XHost] in
/-- Under an overlay the marking form's exit is the plain one. -/
theorem cvExitM_ovl {x : CArgs} (hb : x.V.ovl ≠ []) : cvExitM x = cvExit x := by
  unfold cvExitM cvExit
  rw [resMarkH_ovl hb]
  cases constsResolveH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h with
  | none => rfl
  | some b => cases b <;> rfl

end ConLecheX86.F2.Prove.F9.Uc
