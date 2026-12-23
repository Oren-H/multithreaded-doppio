import ConLecheX86.Compose.Bridge.CcvArmsB.Resolve
import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Prove.View.HFacts
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.ArmsWholeRead
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open_if_ns ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.CcvArmsB.Resolve
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The model's step -/

/-- **The model's step on success**: the marking walk `resMarkH` answered `true` with the store `st'`, so
`resolveAtR` (the marking form of `resolveAt`) returns the state with `st'` written in (`fvW σ` is a boundary view,
where the walk sets R bits). -/
theorem resolve_ok {L2 : ConLecheX86.Model.Lim2} (σ : St L2) (h : Handle) {st' : Store}
    (hres : ConLecheX86.Model.resMarkH ((CW L2).store σ.core) (fvW σ)
      (ConLecheX86.Model.natLitH ((CW L2).store σ.core) (fvW σ) (fvW σ).wk)
      (ConLecheX86.Model.litFlagsH ((CW L2).store σ.core) (fvW σ) (fvW σ).wk) h = some (true, st')) :
    liftC (CW L2) (resolveAtR (CW L2) (ConLecheX86.F2.Prove.F9.Arms.Whole.KW L2) (fvW σ) h) σ =
      .ok ((), { σ with core := (CW L2).withStore σ.core st' }) := by
  have e : resolveAtR (CW L2) (ConLecheX86.F2.Prove.F9.Arms.Whole.KW L2) (fvW σ) h σ.core =
      .ok ((), (CW L2).withStore σ.core st') := by
    first
      | (unfold resolveAtR; simp only [hres]; done)
      | (simp only [resolveAtR, hres]; done)
      | (unfold resolveAtR; simp only []; rw [hres])
  first
    | (simp only [liftC, e]; done)
    | (simp only [liftC, e]; rfl)
    | (unfold liftC; simp only [e]; rfl)

/-! ## The layout after the call and the ghost of the call -/

section View
variable [XHost] {L2 : ConLecheX86.Model.Lim2} (O : Outer L2)

/-- The layout after the call: the walk's generation and words and the fuel word replaced. -/
def upd (g : DG O) (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat) : DG O :=
  { g with w := { g.w with kept := { g.w.kept with gen := gen, walk := aws } }, phi := f }

/-- The new layout is a growth of the old one at the same state (the fuel is free; the walk area keeps its place
and size). -/
theorem growsW_upd (σ : St L2) (g : DG O) (gen : BitVec 32) (aws : List (BitVec 64)) (f : Nat)
    (hl : aws.length = g.w.kept.walk.length) : GrowsW O σ g σ (upd O g gen aws f) :=
  ⟨ConLecheX86.Model.Store.Ext.refl _, List.prefix_refl _, rfl, rfl,
    ConLecheX86.Prove.F9.Arms.Whole.envGeom_refl _, Nat.le_refl _,
    fun _ _ => rfl, List.prefix_refl _, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩, rfl, rfl, rfl,
    newAtW_refl O g, O.grows_refl σ g.o, ConLecheX86.F2.Prove.F9.IfaceWhole.hotGeomW_refl _,
    fireNewW_of_off_eq O rfl, fun _ _ _ => rfl⟩

/-- **The native ghost** of a call at the arms' state `σ` laid out as `g`. -/
def gx (S B : BitVec 64) (σ : St L2) (g : DG O) (lo : BitVec 64) (h : Handle) : ConLecheX86.F2.Prove.F9.Cr.CArgs :=
  ⟨S, B, σ.rs.store, g.w.img, fvW σ, g.w.env, g.phi, g.w.kept.lr, g.w.hs, g.lim, g.w.kept.gen, g.w.kept.wb, g.w.kept.walk,
    lo, h, 0⟩

end View

end ConLecheX86.F2.Compose.Bridge.CcvArmsB.Resolve
