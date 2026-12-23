import ConLecheX86.Compose.Bridge.CcvArmsB.AllLP
import ConLecheX86.Prove.F9.LpLift
import ConLecheX86.Prove.F9.Halves
import ConLecheX86.F2.Compose.Views
import X86WP.Heap.LendContract
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.LpTopC
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Whole2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Walk (aWords StampsLe LiveFrom)

namespace ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## 2. Lending the list: the contract `lpL` -/

def NQ (x : ConLecheX86.F2.Prove.F9.Lp.NArgs) (S B : BitVec 64) (gen : BitVec 32) (aws : List (BitVec 64))
    (rsp : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 B x.us) ∗ ((S + 56#64) ↦₆₄ x.lim) ∗ ((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ x.A) ∗
    (x.A ↦₆₄* aws) ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)

theorem ncells_eq (x : ConLecheX86.F2.Prove.F9.Lp.NArgs) (S B La : BitVec 64) (gen : BitVec 32)
    (aws : List (BitVec 64)) (rsp : BitVec 64) :
    ConLecheX86.F2.Prove.F9.Lp.NCells x S B La gen aws rsp =
      (ConLecheX86.Prove.F9.pointsToWords32RO La x.pv ∗ NQ x S B gen aws rsp) := by
  unfold ConLecheX86.F2.Prove.F9.Lp.NCells NQ
  ac_rfl

section Lend

variable [XHost] {l : Int64}

end Lend

/-! ## 3. The arms' cells at the whole view, split for the native -/

section Bridge

variable [XHost] {L2 : ConLecheX86.Model.Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)

/-- What `RestW` holds besides the limit word and the pure part: the knot's fuel and tower words (`KnotWords`
without its `LimitCell`), the outer areas. The ONE place that names `RestW`'s shape is `restW_split`. -/
def restX (S B : BitVec 64) (σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2)
    (g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O) : SepProp :=
  ConLecheX86.Prove.F7.FuelCell S g.phi ∗ ConLecheX86.Prove.F7.TowerCell S false ∗ O.cells S B σ g.o

def xOf (σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2) (g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O)
    (pv : List (BitVec 32)) (lo : BitVec 64) : ConLecheX86.F2.Prove.F9.Lp.NArgs :=
  ⟨σ.rs.store, g.w.img.us, pv, g.lim, g.w.kept.gen, g.w.kept.wb, g.w.kept.walk, lo⟩

/-! ## 4. The new layout: the walk's generation and words -/

/-! ## 5. The answer -/

/-! ## 6. The bridge -/

end Bridge

end ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP
