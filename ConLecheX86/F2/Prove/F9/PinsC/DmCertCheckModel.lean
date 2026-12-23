import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.F9.PinsC.CrGlue
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinModel
import ConLecheX86.F2.Prove.F9.PinsC.InternHit
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsC.DmCertCheckModel
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms

namespace ConLecheX86.F2.Prove.F9.PinsC.DmCertCheck
open_if_ns ConLecheX86.Prove.F9.PinsC.DmCertCheck

/-! ## The hypotheses -/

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

end Guard

/-! ## `certAppliedHF2` on the machine's chain of store steps -/

section Applied

variable {C : CoreI}

end Applied

/-! ## The whole model -/

section Whole

variable [XHost] (A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR)

end Whole

end ConLecheX86.F2.Prove.F9.PinsC.DmCertCheck
