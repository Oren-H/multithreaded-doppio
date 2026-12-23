import ConLecheX86.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.Prove.F9.PinsC.CrGlue
import ConLecheX86.Prove.F9.PinsC.BiSlots
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.Whole
import ConLecheX86.Prove.F9.PinsC.DmCertCheckModel

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Model.Arms ConLecheX86.Prove.F9.Arms

namespace ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck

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

end Guard

/-! ## `certAppliedH` on the machine's chain of store steps -/

section Applied

variable {C : CoreI}

end Applied

/-! ## The whole model -/

section Whole

variable [XHost] (A : ArmsI)

end Whole

end ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck
