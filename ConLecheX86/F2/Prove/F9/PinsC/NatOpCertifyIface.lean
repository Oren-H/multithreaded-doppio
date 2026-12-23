import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardIface
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsC.NatOpCertifyIface

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.NatPins
open ConLecheX86.Prove.Store (Tables2)
open ConLecheX86.Prove.F9.PinsC (NOGArgs)

namespace ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify

/-- The model's guard of the block, as `nat_op_guard` answers it: `natOpGuardHF2` and then `natOpStoredOkHF2`, both
at the overlay view (noncomputable: models' copies carry no compiled code). -/
noncomputable def guardM (C : CoreI) (V : EnvV) (ci : CInfoH) (N : Name) (c : Handle) : WM C.CS Bool := do
  let g ← natOpGuardHF2 C (V.pushOvl ci) N
  if g then natOpStoredOkHF2 C (V.pushOvl ci) N c else pure false

def GuardSpec (C : CoreI) (T : Tables2) : Prop :=
  ∀ (x : ConLecheX86.F2.Prove.F9.PinsC.QX T) (a : NOGArgs) (s : C.CS) (N : Name), C.store s = x.st →
    ConLecheX86.F2.Prove.F9.PinsC.QRep x →
    (∃ ent, x.st.nodes[a.cv.name]? = some ent) → (∃ ent, x.st.nodes[a.cv.type]? = some ent) →
    x.st.decodeN a.cv.name = some N → ConLecheX86.F2.Prove.F9.PinsC.natOpGuardM x a = some true →
    guardM C x.V (.defnInfo a.cv a.v a.hh) N a.cv.name s = .ok (true, s)

end ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify
