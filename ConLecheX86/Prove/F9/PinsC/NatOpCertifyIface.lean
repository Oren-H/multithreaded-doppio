import ConLecheX86.Prove.F9.PinsC.Bridge
import ConLecheX86.Prove.F9.PinsC.NatOpGuardIface

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.NatPins
open ConLecheX86.Prove.Store (Tables)

namespace ConLecheX86.Prove.F9.PinsC.NatOpCertify

/-! ## The hypotheses -/

/-- **The core's store laws** (the concrete core: `rfl`). -/
structure CoreLaws (C : CoreI) : Prop where
  ws : ∀ s : C.CS, C.withStore s (C.store s) = s
  sw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st

/-- The model's guard of the block, as `nat_op_guard` answers it: `natOpGuardH` and then `natOpStoredOkH`, both at
the overlay view. -/
def guardM (C : CoreI) (V : EnvV) (ci : CInfoH) (N : Name) (c : Handle) : WM C.CS Bool := do
  let g ← natOpGuardH C (V.pushOvl ci) N
  if g then natOpStoredOkH C (V.pushOvl ci) N c else pure false

def GuardSpec (C : CoreI) (T : Tables) : Prop :=
  ∀ (x : QX T) (a : NOGArgs) (s : C.CS) (N : Name), C.store s = x.st → QRep x →
    (∃ ent, x.st.nodes[a.cv.name]? = some ent) → (∃ ent, x.st.nodes[a.cv.type]? = some ent) →
    x.st.decodeN a.cv.name = some N → natOpGuardM x a = some true →
    guardM C x.V (.defnInfo a.cv a.v a.hh) N a.cv.name s = .ok (true, s)

end ConLecheX86.Prove.F9.PinsC.NatOpCertify
