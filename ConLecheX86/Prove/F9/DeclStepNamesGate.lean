import ConLecheX86.Prove.F9.DeclStepNames
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Tier
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Gates

open Kraken.X64

open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.NatPinsX

namespace ConLecheX86.Prove.Cap16.Names

/-- **`GateQuotOK` for the cold part of the checker** (its core on the bodies `m3Bodies`). -/
theorem gateQuotOK_m3 : GateQuotOK (theCold (knotCore m3Bodies) (thePinArms (knotCore m3Bodies))) :=
  gateQuotOK_theCold rfl fun pins pst p inl V s s' hwf h =>
    ((cext_strCertPinH coreExt_knotCore_m3 pins pst inl V s s' p h) (StOK.of_WF hwf)).2.1

end ConLecheX86.Prove.Cap16.Names
