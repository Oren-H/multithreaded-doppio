import ConLecheX86.Prove.F11.G0.Alloc
import ConLecheX86.Prove.F11.G0.CodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)
open ConLecheX86.Prove.Store (and_m8_toNat)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc round8 AllocArgs ibAllocC)

namespace ConLecheX86.Prove.F11.G0.Alloc

open ConLecheX86.Prove.F11.G0.AllocCode (code b0)
variable [XHost]

theorem ib_alloc_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F11G0_1.fn.ib_alloc k) :
    ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") :=
  ib_alloc_meets_code (ConLecheX86.Prove.F11.G0.AllocCode.code_eq_text ▸ hk)

end ConLecheX86.Prove.F11.G0.Alloc
