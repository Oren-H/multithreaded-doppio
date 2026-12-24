import ConLecheX86.F2.Prove.F11.G4T.CtorAt
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.FSpec
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink instLPXK ilpSig)
open ConLecheX86.Prove.F11.Leaf (ILA KsLoc)
open ConLecheX86.Prove.F11.G4T.FSpec (CtA ctSig)

namespace ConLecheX86.F2.Prove.F11.G4T.CtorAt

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.CtorAt
open_if_ns ConLecheX86.Prove.F11.G4T.Code
open_if_ns ConLecheX86.F2.Prove.F11.G4T.Code
variable [XHost] (T : TierI)

/-- **`ib_target_ctor_at` meets its contract (THE RESULT).** The code the reader reads from the pinned text of
`ib_target_k53.s` at `ib_target_ctor_at`, placed anywhere in any host program, meets
`ctorAtC T L nI` whenever the code at `inst_lparams` meets `instLPXK T L nI`: for every model state the bytes stand
for, every TMAJ and CS entry lent read-only (the entry's `CS_LPS` list in the environment's image `E`, the image the
knot's environment stands for through `L`), the call returns with M4b's `targetCtorAt M c` run from that state (its
answer in `rax`, a live node; the end state's image in memory, its environment unchanged; the room unchanged), or
ends at a give-up. -/
theorem ib_target_ctor_at_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_k53 k)
    (L : EnvLink T.V) (nI : Nat) (hil : (instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams")) :
    (ctorAtC T L nI).Meets 0 (Kraken.Labels.label! "ib_target_ctor_at") :=
  ctorAt_meets_code T (XInfixAt.append_right (a := preCode) (code_split ▸ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.code_eq_text ▸ hk)) L nI hil

end ConLecheX86.F2.Prove.F11.G4T.CtorAt
