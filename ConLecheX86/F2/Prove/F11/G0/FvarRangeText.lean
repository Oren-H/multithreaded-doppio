import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Prove.F11.G0.FvarGoMeetsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarRange

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar
open ConLecheX86.Prove.F11.G0.FvarGo (fvKind FvSlot open1 absorb1)
open ConLecheX86.Prove.F11.G0.FvarRange (eOf area_top2 WrapMem call_wrap)
open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.F2.Prove.F11
variable [XHost]

theorem ib_fvar_range_meets {σ : Type} [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_fvar_range k)
    (hwrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (fvarRangeC σ).Meets 0 (Kraken.Labels.label! "ib_fvar_range") :=
  ib_fvar_range_meets_of (code_eq_text ▸ hk) (fvr_go_meets_f2 hk) hwrap

end ConLecheX86.F2.Prove.F11.G0.FvarRange
