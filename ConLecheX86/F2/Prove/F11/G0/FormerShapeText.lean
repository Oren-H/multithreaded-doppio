import ConLecheX86.F2.Prove.F11.G0.FormerShape
import ConLecheX86.F2.Prove.F11.G0.CodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.G0.FormerShape

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0 (StackMem Arena ArenaAcc ArenaR optOr0 zOf)
open ConLecheX86.F2.Prove.F11.G0.FormerShapeCode (b0 b1 code code_eq_text)
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of zclass)
open ConLecheX86.Link.Ind ConLecheX86.Link.Ind.Facts
variable [XHost]

theorem ib_former_shape_meets (σ : Type) [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_former_shape k)
    (hpr : (piResultC σ).Meets 0 (Kraken.Labels.label! "ib_pi_result"))
    (hz : F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness")) :
    (formerShapeC σ).Meets 0 (Kraken.Labels.label! "ib_former_shape") :=
  fs_meets_code σ (code_eq_text ▸ hk) hpr hz

end ConLecheX86.F2.Prove.F11.G0.FormerShape
