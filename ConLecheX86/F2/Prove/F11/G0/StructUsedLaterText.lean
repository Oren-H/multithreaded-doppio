import ConLecheX86.F2.Prove.F11.G0.StructUsedLater
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.G0.StructUsedLater

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0 (BArgs stripPisBodyC stripBodyC BCells StackMem Arena ArenaAcc ArenaR bodyOr0)
open ConLecheX86.Prove.F11.G0.StructUsedLaterCode (b0 b1 code)
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)
open ConLecheX86.Link.Ind ConLecheX86.Link.Ind.Facts
variable [XHost]

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_f2 : code = ConLecheX86.Text.F2.fn.ib_struct_used_later := by rfl

theorem ib_struct_used_later_meets (σ : Type) [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_struct_used_later k)
    (hsb : (stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hhl : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar")) :
    (structUsedLaterC σ).Meets 0 (Kraken.Labels.label! "ib_struct_used_later") :=
  sul_meets_code σ (code_f2 ▸ hk) hsb hhl

end ConLecheX86.F2.Prove.F11.G0.StructUsedLater
