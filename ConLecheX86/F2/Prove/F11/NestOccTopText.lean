import ConLecheX86.F2.Prove.F11.NestOccTwo
import ConLecheX86.F2.Prove.F11.NestOccCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn.Key (bwClearC)

namespace ConLecheX86.F2.Prove.F11

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11
open ConLecheX86.F2.Prove.F11.NestOccTop
variable [XHost]

theorem ib_nest_occ_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_nest_occ k) (hleaf : ∃ kl, XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode kl)
    (hgo : ConLecheX86.F2.Prove.F11.NestOccGo.Met (2 ^ 32))
    (hclr : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (hold : ConLecheX86.F2.Prove.F11.NestOccB.nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ_b")) :
    nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ") :=
  let ⟨_, hl⟩ := hleaf
  NestOccTwo.nestOcc_all (ConLecheX86.F2.Prove.F11.NestOccCode.code_eq_text ▸ hk) hl hgo hclr hold

end ConLecheX86.F2.Prove.F11
