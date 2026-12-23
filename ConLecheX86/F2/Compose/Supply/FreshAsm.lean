import ConLecheX86.F2.Compose.Values.KnotBodiesKeep
import ConLecheX86.F2.Prove.F11.Drv.FreshProducer
import ConLecheX86.F2.Prove.F11.Drv.UndeclAssembly
import ConLecheX86.F2.Copies.DKXF11
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.KeepsFlagsTheTier
import ConLecheX86.F2.Prove.F11.Blk.InstallDeclKeep
import ConLecheX86.F2.Copies.BelowKeepH2
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.Hand.F2.Compose.CcvMissesR

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Supply.FreshAsm

theorem undeclRow_tierOf [X86WP.XHost] (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F11.Drv.PartFresh.UndeclRow (ConLecheX86.F2.Compose.Tier.tierOfR V) := by
  intro mode fe img en blk p Q cs c0 c1 c2 hrep hdn hq hb
  exact ConLecheX86.F2.Prove.F11.Drv.Undecl.undecl_row
    (ConLecheX86.F2.Prove.F11.Blk.InstKeep.ib_install_model_declKeep
      ConLecheX86.Prove.F11.EnvKeepRead.declKeep_internF2
      ConLecheX86.Prove.F11.EnvKeepRead.declKeep_instantiate1FastF2)
    (ConLecheX86.F2.Compose.Tier.tierOfR V)
    (ConLecheX86.F2.Compose.PartCcvMisses.ccvMisses_tierOfR V)
    (ConLecheX86.F2.Compose.KeepsFlagsTheTier.keepsFlags_tierOf
      ConLecheX86.F2.Compose.Values.HeadKeepsF2.bodiesKeep_Km V)
    hrep hdn hq hb

end ConLecheX86.F2.Compose.Supply.FreshAsm
