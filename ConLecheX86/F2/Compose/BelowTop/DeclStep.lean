import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Compose.TierF11

open Kraken.X64

open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

noncomputable abbrev CW (L2 : Lim2) : ConLecheX86.Model.CoreI :=
  ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2)

noncomputable abbrev KW (L2 : Lim2) : ConLecheX86.Model.ColdI (CW L2) := ConLecheX86.F2.Compose.Tier.theColdM3 L2

end ConLecheX86.F2.Compose.BelowTop.DeclStep
