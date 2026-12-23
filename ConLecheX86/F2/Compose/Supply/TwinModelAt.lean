import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.Hand.F2.Compose.Supply.TopModelM3AtR
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeAtR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Top (TopModel)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt outerAt capAt_range)

namespace ConLecheX86.F2.Compose.Supply.HclImcMAt

/-- **The twin interface at a call**: only the field `P` differs from `ValueM.IM a`. -/
noncomputable def IMi [XHost] (a : CallArgs) : ConLecheX86.Prove.F9.Decl.Iface :=
  ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeMapAtR (mapAtOf a).M
    (outerAt ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw)
    (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR

/-- **The twin model at a call**: `topModelM3At_iface` at `IMi a`; its `hP` is `rfl` there. -/
noncomputable def MMi [XHost] (a : CallArgs) : TopModel :=
  ConLecheX86.F2.Compose.Supply.TopModelM3At.topModelM3At_ifaceR (mapAtOf a).M
    (outerAt ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw)
    (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR
    ConLecheX86.Link.Renum.rdRen_links (capAt_range a).1 (capAt_range a).2

end ConLecheX86.F2.Compose.Supply.HclImcMAt
