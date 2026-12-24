import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.F7.UnfoldDefBase
import ConLecheX86.Hand.Prove.F7.InlineKnotMk
import ConLecheX86.Hand.Prove.F7.InlineKnotMkN
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F5.MkAppNKUnfold
import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.F5c.LiftCvalM
import ConLecheX86.Hand.Lx.LiftCvalMX
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Prove.Lvl.LeqFn
import ConLecheX86.F2.Prove.Lvl.LeqTop
import ConLecheX86.F2.Prove.Lvl.LeqRest1A
import ConLecheX86.F2.Prove.Lvl.LeqRest1B
import ConLecheX86.F2.Prove.Lvl.LeqRest2
import ConLecheX86.F2.Prove.Lvl.LeqImax2
import ConLecheX86.F2.Prove.Lvl.LeqImax3
import ConLecheX86.F2.Prove.Lvl.Split
import ConLecheX86.F2.Prove.Lvl.FlatMeets
import ConLecheX86.F2.Prove.Lvl.Nf.Top

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Knot.PlugUD

/-- The one callee contract the plug does not pay: the native `const_val_at` with LX (`CtAtX.cvalAtCX`) at every
tables `dwT (wTg i0)` (the hypothesis of `Lift.CvalM.LX.cvalKX_plain_dwM`). -/
abbrev CvalNativeDW [XHost] : Prop :=
  ∀ i0, (ConLecheX86.Hand.Lx.CtAtX.cvalAtCX
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
    (Kraken.Labels.label! "const_val_at")

end ConLecheX86.F2.Compose.Knot.PlugUD
