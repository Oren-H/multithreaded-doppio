import ConLecheX86.F2.FlushCone.Cap16.FlushAll
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.HpadsClosed

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM DeclFacts2)

theorem hpads_closed (DF : ∀ a : CallArgs, DeclFacts2 (ConLecheX86.F2.Prove.Cap16.FlushAll.L2a a)) :
    ∀ [XHost] a, ConLecheX86.F2.Prove.Cap16.FlushAll.PadsAt DF a :=
  fun a s g hT _ =>
    (show TiledW (capViewCM (ConLecheX86.F2.Prove.Cap16.FlushAll.F11a a)
        (ConLecheX86.F2.Prove.Cap16.FlushAll.Fronta a) (ConLecheX86.F2.Prove.Cap16.FlushAll.Ma a)
        (ConLecheX86.F2.Prove.Cap16.FlushAll.Lwa a)) s g from hT).pt_edge

end ConLecheX86.F2.Compose.Supply.HpadsClosed
