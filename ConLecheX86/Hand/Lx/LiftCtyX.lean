import ConLecheX86.F2.Prove.F5c.LiftCty
import ConLecheX86.Hand.Lx.CtAtX
import ConLecheX86.Hand.Lx.LiftX2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5c.CtAt
open ConLecheX86.F2.Prove.Kept.Fresh (NameOK)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT)
open ConLecheX86.F2.Prove.F5c.Lift.Facts
open ConLecheX86.F2.Prove.Kept (ctyRead)
open ConLecheX86.Prove.F5c.Lift.Facts (sigmaC sigmaC_meets namesDec_of_mem ext_res freshFor_shape ctPutS_live
  levels_decode viewE_of_decodeE constTyAtFH_hit constValAtFH_hit BvarOK.res)
open ConLecheX86.Hand.Lx (LxOK LxCells LxAcc lxWordsN)
open ConLecheX86.Hand.Lx.CtAtX (CtArgsX CtMemX ctAtCX ctyAtCX ctyHeld ctyHeld_none ctyHeld_some ctyHeld_eq_zero)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.F2.Prove.F5c.Lift.Cty.LX
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.Lift

variable [XHost]

/-! ## The memory with LX -/

/-- The native ghost with LX at a knot entry: `Facts.ghost`, LX's base and the kept image's words. -/
def ghostX {V : ConLecheX86.F2.Prove.F7.KView} (P : Store → StoreImg2 → StoreTImg → Prop)
    (a : ConLecheX86.F2.Prove.F7.KArgs V CK) (img : StoreImg2) (tv : StoreTImg) (e : Env.EnvImg)
    (kp : ConLecheX86.F2.Prove.View.KeptW) (n us : Handle) : CtArgsX (ConLecheX86.F2.Prove.F5c.Lift.NV.tv P) :=
  { toCtArgs := ghost P a img tv e kp n us, lxb := FrLx.lxBase a.S, lxws := kp.mem.fr.lx.lxws }

/-! ## The model side -/

/-! ## The lift -/

end ConLecheX86.F2.Prove.F5c.Lift.Cty.LX
