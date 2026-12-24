import ConLecheX86.FlushCone.Cap16.PromoteMach
import ConLecheX86.Prove.Store.StoreTables
import ConLecheX86.FlushCone.Prove.Cap16.RehashStage
import ConLecheX86.Compose.Bridge.DeclLiveT

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc EnvGeom EnvRep)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Decl (Iface Cells AccD)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs Parts partC StageV)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr)

namespace ConLecheX86.Prove.Cap16.Part119

open ConLecheX86.Prove.Cap16

abbrev PV [XHost] : Tables := ConLecheX86.Compose.Bridge.dwT (ConLecheX86.Compose.Bridge.dlT storeT)

variable [XHost] {I : Iface} {F : FlushI I} {W : BvarView I} {RV : RehashView I F W}

/-! ## `M2` at a witness -/

/-! ## What the instantiation supplies -/

structure PromoData (I : Iface) where
  pl : BitVec 64 → BitVec 64 → I.P.St → I.G → Nat
  fe : BitVec 64 → BitVec 64 → I.P.St → I.G → ConLecheX86.Model.EnvV
  e : BitVec 64 → BitVec 64 → I.P.St → I.G → EnvImg
  ss : BitVec 64 → BitVec 64 → I.P.St → I.G → Nat
  lim : BitVec 64 → BitVec 64 → I.P.St → I.G → BitVec 64
  lr : BitVec 64 → BitVec 64 → I.P.St → I.G → BitVec 64
  VP : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  /-- **The state and layout after the promotion**, built from the entry and the post's witnesses (the images,
  the environment image, the promoted store and the renaming). `M3` names it, so the part after this one
  (`cap_zero_side`) reads its input as a view of that state, not of an arbitrary one. -/
  after : BitVec 64 → BitVec 64 → I.P.St → I.G → StoreImg → StoreTImg → EnvImg → Store → (Handle → Handle) →
    I.P.St × I.G
  /-- **The pure facts the rest `VP` holds**: the access facts of the part's cells
  come from the view's pure cell (at the whole view `PureW`'s `AccW → WholeAcc`, and `CapPureM`), which sits
  inside `VP`; `PromoLaws.vq` reads it off `VP` and `PromoLaws.acc` takes it. -/
  VQ : BitVec 64 → BitVec 64 → I.P.St → I.G → Prop

end ConLecheX86.Prove.Cap16.Part119
