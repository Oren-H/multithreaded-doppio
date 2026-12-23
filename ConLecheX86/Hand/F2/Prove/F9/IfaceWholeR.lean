import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open X86WP X86WP.Heap SepProp

open X86WP (XHost)

open ConLecheX86.Model

open ConLecheX86.Prove.Store (StoreCells2 StoreAcc2 StoreImg2)

open ConLecheX86.Prove.Env (EnvImg EnvGeom)

open ConLecheX86.Prove.View hiding WholeImg WholeCells WholeRep WholeAcc WholeLaws wholeKView wEnvCells wEnvOK

open_if_ns ConLecheX86.F2.Prove.View

open ConLecheX86.Prove.F1.Decl (RecAt declTag)

open ConLecheX86.Model.Layout (W_END W_ARENA C_STACK_SLACK)

namespace ConLecheX86.F2.Prove.F9.IfaceWhole

open_if_ns ConLecheX86.Prove.F9.IfaceWhole

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

/-- R copy of `IfaceWholeLaws` (the marking resolve step). -/
structure IfaceWholeLawsR (L2 : Lim2) (rd : Parse.LineReader) (room : Parse.Room) (cap : Nat) (preB : ByteArray) :
    Prop where
  basis_stable : ∀ (σ σ' : St L2) (r : DeclH), RecLiveW σ r → σ.rs.store.Ext σ'.rs.store →
    (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB).kind r σ = .ok ((), σ') →
    (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB).basisOk σ' r = some true →
    (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB).basisOk σ r = some true
  live_kind : ∀ (σ σ' : St L2) (r : DeclH), RecLiveW σ r → σ.rs.store.Ext σ'.rs.store → RecLiveW σ' r

end ConLecheX86.F2.Prove.F9.IfaceWhole
