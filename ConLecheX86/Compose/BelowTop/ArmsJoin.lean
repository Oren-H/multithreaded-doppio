import ConLecheX86.Compose.BelowTop.DeclStep
import ConLecheX86.Prove.F11.BelowKeep.Arms
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Tier
import ConLecheX86.Prove.F11.BelowKeep.QuotAtJoin

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.Compose.BelowTop.DeclStep

/-- **The arms and the installs extend the core's store**, premise-free. -/
theorem armsBelow : ArmsBelow :=
  have hN : ArmsKeep.NatOpKeep := fun h => NatPinsX.natOpArmH_extTop h
  have hB : ArmsKeep.ByteOpKeep := fun h => NatPinsX.byteOpArmH_extTop h
  have hD : ArmsKeep.DivModKeep := fun h => NatPinsX.divModPinH_extTop h
  have hO : ArmsKeep.OfListKeep := fun h => NatPinsX.ofListGateH_extTop h
  have hR : ArmsKeep.ReduceKeep := fun h => NatPinsX.reducePinH_extTop h
  have hq : ArmsKeep.QuotAtKeep := QuotAtX.quotAtH_extTop
  ⟨fun _ _ _ h => ArmsKeep.installH_extTop h,
   fun _ _ _ _ _ h => ArmsKeep.defnM_extTop hN hB hD hO h,
   fun _ _ _ _ h => ArmsKeep.thmM_extTop h,
   fun _ _ _ _ h => ArmsKeep.opaqueM_extTop hR h,
   fun _ _ _ h => ArmsKeep.axiomM_extTop hq h,
   fun _ _ _ _ h => ArmsKeep.quotM_extTop hq h,
   fun _ _ _ _ _ _ _ h => ArmsKeep.pinC_extTop (fun _ _ _ hc => NatPinsX.strGateBeforeH_extTop hc) h⟩

section
variable [XHost]

/-- **The same in `StOK` form, given only the block check.** -/
theorem declStep_below_stOK_cb
    (hCB : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
      DKX (@Ind.checkBlockDelta RState (T0).I mode fe block p))
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} {r : (ConLecheX86.Model.theCheckerM3R rd room cap preB).Rec}
    {s s' : ConLecheX86.Prove.F9.IfaceWhole.St} (hok : StOK s.rs.store)
    (h : ConLecheX86.Model.declStep (ConLecheX86.Model.theCheckerM3R rd room cap preB) r s = .ok ((), s')) :
    StOK s'.rs.store ∧ (∀ g : Handle, g < s.rs.store.top → s'.rs.store.nodes[g]? = s.rs.store.nodes[g]?) ∧
      s.rs.store.top ≤ s'.rs.store.top :=
  declStep_below_stOK_of armsBelow hCB hok h

end

end ConLecheX86.Compose.BelowTop.DeclStep
