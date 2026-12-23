import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.KnotArmsPc

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.Bridge.MakerKM

variable [X86WP.XHost]

section Makers

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Store ConLecheX86.Prove.View
open ConLecheX86.Prove.F7 (KSig KnotWords fuelTop cacheWords)
open ConLecheX86.Prove.F11 (resName)
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Compose.Bridge.MakerK (storeStep_of_intern ext_of_intern runW_of intern_of)

theorem lzK_of_nativeM (M : LMap) {L2 : Lim2} (WL : WholeLaws L2) {d : Nat} {l : Int64}
    (hd : d ≤ ConLecheX86.F2.Prove.F9.Arms.calleeNeed) (hc : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets d l) :
    (rmC (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M WL))
      ConLecheX86.F2.Compose.Bridge.KnotArmsPc.lzSig ConLecheX86.F2.Compose.Bridge.KnotArmsPc.lzM fuelTop).Meets 0 l :=
  mk0K_of_mk0CM M WL (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M WL))
    (kv_wholeM M WL) (.l .zero) (fun _ h => by cases h) (fun _ => trivial)
    (fun w hw => by rw [show freshW (.l .zero) = [2] from rfl]; exact hw)
    ConLecheX86.F2.Compose.Bridge.KnotArmsPc.lzSig ConLecheX86.F2.Compose.Bridge.KnotArmsPc.lzM fuelTop
    (fun _ _ _ _ _ _ hint => runW_of hint)
    (fun _ _ _ _ hwf hint hr => ⟨hr, (ConLecheX86.Link.intern2_spec (v := .l .zero) hwf trivial hint).2.2.1⟩) hd hc

end Makers

end ConLecheX86.F2.Compose.Bridge.MakerKM
