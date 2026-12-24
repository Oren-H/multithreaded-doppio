import ConLecheX86.F2.Compose.Bridge.CrTwo

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)
open ConLecheX86.Prove.Store (Tables2)
open ConLecheX86.F2.Prove.Walk (testP)

namespace ConLecheX86.F2.Compose.Bridge

variable [XHost]

structure CrDoor : Prop where
  test : ∃ k, XInfixAt (testP "consts_resolve" "consts_resolve_b" "consts_resolve__door") k
  new : ConLecheX86.F2.Prove.Walk.Whole.MeetsW ConLecheX86.F2.Prove.F9.Cr.Top.crTopD ConLecheX86.F2.Prove.F9.Cr.Top.BackD 0 (Kraken.Labels.label! "consts_resolve__door")
  old : ConLecheX86.F2.Prove.F9.Cr.B.crTopX.Meets 0 (Kraken.Labels.label! "consts_resolve_b")

theorem CrDoor.both (d : CrDoor) : ConLecheX86.F2.Prove.F9.Cr.crTopBoth.Meets 0 (Kraken.Labels.label! "consts_resolve") :=
  let ⟨_, hk⟩ := d.test
  ConLecheX86.F2.Prove.F9.Cr.both_two hk d.new d.old

theorem CrDoor.knot (d : CrDoor) {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 64 ≤ nd) :
    (ConLecheX86.F2.Prove.F9.Resolve.constsResolveDC T nd).Meets 0 (Kraken.Labels.label! "consts_resolve") :=
  CrTwo.constsResolveDC_two d.both M L T hV hnd

theorem CrDoor.crC (d : CrDoor) (T : Tables2) : (ConLecheX86.F2.Prove.F9.PinsC.crC T).Meets 0 (Kraken.Labels.label! "consts_resolve") :=
  CrTwo.crC_two d.both T

end ConLecheX86.F2.Compose.Bridge
