import ConLecheX86.F2.Compose.Bridge.B20CM
import ConLecheX86.F2.Compose.Bridge.RfvKM
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Bridge.B20 (liftV)

namespace ConLecheX86.F2.Compose.Bridge.B20CMDis
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk

variable [XHost]
variable (M : LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

theorem liftLooseCK_meetsM
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {mk nd : Nat}
    (hnd : 16 ≤ nd) (hmk : 48 + mk ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hwfit : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (hD : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.F2.Prove.Walk.LiftCode.code k)
    (cal : ∀ vi0 : StoreTImg, ConLecheX86.F2.Prove.Walk.Callees
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) mk) :
    (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose") :=
  ConLecheX86.F2.Compose.Bridge.B20CM.liftLooseCK_meetsM M L
    (fun hk => ConLecheX86.F2.Compose.Bridge.RfvKM.kept_walkLenM hk)
    (fun hk => ConLecheX86.F2.Compose.Bridge.RfvKM.kept_stampsM hk)
    (fun hk hl hs => ConLecheX86.F2.Compose.Bridge.RfvKM.keptOK_walkM hk hl hs)
    T hV hnd hmk hwfit hD hk cal

end ConLecheX86.F2.Compose.Bridge.B20CMDis
