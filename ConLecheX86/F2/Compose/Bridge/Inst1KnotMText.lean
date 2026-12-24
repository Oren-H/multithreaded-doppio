import ConLecheX86.F2.Compose.Bridge.Inst1KnotM
import ConLecheX86.F2.Prove.Walk.Inst1Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.View ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.F11 (TierI)
open ConLecheX86.Model.Ind (IndCtx instantiate1FastF2 coreWalkFuel)

namespace ConLecheX86.F2.Compose.Bridge.L38

open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.L38
variable [XHost]

theorem inst1C_of_calleesM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hTV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) {nd dm : Nat}
    (hnd : 32 ≤ nd) (hdm : 720 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hcal : ∀ st0 i0, ConLecheX86.F2.Prove.Walk.CalleesM
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0)
      dm)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.inst_rev_m k) :
    (withSFit (ConLecheX86.F2.Prove.F11.Dread.inst1C T nd)).Meets 0 (Kraken.Labels.label! "inst1_m") :=
  inst1C_of_nativeM M L T hTV hD hnd hdm fun st0 vi0 g dd =>
    let ⟨_, _, hkm, hkp⟩ := ConLecheX86.F2.Prove.Walk.go_infix hk
    inst1NC_meets_of_inst1C (ConLecheX86.F2.Prove.Walk.Inst1M.inst1M_meets_text hk (hcal st0 vi0)
      (ConLecheX86.F2.Prove.Walk.go_meets (hcal st0 vi0) hkm hkp) g dd)

end ConLecheX86.F2.Compose.Bridge.L38
