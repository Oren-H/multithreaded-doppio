import ConLecheX86.FlushCone.Cap16.PromoteInst
import ConLecheX86.Prove.F9.FlushPromoteC
import ConLecheX86.FlushCone.Cap16.DecodeCongr

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)
open ConLecheX86.Prove.F9.FlushInst (KeepW TiledW capViewCM tiles_of_node_below D5Env)
open ConLecheX86.Prove.F9.ClCheckCap (FlSemW InvW envW)
open ConLecheX86.Model.Cap16 (NodesAgree node_congr decodeE_below decodeN_below decodeL_below decodeLs_below)

namespace ConLecheX86.Prove.Cap16.PartStep

/-- **The state after the promotion.** -/
def afterSt (σ : St) (P : Nat) (st2 : Store) (rho : Handle → Handle) : St :=
  { σ with
    core := RState.flushT (fun h => decide (h < P)) st2 σ.rs
    env := σ.env.mapH rho }

section
variable [XHost] {F11 Front : Outer} {M : LMap} {Lw : Nat}

/-- **The layout after the promotion**: `S_PROMO_TOP := top`, `S_ENV_SCAN := eb + 8 * et` of the image's ENV
(`cap_promote` writes `S_ENV_SCAN := S_ENV_TOP`; its post's `ScanCell S e' e'.et`), the image `w`, the rest kept. -/
def afterG (g : DG (theOuterCM F11 Front M Lw)) (w : ConLecheX86.Prove.View.WholeImg) (top : Nat) :
    DG (theOuterCM F11 Front M Lw) :=
  { g with w := w, o := (g.o.1, { g.o.2 with
      promoTop := BitVec.ofNat 64 top
      envScan := w.env.eb + BitVec.ofNat 64 (8 * w.env.et) }) }

end

end ConLecheX86.Prove.Cap16.PartStep
