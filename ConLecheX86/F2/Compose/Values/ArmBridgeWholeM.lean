import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Compose.Values.ArmBridgeWholeM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Hand.F2.Prove.F11.Blk.ArmBridgeR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F9.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F11 (IbRoomOK IbRoom IbRoomAcc)
open ConLecheX86.Prove.F11.Blk (EnvGrows EnvGrowImg EnvFireNew)

namespace ConLecheX86.F2.Compose.Values.ArmBridgeWholeM

variable [XHost]

noncomputable abbrev AWM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F9.Arms.ArmsIR :=
  ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M V.O V.LR

noncomputable abbrev tierM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F11.TierI :=
  ConLecheX86.F2.Compose.TierM.theTierMR M V.WL

/-- **`ArmBridge.split` at this pair**, one level unfolded. -/
def Split26M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) : Prop :=
  ∀ (S B : BitVec 64) (σ : DS (ConLecheX86.F2.Prove.F9.IfaceWhole.CW V.L2))
    (g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG V.O) (lo : BitVec 64),
    ConLecheX86.F2.Prove.F9.IfaceWhole.LoOKW V.O g lo →
    ∃ (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) (φ : Nat)
      (lim rb rt rl : BitVec 64) (F : SepProp),
      (ConLecheX86.F2.Prove.F9.IfaceWholeM.VW V.O M S B σ g ⊢
        ⌜ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
            (ConLecheX86.Model.Arms.view σ) x σ.core ∧
          φ ≤ ConLecheX86.Prove.F7.fuelTop ∧
          IbRoomOK rb rt rl ∧ 0 < rb.toNat ∧ IbRoomOK rb rb rl ∧ rl.toNat - rb.toNat ≤ 2 ^ 30 ∧
          (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
            ConLecheX86.F2.Prove.F7.KAcc (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) S B x ∧
              IbRoomAcc S rb rl) ∧
          ∀ (x' : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) (r' : RState)
            (φ' : Nat) (rt' : BitVec 64) (E' : EnvT),
            ConLecheX86.F2.Prove.F11.IGeom (tierM M V) x x' → σ.core.store.Ext r'.store → φ' ≤ φ → ConLecheX86.F2.Prove.F7.KPadsKept σ.core.store r'.store x.img x'.img →
            IbRoomOK rb rt' rl →
            EnvGrows σ.env E' →
            EnvGrowImg
              ((ConLecheX86.F2.Prove.F11.Drv.envLinkE
                (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)).img x.env)
              ((ConLecheX86.F2.Prove.F11.Drv.envLinkE
                (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)).img x'.env) →
            EnvFireNew
              ((ConLecheX86.F2.Prove.F11.Drv.envLinkE
                (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)).img x.env)
              ((ConLecheX86.F2.Prove.F11.Drv.envLinkE
                (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)).img x'.env) r'.store →
            (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
              ConLecheX86.F2.Prove.F7.KAcc (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) S B x') →
            ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
              (ConLecheX86.Model.Arms.view
                ({ σ with core := r', env := E' } : DS (ConLecheX86.F2.Prove.F9.IfaceWhole.CW V.L2))) x' r' →
            ∃ g' : ConLecheX86.F2.Prove.F9.IfaceWhole.DG V.O,
              ((ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) S B x' ∗
                  ConLecheX86.Prove.F7.KnotWords S lim φ' false ∗
                  (IbRoom S rb rt' rl ∗ memRegion rb (rt'.toNat - rb.toNat))) ∗ F ⊢
                ConLecheX86.F2.Prove.F9.IfaceWholeM.VW V.O M S B
                  ({ σ with core := r', env := E' } : DS (ConLecheX86.F2.Prove.F9.IfaceWhole.CW V.L2)) g') ∧
              ConLecheX86.F2.Prove.F9.IfaceWhole.GrowsW V.O σ g
                ({ σ with core := r', env := E' } : DS (ConLecheX86.F2.Prove.F9.IfaceWhole.CW V.L2)) g'⌝ ∗
        ((ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) S B x ∗
          ConLecheX86.Prove.F7.KnotWords S lim φ false ∗
          (IbRoom S rb rt rl ∗ memRegion rb (rt.toNat - rb.toNat))) ∗ F)) ∧
      lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ lim.toNat

/-! ## The ten fields other than `split`, at the map (`ArmBridge`'s field order) -/

section Fields
variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)

/-- `toR`: the core state IS the reduction state. -/
abbrev toRWM (c : (AWM M V).C.CS) : RState := c

/-- `ofR`: a reduction state put back is itself. -/
abbrev ofRWM (_c : (AWM M V).C.CS) (r : RState) : (AWM M V).C.CS := r

theorem toR_ofR_WM (c : (AWM M V).C.CS) (r : RState) : toRWM M V (ofRWM M V c r) = r := rfl

theorem ofR_toR_WM (c : (AWM M V).C.CS) : ofRWM M V c (toRWM M V c) = c := rfl

theorem store_toR_WM (c : (AWM M V).C.CS) : (AWM M V).C.store c = (toRWM M V c).store := rfl

theorem withStore_ofR_WM (c : (AWM M V).C.CS) (r : RState) (st : Store) :
    (AWM M V).C.withStore (ofRWM M V c r) st = ofRWM M V c { r with store := st } := rfl

theorem ind_WM : (AWM M V).indArm = indArmHRF2 (AWM M V).C (AWM M V).K := rfl

theorem delta_WM (fe : EnvV) (b : List CInfoH) (nP : Nat) (c : (AWM M V).C.CS) :
    @checkIndDeltaF2 (AWM M V).C.CS (ConLecheX86.Model.Arms.indCtxR (AWM M V).C (AWM M V).K) fe b nP c =
      Except.map (fun p => (p.1, ofRWM M V c p.2))
        (@checkIndDeltaF2 RState (tierM M V).I fe b nP (toRWM M V c)) :=
  ConLecheX86.Compose.Values.ArmBridgeWholeM.except_map_pair_id _

theorem equivL_WM (u v : Handle) (c : (AWM M V).C.CS) :
    (AWM M V).C.isEquivL u v c =
      Except.map (fun p => (p.1, ofRWM M V c p.2)) ((tierM M V).I.isEquivL u v (toRWM M V c)) :=
  ConLecheX86.Compose.Values.ArmBridgeWholeM.except_map_pair_id _

theorem leqL_WM (u v : Handle) (c : (AWM M V).C.CS) :
    (AWM M V).C.leqL u v c =
      Except.map (fun p => (p.1, ofRWM M V c p.2)) ((tierM M V).I.leqL u v (toRWM M V c)) :=
  ConLecheX86.Compose.Values.ArmBridgeWholeM.except_map_pair_id _

end Fields

noncomputable def armBridge_wholeM_of_split (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) (hs : Split26M M V) :
    ConLecheX86.F2.Prove.F11.Blk.ArmBridgeR (AWM M V) (tierM M V)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) where
  toR := toRWM M V
  ofR := ofRWM M V
  toR_ofR := toR_ofR_WM M V
  ofR_toR := ofR_toR_WM M V
  store_toR := store_toR_WM M V
  closed := fun _ _ _ h => h.2.2.1
  withStore_ofR := withStore_ofR_WM M V
  ind := ind_WM M V
  delta := delta_WM M V
  equivL := equivL_WM M V
  leqL := leqL_WM M V
  split := hs


end ConLecheX86.F2.Compose.Values.ArmBridgeWholeM
