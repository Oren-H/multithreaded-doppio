import ConLecheX86.F2.Prove.F11.Blk.IndDeclForms
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86Text.F2

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Values.PartInd

def IbCheckIndDeclMeetsF2 : Prop :=
  ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ind_decl k →
    ∀ {W : ConLecheX86.F2.Prove.F7.KView} {Kn : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
    {hI : I = ConLecheX86.F2.Prove.F11.indCtxK Kn I.checkConstantVal false}
    {hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells
      (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}
    {A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR}, ConLecheX86.F2.Prove.F9.Arms.AtDeclR A →
    ∀ {QV : ConLecheX86.Prove.F11.Drv.TablesView} {BK : ConLecheX86.Prove.F11.Drv.BlockRel}
    {FA : ConLecheX86.Prove.F11.Drv.FlagsView} {PS : ConLecheX86.Prove.F11.Drv.PassShapeB}
    {CR : (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V.Env → BitVec 64 → CInfoH → Prop}
    {CV : ConLecheX86.F2.Prove.F11.Iota.CrecV (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN)},
    ConLecheX86.F2.Prove.F11.Blk.IndOut W Kn I hI hN A QV BK FA PS CR CV →
    (ConLecheX86.F2.Prove.F9.Arms.armCR A 6).Meets 0 (Kraken.Labels.label! "ib_check_ind_decl")

theorem ib_check_ind_decl_c3 (h_meets : IbCheckIndDeclMeetsF2) {code ro : Program} :
    ∀ [XHost] [HostOf code ro] (A : ConLecheX86.F2.Prove.F9.Arms.ArmsIR)
    (W : ConLecheX86.F2.Prove.F7.KView) (Kn : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK Kn I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells
      (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (QV : ConLecheX86.Prove.F11.Drv.TablesView) (BK : ConLecheX86.Prove.F11.Drv.BlockRel)
    (FA : ConLecheX86.Prove.F11.Drv.FlagsView) (PS : ConLecheX86.Prove.F11.Drv.PassShapeB)
    (CR : (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN).V.Env → BitVec 64 → CInfoH → Prop)
    (CV : ConLecheX86.F2.Prove.F11.Iota.CrecV (ConLecheX86.F2.Prove.F11.Drv.tierE W Kn I hI hN)),
    ConLecheX86.F2.Prove.F9.Arms.AtDeclR A → ∀ {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_check_ind_decl k →
    ConLecheX86.F2.Prove.F11.Blk.IndOut W Kn I hI hN A QV BK FA PS CR CV →
    (ConLecheX86.F2.Prove.F9.Arms.armCR A 6).Meets 0 (Kraken.Labels.label! "ib_check_ind_decl") := by
  intro _ _ A W Kn I hI hN QV BK FA PS CR CV hAt _k hk H
  exact h_meets hk hAt H

end ConLecheX86.F2.Compose.Values.PartInd
