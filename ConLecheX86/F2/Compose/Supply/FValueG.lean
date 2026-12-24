import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.FrPost.FrSideTJEAt
import ConLecheX86.F2.Compose.Supply.TwinModelAt
import ConLecheX86.F2.Compose.FrPost.FrontEnvE
import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.F2.Tables.FrAccImage
import ConLecheX86.F2.Tables.FrAccImageText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt RdOK)
open ConLecheX86.Check (CallArgs Code SliceOk)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
open ConLecheX86.F2.Prove.F9.ClCheckCap (topRoom)
open ConLecheX86.F2.Prove.F9.ClCheckJoin (FrSideTJE)
open ConLecheX86.F2.Compose.ValueM (mapAtOf MapAt)
open ConLecheX86.F2.Model.Layout (W_STACK_LO W_STACK_HI_SM)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.F2.Prove.F10.FrMainC16.Twin (frMainCT)
open ConLecheX86.Compose.Bridge (withArea)
open ConLecheX86.F2.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)
open ConLecheX86.F2.Compose.Value (prelude3)
open ConLecheX86.F2.Compose.FrPost.FrSideTJ5MImc (TIimc)

namespace ConLecheX86.F2.Compose.Supply.TwinApplyG

theorem nil_imgF2 [inst : XHost] {code : Program} {k0 k1 : Nat} (hro : Code ConLecheX86.Text.Version26.rodata k1) :
    ∀ j, j < 16 → @ConLecheX86.Check.V2.ImageSet inst.toHost code ConLecheX86.Text.Version26.rodata k0 k1
      ((ConLecheX86.Prove.F1.PfNat.nilAddr.toNat + j) % 2 ^ 64) := by
  intro j hj
  exact ConLecheX86.F2.Tables.FrAccImage.nil_img hro j hj

theorem pre_imgF2 [inst : XHost] {code : Program} {k0 k1 : Nat} (hro : Code ConLecheX86.Text.Version26.rodata k1) :
    ∀ j, j < prelude3.length → @ConLecheX86.Check.V2.ImageSet inst.toHost code ConLecheX86.Text.Version26.rodata k0 k1
      ((ConLecheX86.Prove.F10.FrMainC16.preA.toNat + j) % 2 ^ 64) := by
  intro j hj
  exact ConLecheX86.F2.Tables.FrAccImage.pre_img hro j hj

theorem preLen_imgF2 [inst : XHost] {code : Program} {k0 k1 : Nat} (hro : Code ConLecheX86.Text.Version26.rodata k1) :
    ∀ j, j < 8 → @ConLecheX86.Check.V2.ImageSet inst.toHost code ConLecheX86.Text.Version26.rodata k0 k1
      ((ConLecheX86.Prove.F10.FrMainC16.preLenA.toNat + j) % 2 ^ 64) := by
  intro j hj
  exact ConLecheX86.F2.Tables.FrAccImage.preLen_img hro j hj

end ConLecheX86.F2.Compose.Supply.TwinApplyG
