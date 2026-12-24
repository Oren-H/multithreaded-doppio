import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Values.PinsCIGeo
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Compose.Values.ArmsGeoM
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinCuts
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Compose.Bridge.ScaHyps
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.Prove.F9.PinsC.PinMatchesLend
import ConLecheX86.Hand.F2.Compose.Values.ArmsGeoR
import ConLecheX86.Hand.F2.Compose.Values.PartRecFactsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinIfaceR
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Prove.Lvl.LeqFn
import ConLecheX86.F2.Prove.Lvl.LeqTop
import ConLecheX86.F2.Prove.Lvl.LeqRest1A
import ConLecheX86.F2.Prove.Lvl.LeqRest1B
import ConLecheX86.F2.Prove.Lvl.LeqRest2
import ConLecheX86.F2.Prove.Lvl.LeqImax2
import ConLecheX86.F2.Prove.Lvl.LeqImax3
import ConLecheX86.F2.Prove.Lvl.Split
import ConLecheX86.F2.Prove.Lvl.FlatMeets
import ConLecheX86.F2.Prove.Lvl.Nf.Top
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F7.ByteLit.LitStored
import ConLecheX86.F2.Prove.F7.ByteLit.LitType
import ConLecheX86.F2.Prove.F7.ByteLit.LitProj.Core
import ConLecheX86.F2.Prove.F7.ByteLit.ByteData.Core
import ConLecheX86.F2.Prove.F7.ByteLit.ReduceByte.Core
import ConLecheX86.F2.Prove.F9.CrMeets
import ConLecheX86.Check.Final
import ConLecheX86.Prove.F9.PinsC.PinMatches

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Values.F9PinsGeoM

variable [X86WP.XHost]

/-- **The one tables view keeps**: the geometry conjunct of `wTg i0` reads the tables' image only, which the makers do not change, and the hot makers' nodes are no names (`dwT_keep`). -/
theorem keep_TGM (i0 : StoreTImg) : TablesKeep2 (ConLecheX86.F2.Compose.Values.PinsCIGeo.TG i0) :=
  have hk := ConLecheX86.F2.Compose.Bridge.wTg_keep i0
  show TablesKeep2 (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) from
  { app := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
      ⟨hk.app hmk hok hok' hgr hv.1,
        ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_intern (v := .e (.app f a)) hv.2 hok hmk hgr
          (Or.inl fun _ h => by cases h)⟩
    lam := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
      ⟨hk.lam hmk hok hok' hgr hv.1,
        ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_intern (v := .e (.lam f a)) hv.2 hok hmk hgr
          (Or.inl fun _ h => by cases h)⟩
    pi := fun {_ _ _ _ _ f a _} hmk hok hok' hgr hv =>
      ⟨hk.pi hmk hok hok' hgr hv.1,
        ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_intern (v := .e (.forallE f a)) hv.2 hok hmk hgr
          (Or.inl fun _ h => by cases h)⟩ }

/-- **`st_mk_proj` at the pins' one tables view**, from its native contract: the projection arm of `subst_const0`
calls it (con-leche at the pin renames inside projections). -/
theorem projVC_TGM (i0 : StoreTImg)
    (hProj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj")) :
    (ConLecheX86.F2.Prove.F9.PinsC.SCA.mkProjVC2 (ConLecheX86.F2.Compose.Values.PinsCIGeo.TG i0)).Meets 0
      (Kraken.Labels.label! "st_mk_proj") :=
  ConLecheX86.F2.Compose.Bridge.mkVC_dw (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
    (ConLecheX86.F2.Compose.Bridge.ScaHyps.proj_of_native (ConLecheX86.F2.Compose.Bridge.genPartG i0) hProj 0)

noncomputable abbrev AWM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
    {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB) :=
  ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L

/-! ## Over the per-map restriction -/

section GeoM

open X86WP (XInfixAt)
open ConLeche ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.Arms (ArmsI ArmsIR AArgs AArgsR RecK RecOK RecOKR stO stOR AtDecl AtDeclR reducePinC reducePinCR)
open ConLecheX86.F2.Prove.F9.PinsC (PinsCI PinsCIR natOpXCR defeqDC defeqDCR)

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
  (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)

/-- It restricted to the geometry `i0`. -/
noncomputable abbrev AGM (i0 : StoreTImg) : ArmsIR := ConLecheX86.F2.Compose.Values.ArmsGeoM.armsGeoM M O L i0

theorem laws_AGM (i0 : StoreTImg) : ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.CoreLaws (AGM M O L i0).C :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem atDecl_AGM (i0 : StoreTImg) : AtDeclR (AGM M O L i0) := fun _ _ => rfl

end GeoM

end ConLecheX86.F2.Compose.Values.F9PinsGeoM
