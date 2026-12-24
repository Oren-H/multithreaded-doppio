import ConLecheX86.F2.Compose.FrPost.HcellsAtPrem

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 StoreAcc2 StoreTImg TabsZeroOK2 Grow2)
open ConLecheX86.F2.Prove.View (wT wTGeom)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St fvW Outer DG)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (PureW)
open ConLecheX86.F2.Compose.FrPost.GhostAt (OutJ qAt iniAt)
open ConLecheX86.F2.Compose.FrPost.HcellsAtPrem (gFam)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)

namespace ConLecheX86.F2.Compose.FrPost.SecondStart

section View

variable [XHost] {L2 : Lim2} {O : Outer L2}

/-- The view's image with other tables of the nodes, other units above the top and another content of the limb space. -/
def regrow (g : DG O) (img : StoreImg2) (tv : StoreTImg) (lsp : List (BitVec 64)) : DG O :=
  { g with w := { g.w with img := img, tv := tv, kept := { g.w.kept with lsp := lsp } } }

/-- **What the view says of a state stands at every image that has the same units below the top.** -/
theorem pureW_again {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {S B : BitVec 64} {σ : St L2} {g : DG O} (L : F2.Prove.View.WholeLaws L2) (h : PureW O M S B σ g)
    {img : StoreImg2} {tv : StoreTImg} {lsp : List (BitVec 64)} (hi : StoreImgOK2 σ.rs.store img) (ht : wT.ok σ.rs.store img tv) (hg : Grow2 g.w.img img) (hgt : wTGeom g.w.tv tv)
    (hl : lsp.length = g.w.kept.lsp.length) : PureW O M S B σ (regrow g img tv lsp) := by
  obtain ⟨⟨hi0, ht0, he, hh, hk⟩, hacc, hphi, hhs, hz, hctx⟩ := h
  have hs : ConLecheX86.F2.Prove.F7.StoreStep2 σ.rs.store σ.rs.store g.w.img img :=
    ConLecheX86.F2.Prove.F7.StoreStep2.mk' hg (fun h ent h1 h2 => by rw [h2] at h1; exact nomatch h1) rfl rfl rfl (ConLecheX86.Prove.View.StoreStepR.refl _)
  have hx : σ.rs.store.Ext σ.rs.store := Store.Ext.refl _
  have hk' := ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hk hi0 hx hs
  refine ⟨⟨hi, ht, L.env_step he hi0 hx hs, hh, ⟨hk'.1.krel, hk'.1.t89, hk'.1.t11, hk'.1.side, hk'.1.leqvVals, hk'.1.inst, hk'.1.walkLen, hk'.1.stamps, hk'.1.lrel, hk'.1.lbound, hk'.1.hbound,
      hk'.1.lbvLen, hk'.1.lbvFit, hk'.1.lbvOK, hk'.1.geom⟩,
      { hk'.2 with limbLen := hl.trans hk'.2.limbLen }⟩, fun ha => ?_, hphi, hhs, hz.of_geom hg.tabs hgt.2.1 hgt.2.2, hctx⟩
  obtain ⟨a1, a2, a3, a4⟩ := hacc ha
  exact ⟨a1.of_grow hg, L.tGeom_acc hgt a2, a3, a4⟩

end View

section Again

variable [XHost]

variable {a : CallArgs} {g : OutJ a} {img : StoreImg2} {vi : (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)).V.Img}
  {ids : ConLecheX86.Prove.F1.Apply.IdImg} {hi : ConLecheX86.F2.Prove.F10.HoistRoom.hoistV.Img}

end Again

end ConLecheX86.F2.Compose.FrPost.SecondStart
