import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Makers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge

variable [XHost]

/-- **The bvar part of `wTg i0`**: `bvarPartT`, and the geometry kept. -/
def bvarPartG (i0 : StoreTImg) : ConLecheX86.F2.Compose.Bridge.B11.BvarPart (wTg i0) where
  bv i := i.bv
  fr S i := GenCells S i.gen
  cells _ _ := entails_refl _
  ok h := h.1.1
  acc h := h.1
  upd i b := { i with bv := b }
  upd_cells _ _ _ := entails_refl _
  made hok hso hint hso' hb' hbb hgr hpz :=
    ⟨ConLecheX86.F2.Compose.Bridge.B11.bvarPartT.made hok.1 hso hint hso' hb' hbb hgr hpz, hbb.trans hok.2.1,
      hok.2.2.1, hok.2.2.2⟩
  upd_acc {S _ _} hacc hbb := ConLecheX86.F2.Compose.Bridge.B11.bvarPartT.upd_acc (S := S) hacc hbb

/-- **The walks' callees at `freshT (dwT (wTg i0)) st0`**, from the makers' natives. -/
theorem walkCallees_wk (i0 : StoreTImg) (st0 : Store) {dm : Nat}
    (app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (bvar : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (letE : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
    (proj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hdm : dm < 2 ^ 32) :
    ConLecheX86.F2.Prove.Walk.Callees (freshT (dwT (wTg i0)) st0) dm :=
  Walk.Callees.fresh (Walk.Callees.dw app lam pi (wTg_keep i0)
    (ConLecheX86.F2.Compose.Bridge.B11.mkBVarVC_of_native (bvarPartG i0) bvar)
    (ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native (genPartG i0) letE)
    (ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native (genPartG i0) proj) wrap hdm) st0

end ConLecheX86.F2.Compose.Bridge
