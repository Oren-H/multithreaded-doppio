import ConLecheX86.F2.FlushCone.Cap16.PromoteLawCM
import ConLecheX86.F2.FlushCone.Prove.Cap16.PartRehashLawsCM
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM theFlushCM DeclFacts2)
open ConLecheX86.Prove.F9.FlushInst (D5Env)
open ConLecheX86.F2.Prove.Cap16.Part119 (PromoData M2Pure ghost PostPure)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM promoteCM afterSt afterG step_cm)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.F2.Prove.Cap16.RehashLawsCM (rvCM rvCM_ok)
open ConLecheX86.F2.Flush.Promote (EnvAtBoundary2 ZoneOK2)
open ConLecheX86.Prove.Cap16 (PromoTopCell)
open ConLecheX86.Cap16.BvarSweep (BvarOKBelow sweepScr)

namespace ConLecheX86.F2.Prove.Cap16.StepAt

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (DF : DeclFacts2 L2)

/-- `step_cm`'s `hst` at `bvarViewCM`. -/
theorem hst_cm : ∀ s : St L2, (bvarViewCM M F11 Front Lw L).store s = s.rs.store := fun _ => rfl

/-- `step_cm`'s `hsb` at `bvarViewCM`. -/
theorem hsb_cm : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
    ((bvarViewCM M F11 Front Lw L).scr S B s g).toNat = g.o.2.scrBase.toNat := fun _ _ _ _ => rfl

theorem hpt_top_cm : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (theFlushCM M F11 Front Lw L DF).Tiled s g →
    (ICM M F11 Front Lw L).Inv s g → g.o.2.promoTop.toNat ≤ s.core.store.top := by
  intro s g hT _
  have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
  exact Nat.le_trans hT'.pt_sb hT'.sb_top

/-- `step_cm`'s `hpt` at `rvCM`. -/
theorem hpt_cm (VT : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → SepProp)
    (v_tab : ∀ S B s g, (bvarViewCM M F11 Front Lw L).VR S B s g =
      (StoreCells2 B S g.w.img ∗ GenCells S g.w.tv.gen ∗ PromoTopCell S g.o.2.promoTop.toNat ∗ VT S B s g))
    (hpads : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (theFlushCM M F11 Front Lw L DF).Tiled s g →
      (ICM M F11 Front Lw L).Inv s g → ConLecheX86.Model.Store.EdgeZAt s.core.store g.w.img.us g.o.2.promoTop.toNat) :
    ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      (rvCM_ok M F11 Front Lw L DF VT v_tab (hpt_top_cm M F11 Front Lw L DF) hpads).pt S B s g =
        g.o.2.promoTop.toNat := fun _ _ _ _ => rfl

/-- **`PromoLaws.step` at `theFlushCM`, `bvarViewCM` and `rvCM`.** -/
theorem step_cm_at (hD5 : D5Env)
    (VT : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → SepProp)
    (v_tab : ∀ S B s g, (bvarViewCM M F11 Front Lw L).VR S B s g =
      (StoreCells2 B S g.w.img ∗ GenCells S g.w.tv.gen ∗ PromoTopCell S g.o.2.promoTop.toNat ∗ VT S B s g))
    (hpads : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (theFlushCM M F11 Front Lw L DF).Tiled s g →
      (ICM M F11 Front Lw L).Inv s g → ConLecheX86.Model.Store.EdgeZAt s.core.store g.w.img.us g.o.2.promoTop.toNat)
    (D : PromoData (ICM M F11 Front Lw L))
    (wOf : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → StoreImg2 → StoreTImg →
      ConLecheX86.Prove.Env.EnvImg → Store → ConLecheX86.F2.Prove.View.WholeImg)
    (hafter : ∀ S B s g img2 vi2 e2 st2 rho, D.after S B s g img2 vi2 e2 st2 rho =
      (afterSt s g.o.2.promoTop.toNat st2 rho, afterG g (wOf S B s g img2 vi2 e2 st2) st2.top))
    (hfe : ∀ S B s g, (D.fe S B s g).base = s.env)
    (he : ∀ S B s g, D.e S B s g = g.w.env)
    (hwenv : ∀ S B s g img2 vi2 e2 st2, (wOf S B s g img2 vi2 e2 st2).env = e2)
    (hwhs : ∀ S B s g img2 vi2 e2 st2, (wOf S B s g img2 vi2 e2 st2).hs = g.w.hs)
    (hwimg : ∀ S B s g img2 vi2 e2 st2, (wOf S B s g img2 vi2 e2 st2).img = img2)
    (hscan_after : ∀ S B s g img' g' lo img2 vi2 e2 st2 rho, (theFlushCM M F11 Front Lw L DF).Tiled s g →
      (ICM M F11 Front Lw L).Inv s g →
      M2Pure (bvarViewCM M F11 Front Lw L)
        (rvCM_ok M F11 Front Lw L DF VT v_tab (hpt_top_cm M F11 Front Lw L DF) hpads) S B s g img' g' →
      PostPure S (ghost (bvarViewCM M F11 Front Lw L)
        (rvCM_ok M F11 Front Lw L DF VT v_tab (hpt_top_cm M F11 Front Lw L DF) hpads) D S B s g img' g' lo)
        img2 vi2 e2 st2 rho →
      ConLecheX86.F2.Prove.F9.FlushInst.ScanBelow (afterSt s g.o.2.promoTop.toNat st2 rho) e2 e2.et
        g.o.2.scrBase.toNat)
    (hargs : ∀ S B s g img' g' lo, (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      BvarOKBelow ((bvarViewCM M F11 Front Lw L).store s)
        (sweepScr ((bvarViewCM M F11 Front Lw L).bv S B s g) ((bvarViewCM M F11 Front Lw L).scr S B s g).toNat)
        ((bvarViewCM M F11 Front Lw L).scr S B s g).toNat →
      M2Pure (bvarViewCM M F11 Front Lw L)
        (rvCM_ok M F11 Front Lw L DF VT v_tab (hpt_top_cm M F11 Front Lw L DF) hpads) S B s g img' g' →
      EnvAtBoundary2 (ghost (bvarViewCM M F11 Front Lw L)
          (rvCM_ok M F11 Front Lw L DF VT v_tab (hpt_top_cm M F11 Front Lw L DF) hpads) D S B s g img' g' lo) ∧
        ZoneOK2 (ghost (bvarViewCM M F11 Front Lw L)
          (rvCM_ok M F11 Front Lw L DF VT v_tab (hpt_top_cm M F11 Front Lw L DF) hpads) D S B s g img' g' lo)) :
    ∀ S B s g img' g' lo img2 vi2 e2 st2 rho, (theFlushCM M F11 Front Lw L DF).Tiled s g →
      (ICM M F11 Front Lw L).Inv s g →
      BvarOKBelow ((bvarViewCM M F11 Front Lw L).store s)
        (sweepScr ((bvarViewCM M F11 Front Lw L).bv S B s g) ((bvarViewCM M F11 Front Lw L).scr S B s g).toNat)
        ((bvarViewCM M F11 Front Lw L).scr S B s g).toNat →
      M2Pure (bvarViewCM M F11 Front Lw L)
        (rvCM_ok M F11 Front Lw L DF VT v_tab (hpt_top_cm M F11 Front Lw L DF) hpads) S B s g img' g' →
      (ICM M F11 Front Lw L).LoOK g lo →
      PostPure S (ghost (bvarViewCM M F11 Front Lw L)
        (rvCM_ok M F11 Front Lw L DF VT v_tab (hpt_top_cm M F11 Front Lw L DF) hpads) D S B s g img' g' lo)
        img2 vi2 e2 st2 rho →
      promoteCM M F11 Front Lw s g (D.after S B s g img2 vi2 e2 st2 rho).1
          (D.after S B s g img2 vi2 e2 st2 rho).2 ∧
        (ICM M F11 Front Lw L).LoOK (D.after S B s g img2 vi2 e2 st2 rho).2 lo :=
  step_cm M F11 Front Lw L DF hD5 (bvarViewCM M F11 Front Lw L)
    (rvCM_ok M F11 Front Lw L DF VT v_tab (hpt_top_cm M F11 Front Lw L DF) hpads) D wOf hafter
    (hst_cm M F11 Front Lw L) (hpt_cm M F11 Front Lw L DF VT v_tab hpads) (hsb_cm M F11 Front Lw L) hfe he hwenv
    hwhs hwimg hscan_after hargs

end

end ConLecheX86.F2.Prove.Cap16.StepAt
