import ConLecheX86.F2.FlushCone.Cap16.PromoteInvCM
import ConLecheX86.F2.Prove.F9.FlushInstTheM
import ConLecheX86.F2.Store.PackedEdge2
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (KeepW TiledW TiledW4 capViewCM theFlushCM DeclFacts2)
open ConLecheX86.Prove.F9.FlushInst (D5Env)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr)
open ConLecheX86.F2.Prove.Cap16.Part119 (PromoData M2Pure ghost PostPure)
open ConLecheX86.F2.Flush.Promote (EnvAtBoundary2 ZoneOK2)
open ConLecheX86.Model.Cap16 (promoteRoots)
open ConLecheX86.Prove.Store (StoreImg2 GenImg StoreTImg)

namespace ConLecheX86.F2.Prove.Cap16.PartStep

/-- **The walk's tiling forgets the pads' tag bytes**: `Tiles2 st us a b` (nodes and pads with tag byte 0 in `us`)
gives `TilesS2 st a b` (nodes and pads). -/
theorem tilesS2_of_tiles2 {st : Store} {us : List (BitVec 32)} {a b : Nat}
    (h : ConLecheX86.Prove.Store.Tiles2 st us a b) : ConLecheX86.Model.Store.TilesS2 st a b := by
  induction h with
  | refl a => exact .refl a
  | node a b ent hn _ ih => exact .node a b ent hn ih
  | pad a b hodd hnone _ _ ih => exact .pad a b hodd hnone ih

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) (DF : DeclFacts2 L2)

/-- The declaration interface at the per-map whole view with the tied cap outer part. -/
noncomputable abbrev ICM := ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M (theOuterCM F11 Front M Lw) L

/-- **The promotion's step relation at `theFlushCM`** (`partsThe`'s `hpr`). -/
def promoteCM (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw)) :
    Prop :=
  KeepW (capViewCM F11 Front M Lw) s g s' g' ∧ TiledW4 (capViewCM F11 Front M Lw) s' g'

/-- **`PromoLaws.step` at `theFlushCM`.** -/
theorem step_cm (hD5 : D5Env) (W : BvarView (ICM M F11 Front Lw L))
    (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W) (D : PromoData (ICM M F11 Front Lw L))
    (wOf : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → StoreImg2 → StoreTImg →
      ConLecheX86.Prove.Env.EnvImg → Store → ConLecheX86.F2.Prove.View.WholeImg)
    (hafter : ∀ S B s g img2 vi2 e2 st2 rho, D.after S B s g img2 vi2 e2 st2 rho =
      (afterSt s g.o.2.promoTop.toNat st2 rho, afterG g (wOf S B s g img2 vi2 e2 st2) st2.top))
    (hst : ∀ s : St L2, W.store s = s.rs.store)
    (hpt : ∀ S B s g, RV.pt S B s g = g.o.2.promoTop.toNat)
    (hsb : ∀ S B s g, (W.scr S B s g).toNat = g.o.2.scrBase.toNat)
    (hfe : ∀ S B s g, (D.fe S B s g).base = s.env)
    (he : ∀ S B s g, D.e S B s g = g.w.env)
    (hwenv : ∀ S B s g img2 vi2 e2 st2, (wOf S B s g img2 vi2 e2 st2).env = e2)
    (hwhs : ∀ S B s g img2 vi2 e2 st2, (wOf S B s g img2 vi2 e2 st2).hs = g.w.hs)
    (hwimg : ∀ S B s g img2 vi2 e2 st2, (wOf S B s g img2 vi2 e2 st2).img = img2)
    (hscan_after : ∀ S B s g img' g' lo img2 vi2 e2 st2 rho, (theFlushCM M F11 Front Lw L DF).Tiled s g →
      (ICM M F11 Front Lw L).Inv s g → M2Pure W RV S B s g img' g' →
      PostPure S (ghost W RV D S B s g img' g' lo) img2 vi2 e2 st2 rho →
      ConLecheX86.F2.Prove.F9.FlushInst.ScanBelow (afterSt s g.o.2.promoTop.toNat st2 rho) e2 e2.et
        g.o.2.scrBase.toNat)
    (hargs : ∀ S B s g img' g' lo, (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) (W.scr S B s g).toNat →
      M2Pure W RV S B s g img' g' →
      EnvAtBoundary2 (ghost W RV D S B s g img' g' lo) ∧ ZoneOK2 (ghost W RV D S B s g img' g' lo)) :
    ∀ S B s g img' g' lo img2 vi2 e2 st2 rho, (theFlushCM M F11 Front Lw L DF).Tiled s g →
      (ICM M F11 Front Lw L).Inv s g →
      BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) (W.scr S B s g).toNat →
      M2Pure W RV S B s g img' g' → (ICM M F11 Front Lw L).LoOK g lo →
      PostPure S (ghost W RV D S B s g img' g' lo) img2 vi2 e2 st2 rho →
      promoteCM M F11 Front Lw s g (D.after S B s g img2 vi2 e2 st2 rho).1
          (D.after S B s g img2 vi2 e2 st2 rho).2 ∧
        (ICM M F11 Front Lw L).LoOK (D.after S B s g img2 vi2 e2 st2 rho).2 lo := by
  intro S B s g img' g' lo img2 vi2 e2 st2 rho hT hI hBO hM hLo hP
  obtain ⟨hEB, hZ⟩ := hargs S B s g img' g' lo hT hI hBO hM
  have hwf : s.core.store.WF := by
    have h0 := hZ.wf
    simp only [ghost] at h0
    rw [hst s] at h0
    exact h0
  have hzone : D.pl S B s g ≤ g.o.2.scrBase.toNat := by
    have h0 := hZ.below_scratch
    simp only [ghost, hsb] at h0
    exact h0
  have hroots : ∀ r, promoteRoots s.env.consts.toList s.env.tables.toList r → r < g.o.2.scrBase.toNat →
      r < g.o.2.promoTop.toNat := by
    rintro r (⟨c, hc, hr⟩ | ⟨tb, htb, hr⟩) hlt
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
      rw [Array.getElem?_toList] at hk
      have h0 := hEB.low_split k c (by simp only [ghost, hfe]; exact hk) r hr (by simp only [ghost, hsb]; exact hlt)
      simpa only [ghost, hpt] using h0
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp htb
      rw [Array.getElem?_toList] at hk
      have h0 := hEB.low_split_tab k tb (by simp only [ghost, hfe]; exact hk) r hr
        (by simp only [ghost, hsb]; exact hlt)
      simpa only [ghost, hpt] using h0
  have hscA := hscan_after S B s g img' g' lo img2 vi2 e2 st2 rho hT hI hM hP
  obtain ⟨hden, hspec, hrep, hgeo, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hA3, hpk, hcp, hsok, -⟩ := hP
  simp only [ghost, hpt, hsb, hfe] at hden hspec hA3
  have h1 : (wOf S B s g img2 vi2 e2 st2).env = e2 := hwenv S B s g img2 vi2 e2 st2
  have hetle : (wOf S B s g img2 vi2 e2 st2).env.et ≤ (wOf S B s g img2 vi2 e2 st2).env.ews.length := by
    rw [h1]; exact hrep.et_le
  have hscA' : ConLecheX86.F2.Prove.F9.FlushInst.ScanBelow (afterSt s g.o.2.promoTop.toNat st2 rho)
      (wOf S B s g img2 vi2 e2 st2).env (wOf S B s g img2 vi2 e2 st2).env.et g.o.2.scrBase.toNat := by
    rw [h1]; exact hscA
  have hgeo' : ConLecheX86.Prove.Env.EnvGeom g.w.env (wOf S B s g img2 vi2 e2 st2).env := by
    have h2 : D.e S B s g = g.w.env := he S B s g
    have h3 : ConLecheX86.Prove.Env.EnvGeom (D.e S B s g) e2 := by simpa only [ghost] using hgeo
    rw [h1, ← h2]
    exact h3
  have hnames : ∀ (k : Nat) (c : ConLecheX86.Model.CInfoH),
      (afterSt s g.o.2.promoTop.toNat st2 rho).env.consts[k]? = some c → c.cv.name < st2.top := by
    intro k c hc
    exact hspec.persistent_c c (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hc)) _
      (ConLecheX86.Prove.F9.FlushInst.cv_name_mem_hs c)
  have hoff : ∀ (k o : Nat), (wOf S B s g img2 vi2 e2 st2).env.off[k]? = some o →
      o < (wOf S B s g img2 vi2 e2 st2).env.et := by
    rw [h1]; exact fun k o ho => ConLecheX86.F2.Prove.F9.FlushInst.off_lt_et hrep ho
  have hlow := hspec.low
  rw [hst s] at hlow hden hA3
  rw [hafter]
  refine ⟨?_, hLo⟩
  exact promote_step_cm hD5 hT hwf hspec.wf hlow hspec.grows hspec.top_le hzone (tilesS2_of_tiles2 hpk) hden
    (fun c hc x hx => Or.inl ⟨c, hc, hx⟩) (fun t ht x hx => Or.inr ⟨t, ht, hx⟩) hroots hA3 hgeo' hetle hscA' hnames hoff
    (hwhs S B s g img2 vi2 e2 st2)
    (by rw [hwimg S B s g img2 vi2 e2 st2]; exact ConLecheX86.F2.Store.PackedEdge.topEdgeZ2_of_tiled hsok.wf2 hpk)
    (by rw [hwimg S B s g img2 vi2 e2 st2]; exact ConLecheX86.Model.Store.PadsBelow.of_tiled hsok.wf2 hpk (Nat.le_refl _))
    (hsok.behind.room.mono (by rw [hsok.arena.len, hcp]; exact hzone))
    (by rw [hwimg S B s g img2 vi2 e2 st2]; exact Nat.le_trans hsok.floor (Nat.le_of_eq hsok.top))

end

end ConLecheX86.F2.Prove.Cap16.PartStep
