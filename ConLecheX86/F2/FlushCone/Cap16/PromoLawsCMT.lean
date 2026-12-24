import ConLecheX86.F2.FlushCone.Cap16.PromoteDataCM
import ConLecheX86.F2.FlushCone.Prove.Cap16.RehashVVT
import ConLecheX86.F2.FlushCone.Cap16.StepCMAt
import ConLecheX86.FlushCone.Cap16.PromoteEnvD5
import ConLecheX86.F2.FlushCone.Cap16.PromoArgsInst
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.Part119 (PromoLaws M2Pure ghost PostPure)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM promoteCM)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.F2.Prove.Cap16.ViewCM (vtCM v_tab_CM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM wOfCM dataCM_vq dataCM_lim_ok dataCM_acc dataCM_after dataCM_fe)
open ConLecheX86.F2.Prove.Cap16.PartLaws (VTCM PadsCM rvC ScanAfterCM scanAfterCM_ok)
open ConLecheX86.F2.Flush.Promote (BeforeRehash2 ZoneOK2 EnvAtBoundary2 CutStoreOK2)
open ConLecheX86.Cap16.BvarSweep (BvarOKBelow sweepScr)

namespace ConLecheX86.F2.Prove.Cap16.PartLaws

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (DF : DeclFacts2 L2)

abbrev ArgsCM (hpads : PadsCM M F11 Front Lw L DF)
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) : Prop :=
  ∀ S B s g img' g' lo, (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
    M2Pure (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads) S B s g img' g' →
    BeforeRehash2 (ghost (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads)
        (dataCM M F11 Front Lw L scan) S B s g img' g' lo) ∧
      ZoneOK2 (ghost (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads)
        (dataCM M F11 Front Lw L scan) S B s g img' g' lo) ∧
      EnvAtBoundary2 (ghost (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads)
        (dataCM M F11 Front Lw L scan) S B s g img' g' lo) ∧
      CutStoreOK2 (ghost (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads)
        (dataCM M F11 Front Lw L scan) S B s g img' g' lo) ∧
      ArenaOK2 ((bvarViewCM M F11 Front Lw L).store s) img'.us ∧
      PayloadOK2 ((bvarViewCM M F11 Front Lw L).store s) img'.us ∧
      LitResOK ((bvarViewCM M F11 Front Lw L).store s) ((dataCM M F11 Front Lw L scan).lr S B s g)

/-- **`PromoLaws` at the concrete data**, from the rest's re-split `hvt`, the scan facts after the promotion
`hscA` and the argument groups `hargs`. -/
theorem promoLaws_cm (hpads : PadsCM M F11 Front Lw L DF)
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (hvt : ∀ S B s g, (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      vtCM M F11 Front Lw S B s g ⊢ VTCM M F11 Front Lw L scan S B s g)
    (hscA : ScanAfterCM M F11 Front Lw L DF hpads scan)
    (hargs : ArgsCM M F11 Front Lw L DF hpads scan) :
    PromoLaws (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L)
      (rvC M F11 Front Lw L DF hpads) (dataCM M F11 Front Lw L scan)
      (promoteCM M F11 Front Lw) where
  v_vt := hvt
  vq := dataCM_vq M F11 Front Lw L scan
  args S B s g img' g' lo hT hI _hBO hM := hargs S B s g img' g' lo hT hI hM
  lim_ok := dataCM_lim_ok M F11 Front Lw L scan
  acc := dataCM_acc M F11 Front Lw L scan (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl)
  step := ConLecheX86.F2.Prove.Cap16.StepAt.step_cm_at M F11 Front Lw L DF ConLecheX86.Prove.Cap16.EnvD5.d5Env
    (vtCM M F11 Front Lw) (v_tab_CM M F11 Front Lw L) hpads
    (dataCM M F11 Front Lw L scan) (wOfCM M F11 Front Lw) (dataCM_after M F11 Front Lw L scan)
    (dataCM_fe M F11 Front Lw L scan) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl) hscA
    (fun S B s g img' g' lo hT hI _ hM =>
      let h := hargs S B s g img' g' lo hT hI hM
      ⟨h.2.2.1, h.2.1⟩)

theorem promoLaws_cm_ent (hpads : PadsCM M F11 Front Lw L DF)
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (hvt : ∀ S B s g, (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      vtCM M F11 Front Lw S B s g ⊢ VTCM M F11 Front Lw L scan S B s g)
    (hss : ∀ S B s g, scan S B s g = (g.o.2.envScan - g.w.env.eb).toNat / 8)
    (hscA : ScanAfterCM M F11 Front Lw L DF hpads scan)
    (hent : ∀ S B s g img' g' lo, (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      M2Pure (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads) S B s g img' g' →
      ConLecheX86.F2.Prove.Cap16.PromoArgsInst.EntryArgsCM
        (ghost (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads)
          (dataCM M F11 Front Lw L scan) S B s g img' g' lo)) :
    PromoLaws (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L)
      (rvC M F11 Front Lw L DF hpads) (dataCM M F11 Front Lw L scan)
      (promoteCM M F11 Front Lw) :=
  promoLaws_cm M F11 Front Lw L DF hpads scan hvt hscA
    (fun S B s g img' g' lo hT hI hM =>
      ConLecheX86.F2.Prove.Cap16.PromoArgsInst.args_at M F11 Front Lw L DF (dataCM M F11 Front Lw L scan)
        (vtCM M F11 Front Lw) (v_tab_CM M F11 Front Lw L) (ConLecheX86.F2.Prove.Cap16.hpt_CM M F11 Front Lw L DF)
        hpads (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hss hent
        S B s g img' g' lo hT hI
        (ConLecheX86.Cap16.BvarSweep.bvarOKBelow_M1 (bvarViewCM M F11 Front Lw L) S B s g hI) hM)

end

end ConLecheX86.F2.Prove.Cap16.PartLaws

namespace ConLecheX86.F2.Prove.Cap16.LawsT

open ConLecheX86.F2.Prove.Cap16.PartLaws (ArgsCM promoLaws_cm promoLaws_cm_ent)

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat)

/-- **The scan mark read off the cap ghost**: `(S_ENV_SCAN - eb) / 8` (`FlushInst.scanW` at `capViewCM`). -/
def scanT : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat :=
  fun _ _ _ g => (g.o.2.envScan - g.w.env.eb).toNat / 8

end

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (DF : DeclFacts2 L2)

theorem promoLaws_cmT (hpads : PadsCM M F11 Front Lw L DF)
    (hgate : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) img' g',
      (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      M2Pure (bvarViewCM M F11 Front Lw L) (rvC M F11 Front Lw L DF hpads) S B s g img' g' →
      ConLecheX86.Prove.Cap16.EnvGate.EnvFactsG s.env g.w.env g.o.2.scrBase.toNat) :
    PromoLaws (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L)
      (rvC M F11 Front Lw L DF hpads) (dataCM M F11 Front Lw L (scanT M F11 Front Lw))
      (promoteCM M F11 Front Lw) :=
  promoLaws_cm_ent M F11 Front Lw L DF hpads (scanT M F11 Front Lw)
    (ConLecheX86.F2.Prove.Cap16.ViewCM.v_vt_CM_T M F11 Front Lw L DF) (fun _ _ _ _ => rfl)
    (scanAfterCM_ok M F11 Front Lw L DF hpads (scanT M F11 Front Lw))
    (fun S B s g img' g' _lo hT hI hM =>
      ⟨fun h ha hb => ConLecheX86.F2.Prove.F9.FlushInst.TiledB.z_empty
          (C := ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Lw) (ConLecheX86.F2.Prove.F9.FlushInst.TiledW.toTiledB hT) h ha hb,
        hgate S B s g img' g' hT hI hM⟩)

end

end ConLecheX86.F2.Prove.Cap16.LawsT
