import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F9.FlushInstComp
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteWalk
import ConLecheX86.F2.FlushCone.Cap16.FlushZero
import ConLecheX86.F2.FlushCone.Cap16.PromoteBvarCM
import ConLecheX86.F2.FlushCone.Cap16.PromoteDataCM
import ConLecheX86.F2.Flush.Rehash.Close2
import ConLecheX86.F2.Flush.Placed
import ConLecheX86.F2.Flush.ZeroSidePin
import ConLecheX86.F2.Prove.F9.Carried.F9
import ConLecheX86.F2.FlushCone.Cap16.PartBvarSweep
import ConLecheX86.F2.FlushCone.Cap16.BvarAccCM
import ConLecheX86.FlushCone.Cap16.PartBvarSweep
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.F2.Prove.F9.FlushIfaceR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs Parts StageV partC CellsT)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR)
open ConLecheX86.F2.Prove.F9.FlushInst (KeepW TiledW TiledW4 capViewCM theFlushCM partsThe DeclFacts2)
open ConLecheX86.Prove.Cap16 (rehashStep)
open ConLecheX86.Cap16.BvarSweep (BvarView sweepStep)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM promoteCM)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZero (ZeroStepCM zero_step_cm)
open ConLecheX86.F2.Flush.Rehash (RehashView2 M2_2)

namespace ConLecheX86.F2.Prove.Cap16.PartCompose

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (DF : DeclFacts2 L2)

/-! ## 1. The four steps' keep facts -/

/-- **The sweep keeps everything**: its step relation says the state and the layout are unchanged. -/
theorem keep_sweep (s g s' g') (h : sweepStep (bvarViewCM M F11 Front Lw L) s g s' g') :
    KeepW (capViewCM F11 Front M Lw) s g s' g' := by
  obtain ⟨rfl, rfl⟩ := h
  exact KeepW.refl _ _ _

/-- **The rehash keeps everything**, the same way. -/
theorem keep_rehash (s g s' g')
    (h : rehashStep (I := ICM M F11 Front Lw L) s g s' g') :
    KeepW (capViewCM F11 Front M Lw) s g s' g' := by
  obtain ⟨rfl, rfl⟩ := h
  exact KeepW.refl _ _ _

/-- **The promotion's step relation IS what `partsThe` asks of it** (`promoteCM = KeepW ∧ TiledW4`). -/
theorem keep_promote (s g s' g') (h : promoteCM M F11 Front Lw s g s' g') :
    KeepW (capViewCM F11 Front M Lw) s g s' g' ∧ TiledW4 (capViewCM F11 Front M Lw) s' g' := h

/-! ## 2. The parts of `theFlushCM` -/

noncomputable def partsCM (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L))
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) :
    Parts (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) :=
  partsThe M F11 Front Lw L DF
    (ConLecheX86.Cap16.BvarSweep.M1 (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L))
    (M2_2 (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L) RV)
    (ConLecheX86.F2.Prove.Cap16.Part119.M3 (bvarViewCM M F11 Front Lw L) RV
      (dataCM M F11 Front Lw L scan) (promoteCM M F11 Front Lw))
    (sweepStep (bvarViewCM M F11 Front Lw L)) (rehashStep (I := ICM M F11 Front Lw L))
    (promoteCM M F11 Front Lw)
    (ZeroStepCM (M := M) (F11 := F11) (Front := Front) (Lw := Lw))
    (keep_sweep M F11 Front Lw L) (keep_rehash M F11 Front Lw L) (keep_promote M F11 Front Lw)
    (fun _ _ _ _ h => zero_step_cm h)

/-! ## 3. The four contracts -/

theorem calleesCM {ro : _root_.Kraken.X64.Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (hclr : ConLecheX86.F2.Prove.Kept.SecondX.zrC.Meets 32 (Kraken.Labels.label! "cap_zero_rules"))
    (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L))
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (hpl : ConLecheX86.F2.Prove.Cap16.Part119.PromoLaws (theFlushCM M F11 Front Lw L DF)
      (bvarViewCM M F11 Front Lw L) RV (dataCM M F11 Front Lw L scan) (promoteCM M F11 Front Lw))
    (hwk : ConLecheX86.F2.Prove.Cap16.Part119.WalkPart (theFlushCM M F11 Front Lw L DF)
      (bvarViewCM M F11 Front Lw L) RV (dataCM M F11 Front Lw L scan) (promoteCM M F11 Front Lw))
    (hcp : ConLecheX86.F2.Flush.Promote.CapPromoteMeetsW ConLecheX86.F2.Prove.Cap16.Part119.PV)
    (hzl : ConLecheX86.F2.Prove.Cap16.PartZero.ZeroLaws (theFlushCM M F11 Front Lw L DF)
      (bvarViewCM M F11 Front Lw L) RV (dataCM M F11 Front Lw L scan) (promoteCM M F11 Front Lw)
      (ZeroStepCM (M := M) (F11 := F11) (Front := Front) (Lw := Lw))) :
    ConLecheX86.Prove.F9.Flush.Callees (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF)
      (partsCM M F11 Front Lw L DF RV scan) where
  sweep := ConLecheX86.F2.Cap16.BvarSweep.capBvarSweep_meets_f2 (ro := ro) (theFlushCM M F11 Front Lw L DF)
    (bvarViewCM M F11 Front Lw L) (ConLecheX86.F2.Prove.Cap16.PartBvarAcc.hwr_CM M F11 Front Lw L)
  rehash := ConLecheX86.F2.Flush.Rehash.capRehashClaim2_f2 (ro := ro) RV
  promote := ConLecheX86.F2.Prove.Cap16.Part119.callees_promote_M2W hpl hwk rfl rfl hcp
  zero := ConLecheX86.F2.Prove.Cap16.PartZero.callees_zero hzl
    (ConLecheX86.F2.Flush.ZeroSidePin.zero_side_meets_pw (ro := ro) rfl hclr)

/-! ## 4. The row's result -/

theorem capFlush_meets_cm {ro : _root_.Kraken.X64.Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (hclr : ConLecheX86.F2.Prove.Kept.SecondX.zrC.Meets 32 (Kraken.Labels.label! "cap_zero_rules"))
    (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L))
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (hpl : ConLecheX86.F2.Prove.Cap16.Part119.PromoLaws (theFlushCM M F11 Front Lw L DF)
      (bvarViewCM M F11 Front Lw L) RV (dataCM M F11 Front Lw L scan) (promoteCM M F11 Front Lw))
    (hwk : ConLecheX86.F2.Prove.Cap16.Part119.WalkPart (theFlushCM M F11 Front Lw L DF)
      (bvarViewCM M F11 Front Lw L) RV (dataCM M F11 Front Lw L scan) (promoteCM M F11 Front Lw))
    (hcp : ConLecheX86.F2.Flush.Promote.CapPromoteMeetsW ConLecheX86.F2.Prove.Cap16.Part119.PV)
    (hzl : ConLecheX86.F2.Prove.Cap16.PartZero.ZeroLaws (theFlushCM M F11 Front Lw L DF)
      (bvarViewCM M F11 Front Lw L) RV (dataCM M F11 Front Lw L scan) (promoteCM M F11 Front Lw)
      (ZeroStepCM (M := M) (F11 := F11) (Front := Front) (Lw := Lw))) :
    (flushCR (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF)).Meets 0
      (Kraken.Labels.label! "cap_flush") := by
  obtain ⟨kf, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Flush.Placed.inf_cap_flush
  exact ConLecheX86.F2.Prove.F9.Carried.capFlush_meets_f2 (ICM M F11 Front Lw L)
    (theFlushCM M F11 Front Lw L DF) hkf (partsCM M F11 Front Lw L DF RV scan)
    (calleesCM M F11 Front Lw L DF (ro := ro) hclr RV scan hpl hwk hcp hzl)

end

end ConLecheX86.F2.Prove.Cap16.PartCompose
