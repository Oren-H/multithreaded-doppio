import ConLecheX86.F2.Prove.F9.FlushInstComp0
import ConLecheX86.F2.Prove.F9.FlushInstTheM
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)

namespace ConLecheX86.F2.Prove.F9.FlushInst

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **The parts of `theFlushCM`** from the four stage views and four step relations: sweep, rehash and
promotion keep (`KeepW`), the promotion ends tiled, and the zero step keeps and keeps the tiling. -/
def partsThe (DF : DeclFacts2 L2)
    (M1 M2 M3 : ConLecheX86.Prove.F9.Flush.StageV
      (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M (theOuterCM F11 Front M Lw) L))
    (sweep rehash promote zero : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop)
    (hsw : ∀ s g s' g', sweep s g s' g' → KeepW (capViewCM F11 Front M Lw) s g s' g')
    (hre : ∀ s g s' g', rehash s g s' g' → KeepW (capViewCM F11 Front M Lw) s g s' g')
    (hpr : ∀ s g s' g', promote s g s' g' →
      KeepW (capViewCM F11 Front M Lw) s g s' g' ∧ TiledW4 (capViewCM F11 Front M Lw) s' g')
    (hze : ∀ s g s' g', zero s g s' g' → KeepW (capViewCM F11 Front M Lw) s g s' g' ∧
      (TiledW4 (capViewCM F11 Front M Lw) s g → TiledW (capViewCM F11 Front M Lw) s' g')) :
    ConLecheX86.Prove.F9.Flush.Parts
      (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M (theOuterCM F11 Front M Lw) L)
      (theFlushCM M F11 Front Lw L DF) where
  M1 := M1
  M2 := M2
  M3 := M3
  sweep := sweep
  rehash := rehash
  promote := promote
  zero := zero
  comp s g s1 g1 s2 g2 s3 g3 s' g' h0 h1 h2 h3 := by
    have kp := hpr _ _ _ _ h2
    have kz := hze _ _ _ _ h3
    have k := (((hsw _ _ _ _ h0).trans _ (hre _ _ _ _ h1)).trans _ kp.1).trans _ kz.1
    show FlTheCM M F11 Front Lw s g s' g'
    exact (flStoreW_of_keep _ k (kz.2 kp.2)).imp_left Or.inl

end

end ConLecheX86.F2.Prove.F9.FlushInst
