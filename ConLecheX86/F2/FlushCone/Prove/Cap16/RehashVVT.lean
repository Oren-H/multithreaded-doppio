import ConLecheX86.F2.FlushCone.Cap16.PromoLawsCM
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open X86WP.Heap SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.PartLaws (VTCM)
open ConLecheX86.F2.Prove.Cap16.ViewCM (vtCM)
open ConLecheX86.Model.Layout (S_PROMO_LIMIT S_ENV_SCAN)

set_option maxRecDepth 8000

namespace ConLecheX86.F2.Prove.Cap16.ViewCM

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB) (DF : DeclFacts2 L2)

/-- **`v_vt` at this instance**, given that the scan-mark word is the address `dataCM`'s `ss` names. -/
theorem v_vt_CM (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (hscan : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      (theFlushCM M F11 Front Lw L DF).Tiled s g →
        g.o.2.envScan = g.w.env.eb + BitVec.ofNat 64 (8 * scan S B s g)) :
    ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
        vtCM M F11 Front Lw S B s g ⊢ VTCM M F11 Front Lw L scan S B s g := by
  intro S B s g hT _
  have hpl : BitVec.ofNat 64 g.o.2.promoLimit.toNat = g.o.2.promoLimit :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt g.o.2.promoLimit.isLt])
  simp only [vtCM, VTCM,
    ConLecheX86.F2.Prove.Cap16.DataCM.VPCM, ConLecheX86.F2.Prove.Cap16.DataCM.capRest,
    ConLecheX86.F2.Prove.Cap16.DataCM.keptRestW, ConLecheX86.F2.Prove.Cap16.DataCM.dataCM,
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.Prove.F7.KnotWords,
    ConLecheX86.Prove.Env.EnvCells, ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR,
    ConLecheX86.Prove.Cap16.ScanCell, ConLecheX86.F2.Prove.F9.IfaceWhole.topW, ConLecheX86.Prove.F9.IfaceWhole.topW,
    ConLecheX86.Prove.Cap16.O_PROMO_LIMIT, ConLecheX86.Prove.Cap16.O_ENV_SCAN,
    S_PROMO_LIMIT, S_ENV_SCAN]
  rw [hpl, hscan S B s g hT]
  exact Entails.of_eq (by ac_rfl)

/-- **`v_vt` with no premise left**, at the scan mark read off the cap ghost: the form
`PromoLaws.v_vt` takes. -/
theorem v_vt_CM_T :
    ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
        vtCM M F11 Front Lw S B s g ⊢
          VTCM M F11 Front Lw L (fun _ _ _ g => (g.o.2.envScan - g.w.env.eb).toNat / 8) S B s g :=
  v_vt_CM M F11 Front Lw L DF _
    (fun _ _ _ _ hT => ConLecheX86.F2.Prove.F9.FlushInst.TiledW.es_eq _ hT)

end

end ConLecheX86.F2.Prove.Cap16.ViewCM
