import ConLecheX86.F2.FlushCone.Cap16.ZeroAfterView
import ConLecheX86.F2.FlushCone.Cap16.EnvRetop
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)

namespace ConLecheX86.F2.Prove.Cap16.PartZavEnv

open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure zeroSt)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf)
open ConLecheX86.F2.Prove.Cap16.EnvRetop207 (envOKW_zeroSt hOKW_zeroSt)

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}

def EnvAtPromoted (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) : Prop :=
  ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw)) (w : M3W (ICM M F11 Front Lw L)),
    M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w →
    ConLecheX86.F2.Prove.View.wEnvOK (fvW s') s'.core.store w.img2 g'.w.env ∧
      ConLecheX86.Prove.View.hOKW (fvW s') s'.core.store g'.w.hs ∧
      (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B → ConLecheX86.F2.Prove.View.wEnvAcc S B g'.w.env)

/-- **The units after the zero step agree with `w.img2`'s below any index inside `w.img2.us`**: the image
after is `w.img2.us ++ ...` (`gzOf_img_ws`, `rfl`), so a unit of the prefix is the old unit itself. -/
theorem ws_agree_below (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64))
    (j : Nat) (dflt : BitVec 32) (hj : j < w.img2.us.length) :
    (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us.getD j dflt = w.img2.us.getD j dflt := by
  rw [ConLecheX86.F2.Prove.Cap16.PartZeroCM.gzOf_img_ws]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem zavEnv (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (hB : EnvAtPromoted M F11 Front Lw L W DF (RV := RV) (promote := promote) scan) :
    ConLecheX86.F2.Prove.Cap16.ZeroAfter.ZavEnv M F11 Front Lw L W DF (RV := RV) (promote := promote)
      scan := by
  intro S B d s' g' w gw aw hpre
  obtain ⟨henv, hh, hacc⟩ := hB S B s' g' w hpre.2.2.1
  have hsi : StoreImgOK2 w.st2 w.img2 := hpre.2.2.2.2.2.1
  have hs' := congrArg Prod.fst (hpre.2.2.1).2.1
  simp only at hs'
  subst hs'
  have hlen : w.st2.top ≤ w.img2.us.length := by
    rw [hsi.arena.len]
    exact hsi.wf.top_le
  refine ⟨?_, ?_, fun hA => hacc hA⟩
  · exact envOKW_zeroSt henv hsi.wf2 _ _
      (fun j dd hj => ws_agree_below M F11 Front Lw L S B d _ g' w gw aw j dd
        (Nat.lt_of_lt_of_le hj hlen))
  · exact hOKW_zeroSt hh hsi.wf _ _

end

end ConLecheX86.F2.Prove.Cap16.PartZavEnv
