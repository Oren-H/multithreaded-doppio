import ConLecheX86.F2.Prove.F9.FlushInstCapMW
import ConLecheX86.F2.Prove.F9.ClCheckCapAcceptT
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

def FlTheCM (σ : St L2) (g : DG (theOuterCM F11 Front M Lw)) (σ' : St L2) (g' : DG (theOuterCM F11 Front M Lw)) :
    Prop :=
  FlMoveW (capViewCM F11 Front M Lw) σ g σ' g' ∧ ConLecheX86.F2.Prove.F9.ClCheckCap.FlSemW σ σ'

def theFlushCM (DF : DeclFacts2 L2) :
    ConLecheX86.Prove.F9.Flush.FlushI
      (F2.Prove.F9.IfaceWholeM.ifaceWholeR M (theOuterCM F11 Front M Lw) L) :=
  flushWCM M F11 Front Lw L DF (FlTheCM M F11 Front Lw) (fun _ _ _ _ h => h.1)

theorem theFlushCM_keep (DF : DeclFacts2 L2) :
    ConLecheX86.F2.Prove.F9.ClCheckCap.FlushKeepF M (theOuterCM F11 Front M Lw) L
      (theFlushCM M F11 Front Lw L DF) := by
  intro σ g σ' g' hI hfl
  have hfl' : FlTheCM M F11 Front Lw σ g σ' g' := hfl
  obtain ⟨hst, hsem⟩ := hfl'
  obtain ⟨hI', henv, hpins⟩ := hsem.2 hI
  refine ⟨hI', henv, hpins, fun y hy => ?_⟩
  have hy' : LiveFW (capViewCM F11 Front M Lw) σ g y := hy
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hy'.1.1
  rcases hst with hst | hst
  · have hD' := ConLecheX86.Prove.F9.FlushInst.decD_kept hst.2.1 (fun h hm => by simpa using hy'.2 h hm) hD
    rw [hD, hD']
  · exact hst.elim (P := fun s _ => (s.core.store.decD y).getD ConLecheX86.Link.dummyDecl = (σ.core.store.decD y).getD ConLecheX86.Link.dummyDecl) fun _ _ => rfl

end

end ConLecheX86.F2.Prove.F9.FlushInst
