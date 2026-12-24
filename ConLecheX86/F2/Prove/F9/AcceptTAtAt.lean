import ConLecheX86.F2.Prove.Head.KnotLinkB
import ConLecheX86.F2.Prove.Head.KnotLaw
import ConLecheX86.F2.M4a.FrontLinks
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.ClCheckCapAcceptT
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.F2.Prove.F9.RetopLink
import ConLecheX86.F2.Prove.F9.IfaceWholeAt
import ConLecheX86.Prove.F9.ClCheckCapAcceptT
import ConLecheX86.Prove.F9.IfaceWholeM
import ConLecheX86.M4a.ModelAt
import ConLecheX86.Prove.F0.LayoutMapInit
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeAtR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R
import ConLecheX86.Hand.F2.Prove.F9.RetopLinkR

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Arms ConLecheX86.Link
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Prove.F9.AcceptTAtAt

noncomputable abbrev viewsM3RAt (L2 : Lim2) (rd : ConLecheX86.Model.Parse.LineReader)
    (room : ConLecheX86.Model.Parse.Room) (cap : Nat) (preB : ByteArray)
    (init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS) :
    Views (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB init) :=
  theViewsRF2 (knotCoreF2 L2 (knotBodiesF2 L2))
    (theColdF2 (knotCoreF2 L2 (knotBodiesF2 L2)) (thePinArmsF2 (knotCoreF2 L2 (knotBodiesF2 L2))))
    (indArmHRF2 (knotCoreF2 L2 (knotBodiesF2 L2))
      (theColdF2 (knotCoreF2 L2 (knotBodiesF2 L2)) (thePinArmsF2 (knotCoreF2 L2 (knotBodiesF2 L2)))))
    (frontHF2 (knotCoreF2 L2 (knotBodiesF2 L2)) rd room cap preB ConLecheX86.Model.Prep.prepH init) (KOKB false)

theorem linksM3RAt (L2 : Lim2) {rd : ConLecheX86.Model.Parse.LineReader}
    (hrd : ConLecheX86.Link.Renum.ReaderLinks rd) {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32)
    {init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS}
    (hinitS : ∀ n st, (knotCoreF2 L2 (knotBodiesF2 L2)).store (init n st) = st)
    (hinit : InitOK (knotCoreF2 L2 (knotBodiesF2 L2)) (KOKB false) init) :
    Links (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB init) (viewsM3RAt L2 rd room cap preB init) := by
  have hC := knotCore_specF2 L2 (b := false) (ConLecheX86.F2.Prove.Head.knotBodies_ok L2) (fun _ => ConLecheX86.F2.Prove.Head.knotLaw L2)
  have hK := theCold_spec'F2 (knotCoreF2 L2 (knotBodiesF2 L2)) (KOKB false)
    (thePinArmsF2 (knotCoreF2 L2 (knotBodiesF2 L2))) (thePinArms_specF2 hC)
  have hM : MarkOK (knotCoreF2 L2 (knotBodiesF2 L2)) (KOKB false) := knotCore_markOKF2 L2 (knotBodiesF2 L2)
  exact ConLecheX86.F2.Link.theLinksR _ _ _ hC hK hM (Ind.indArmH_okRF2 hC hK hM)
    (frontH_okRF2_links _ _ hcap1 hcap2 hrd (fun hwf hp => Parse.parseStream_growsF2 hwf hp)
      (fun hwf hp hpre hds => Prep.prepH_link hwf hpre hds hp) hinitS hinit)

section

variable [XHost] {M : LMap} {L2 : Lim2} {O : Outer L2} {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  {L : IfaceWholeLawsR L2 rd room cap preB} {init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS}

def FlushKeepFAt (M : LMap) (O : Outer L2) (L : IfaceWholeLawsR L2 rd room cap preB)
    (init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS)
    (F : ConLecheX86.Prove.F9.Flush.FlushI
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init)) : Prop :=
  ∀ (σ : St L2) (g : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O) (σ' : St L2)
    (g' : ConLecheX86.F2.Prove.F9.IfaceWhole.DG O),
    ConLecheX86.F2.Prove.F9.ClCheckCap.InvW σ → F.Fl σ g σ' g' →
      ConLecheX86.F2.Prove.F9.ClCheckCap.InvW σ' ∧
        ConLecheX86.F2.Prove.F9.ClCheckCap.envW σ' = ConLecheX86.F2.Prove.F9.ClCheckCap.envW σ ∧
          σ'.pins = σ.pins ∧ ∀ y, F.LiveF σ g y →
            (σ'.core.store.decD y).getD dummyDecl = (σ.core.store.decD y).getD dummyDecl

/-- **The keep-law in the generic form at the twin**: the same proof,
which reads only `F.liveF_flush` and `F.liveF_live`. -/
theorem flushKeep_at
    {F : ConLecheX86.Prove.F9.Flush.FlushI
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init)}
    (hK : FlushKeepFAt M O L init F) :
    ConLecheX86.Prove.F9.Decl.Cap16Fold.FlushKeep
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init)
      (viewsM3RAt L2 rd room cap preB init) F.LiveF F.Fl :=
  fun σ g σ' g' hI hfl =>
    let ⟨hI', henv, hpins, hrec⟩ := hK σ g σ' g' hI hfl
    { inv := hI'
      env := henv
      pins := hpins
      recs := fun y hL _ =>
        have hL' := F.liveF_flush σ g σ' g' y hL hfl
        ⟨hL', (F.liveF_live σ' g' y hL').1, hrec y hL⟩ }

end

end ConLecheX86.F2.Prove.F9.AcceptTAtAt
