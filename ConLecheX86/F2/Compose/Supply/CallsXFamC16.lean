import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Tie
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F9.PinView
import ConLecheX86Text.F9A2
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F9.DeclKindX
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.F2.Compose.ValueFamilyMText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model (DeclH Lim2)
open ConLecheX86.Prove.F9.Pin (PinsOK)
open ConLecheX86.Prove.F9.Decl (basisC)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG St St.rs fvW RecLiveW IfaceWholeLaws IfaceWholeLawsR)

namespace ConLecheX86.F2.Compose.Supply.CallsXFam

theorem basis_tie : ConLecheX86.Text.F2.fn.basis_names_ok = ConLecheX86.Text.F9A2.fn.basis_names_ok :=
  ConLecheX86.F2.Tie.Checker5_basis_names_ok_f2.trans ConLecheX86.Compose.CutTieC3.F9A2_basis_names_ok_c3

variable [XHost]

theorem basis_of_mapM
    (h : ∀ a : CallArgs, (basisC (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR
        (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
        (ConLecheX86.F2.Compose.ValueM.viewsAt (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
          (ConLecheX86.F2.Compose.ValueM.mapAtOf a).Lw (ConLecheX86.F2.Compose.ValueM.mapAtOf a).is a.b.size).O
        (ConLecheX86.F2.Compose.ValueM.viewsAt (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
          (ConLecheX86.F2.Compose.ValueM.mapAtOf a).Lw (ConLecheX86.F2.Compose.ValueM.mapAtOf a).is
          a.b.size).LR)).Meets 0
      (Kraken.Labels.label! "basis_names_ok")) :
    ∀ a, (basisC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0
      (Kraken.Labels.label! "basis_names_ok") := h

theorem basisX_at_family {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.basis_names_ok k)
    (basisC_at_textM : ∀ {L2 : Lim2} (O : Outer L2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
      {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
      {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {k : Nat},
      XInfixAt ConLecheX86.Text.F9A2.fn.basis_names_ok k →
      (∀ (σ : St L2) (g : DG O),
        ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w σ.rs → PinsOK σ.rs.store g.w.hs) →
      (∀ (σ : St L2) (r : DeclH), RecLiveW σ r → (σ.rs.store.decD r).isSome) →
      (basisC (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).Meets 0
        (Kraken.Labels.label! "basis_names_ok"))
    (hpins : ∀ (a : CallArgs)
      (σ : St ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size))
      (g : DG (ConLecheX86.F2.Compose.ValueM.viewsAt (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
        (ConLecheX86.F2.Compose.ValueM.mapAtOf a).Lw (ConLecheX86.F2.Compose.ValueM.mapAtOf a).is a.b.size).O),
      ConLecheX86.F2.Prove.View.WholeM.WholeRep (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
        ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) (fvW σ) g.w σ.rs →
      PinsOK σ.rs.store g.w.hs)
    (hdecD : ∀ (a : CallArgs) (σ : St ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size))
      (r : DeclH), RecLiveW σ r → (σ.rs.store.decD r).isSome) :
    ∀ a, (basisC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0
      (Kraken.Labels.label! "basis_names_ok") :=
  basis_of_mapM fun a =>
    basisC_at_textM
      (ConLecheX86.F2.Compose.ValueM.viewsAt (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
        (ConLecheX86.F2.Compose.ValueM.mapAtOf a).Lw (ConLecheX86.F2.Compose.ValueM.mapAtOf a).is a.b.size).O
      (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
      (ConLecheX86.F2.Compose.ValueM.viewsAt (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
        (ConLecheX86.F2.Compose.ValueM.mapAtOf a).Lw (ConLecheX86.F2.Compose.ValueM.mapAtOf a).is a.b.size).LR
      (basis_tie ▸ hk) (hpins a) (hdecD a)

end ConLecheX86.F2.Compose.Supply.CallsXFam
