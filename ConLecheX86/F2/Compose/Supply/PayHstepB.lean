import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.PayHstep
import ConLecheX86.F2.Compose.Bridge.BasisNamesM
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.F2.Compose.Bridge.BasisNamesMText

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model (DeclH Lim2)
open ConLecheX86.Prove.F9.Pin (PinsOK)
open ConLecheX86.Prove.F9.Decl (basisC)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG St St.rs fvW RecLiveW IfaceWholeLaws IfaceWholeLawsR)

namespace ConLecheX86.F2.Compose.Supply.PayHstepB

theorem basisX_at_family_b
    (hP : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.Prove.F9.Exh.exh ConLecheX86.F2.Prove.F9.PinList.pinListC).Meets 0
        (Kraken.Labels.label! "pin_list_ok"))
    (hpins : ∀ [XHost] (a : CallArgs)
      (σ : St ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size))
      (g : DG (ConLecheX86.F2.Compose.ValueM.viewsAt (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
        (ConLecheX86.F2.Compose.ValueM.mapAtOf a).Lw (ConLecheX86.F2.Compose.ValueM.mapAtOf a).is a.b.size).O),
      ConLecheX86.F2.Prove.View.WholeM.WholeRep (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
        ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) (fvW σ) g.w σ.rs →
      PinsOK σ.rs.store g.w.hs)
    (hdecD : ∀ [XHost] (a : CallArgs) (σ : St ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size))
      (r : DeclH), RecLiveW σ r → (σ.rs.store.decD r).isSome) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.basis_names_ok k →
      ∀ a, (basisC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0 (Kraken.Labels.label! "basis_names_ok") := by
  intro _ _ k hk
  exact ConLecheX86.F2.Compose.Supply.CallsXFam.basisX_at_family hk
    (by
      intro _ O M _ _ _ _ L _ hk' hp hd
      exact ConLecheX86.F2.Compose.Bridge.BasisM.basisC_at_textM O M L
        (by rw [ConLecheX86.F2.Compose.Supply.CallsXFam.basis_tie]; exact hk') hP hp hd)
    (fun a => hpins a) (fun a => hdecD a)

theorem hstep_b
    (hP : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.Prove.F9.Exh.exh ConLecheX86.F2.Prove.F9.PinList.pinListC).Meets 0
        (Kraken.Labels.label! "pin_list_ok"))
    (hpins : ∀ [XHost] (a : CallArgs)
      (σ : St ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size))
      (g : DG (ConLecheX86.F2.Compose.ValueM.viewsAt (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
        (ConLecheX86.F2.Compose.ValueM.mapAtOf a).Lw (ConLecheX86.F2.Compose.ValueM.mapAtOf a).is a.b.size).O),
      ConLecheX86.F2.Prove.View.WholeM.WholeRep (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
        ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) (fvW σ) g.w σ.rs →
      PinsOK σ.rs.store g.w.hs)
    (hdecD : ∀ [XHost] (a : CallArgs) (σ : St ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size))
      (r : DeclH), RecLiveW σ r → (σ.rs.store.decD r).isSome)
    (hgate : ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.Prove.F9.ArmX.gateXC (ConLecheX86.F2.Compose.ValueM.IMc a)).Meets 0
        (Kraken.Labels.label! "decl_gate")) :
    ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.Prove.F9.ArmX.stepXC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0
        (Kraken.Labels.label! "decl_step") :=
  ConLecheX86.F2.Compose.Values.hstep_IMc
    (basisX_at_family_b hP hpins hdecD) ConLecheX86.F2.Compose.Supply.PayHstep.facts_at_call_closed hgate

theorem hdecD_closed :
    ∀ [XHost] (a : CallArgs) (σ : St ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size))
      (r : DeclH), RecLiveW σ r → (σ.rs.store.decD r).isSome := by
  intro _ _ _ _ h
  exact h.1

theorem hpins_closed :
    ∀ [XHost] (a : CallArgs)
      (σ : St ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size))
      (g : DG (ConLecheX86.F2.Compose.ValueM.viewsAt (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
        (ConLecheX86.F2.Compose.ValueM.mapAtOf a).Lw (ConLecheX86.F2.Compose.ValueM.mapAtOf a).is a.b.size).O),
      ConLecheX86.F2.Prove.View.WholeM.WholeRep (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M
        ((ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.lim2 a.b.size) (fvW σ) g.w σ.rs →
      PinsOK σ.rs.store g.w.hs := by
  intro _ _ _ _ h
  exact h.2.2.2.1.bi

theorem hstep_d
    (hP : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.Prove.F9.Exh.exh ConLecheX86.F2.Prove.F9.PinList.pinListC).Meets 0
        (Kraken.Labels.label! "pin_list_ok"))
    (hgate : ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.Prove.F9.ArmX.gateXC (ConLecheX86.F2.Compose.ValueM.IMc a)).Meets 0
        (Kraken.Labels.label! "decl_gate")) :
    ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.Prove.F9.ArmX.stepXC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0
        (Kraken.Labels.label! "decl_step") :=
  hstep_b hP hpins_closed hdecD_closed hgate

end ConLecheX86.F2.Compose.Supply.PayHstepB
