import ConLecheX86.Compose.FrPost.FrMainBlockJ
import ConLecheX86.Compose.FrPost.FrameJ5
import ConLecheX86.Compose.FrPost.HalfMT
import ConLecheX86.Compose.FrPost.FrontOutEOf

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.Decl (Iface Cells OrderCells StackCells AccD DeclShape RecsV)
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOut FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK)
open ConLecheX86.Prove.F10.BiInit (BiTabs)
open ConLecheX86.Prove.F10.FrMainC16 (Args frMainC)
open ConLecheX86.Compose.Bridge (withArea)
open ConLecheX86.Compose.FrPost.FrameJ5 (FrFJ5)
open ConLecheX86.Compose.FrPost.PostJ (FrCallJ postFactsJ postCellsJ frMainC16_post_eq FrontPureJ)
open ConLecheX86.Compose.FrPostM.HalfMT (XT)

namespace ConLecheX86.Compose.FrPost.FrMainPostJ5TE

variable [XHost]

theorem absorb_exPTE {I : Iface} {b pb : ByteArray} {S B lo : BitVec 64} {t : MachineData} {α : Sort _}
    (E : I.G → Prop) (φ : α → Prop) (C X : α → SepProp) (Fr : SepProp) (qOf : α → FrontGhost I)
    (hpure : ∀ g, φ g → I.P.front b pb = .ok ((qOf g).σ0, (qOf g).rs) ∧ DeclShape (qOf g).d ∧
      (qOf g).os.length < 2 ^ 32 ∧ RecsV I (qOf g).d (qOf g).os (qOf g).rs ∧
      (∀ r ∈ (qOf g).rs, I.Live (qOf g).σ0 r) ∧ I.LoOK (qOf g).g0 lo ∧
      AccD I S B (qOf g).d ∧ RdOK (qOf g).ob (4 * (qOf g).os.length))
    (hE : ∀ g, φ g → E (qOf g).g0)
    (hcells : ∀ g, φ g → C g ∗ Fr ⊢ ((Cells I S B (qOf g).d (qOf g).σ0 (qOf g).g0 ∗
      OrderCells S (qOf g).ob (qOf g).os) ∗ X g) ∗ anyHeap) :
    ((∃∗ g, ⌜φ g⌝ ∗ C g) ∗ StackCells lo t) ∗ Fr ⊢
      (FrontOutE I E b pb S B lo t ∗ (∃∗ g, ⌜φ g⌝ ∗ X g)) ∗ anyHeap := by
  rw [sepExists_sepConj, sepExists_sepConj]
  refine sepExists_elim fun g => ?_
  refine entails_trans (Entails.of_eq
    (P := ((⌜φ g⌝ ∗ C g) ∗ StackCells lo t) ∗ Fr)
    (Q := ⌜φ g⌝ ∗ ((C g ∗ Fr) ∗ StackCells lo t)) (by ac_rfl)) ?_
  refine pure_elim fun h => ?_
  refine entails_trans (sepConj_mono_left (hcells g h)) ?_
  refine entails_trans (Entails.of_eq
    (P := (((Cells I S B (qOf g).d (qOf g).σ0 (qOf g).g0 ∗ OrderCells S (qOf g).ob (qOf g).os) ∗ X g) ∗
      anyHeap) ∗ StackCells lo t)
    (Q := (((Cells I S B (qOf g).d (qOf g).σ0 (qOf g).g0 ∗ OrderCells S (qOf g).ob (qOf g).os) ∗
      StackCells lo t) ∗ X g) ∗ anyHeap) (by ac_rfl)) ?_
  exact sepConj_mono_left (sepConj_mono
    (ConLecheX86.Compose.FrPost.frontOutE_of I E b pb S B lo t (qOf g) (hpure g h) (hE g h))
    (entails_trans (pure_intro h) (fun _ hh => ⟨g, hh⟩)))

end ConLecheX86.Compose.FrPost.FrMainPostJ5TE
