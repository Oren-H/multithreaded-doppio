import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinGCalls
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

open X86WP (XHost)

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.Prove.Env

open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Model.Arms

open_if_ns ConLecheX86.F2.Prove.F9.Arms

open ConLecheX86.Prove.Exit (GiveUpAt)

open ConLecheX86.Prove.F1.Decl (DeclAcc DeclCells)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG

noncomputable section

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

variable [XHost]

variable (A : ArmsIR)

def qACR {T : Tables2} {α : Type} (sig : QSig T α) (m : QX T → α → Option Bool) (Own : α → SepProp) :
    Contract (AArgsR A α) where
  pre y t := (ACellsR A y.S y.B y.d y.σ y.g ∗ Own y.a) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
  args y t := t.regs.r14.toBitVec = y.S ∧ t.regs.r15.toBitVec = y.B ∧
    (∀ xq : QX T, xq.st = stOR A y.σ → xq.V = fvxR A y → sig.regs xq y.a t) ∧
    A.LoOK y.g y.lo ∧ y.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post y t _ := ∃∗ g' : A.G, ⌜A.Grows y.σ y.g y.σ g' ∧ A.fv y.σ g' = A.fv y.σ y.g ∧ A.LoOK g' y.lo⌝ ∗
    ((ACellsR A y.S y.B y.d y.σ g' ∗ Own y.a) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat))
  res y _ s := ∃ (xq : QX T) (b : Bool), xq.st = stOR A y.σ ∧ xq.V = fvxR A y ∧ QRep xq ∧ m xq y.a = some b ∧
    resB b s
  ends _ t a s := GiveUpAt t a s
  acc y t := (A.Acc y.S y.B ∧ DeclAcc y.S y.d) ∧ sig.xacc y.a ∧ StackArea y.lo t.regs.rsp.toBitVec

theorem close_checkR {T : Tables2} {S B : BitVec 64} {d : ConLecheX86.Prove.F1.Decl.DeclImg} {σ : DS A.C}
    {g : A.G} {lo : BitVec 64} {x : QX T} {F O M : SepProp}
    (hclose : ∀ x' : QX T, CheckStep x x' → QRep x' →
      ∃ g', (QCells x' ∗ F ⊢ A.V S B σ g') ∧ A.Grows σ g σ g' ∧ A.fv σ g' = A.fv σ g ∧ A.LoOK g' lo) :
    (O ∗ (∃∗ x' : QX T, ⌜CheckStep x x' ∧ QRep x'⌝ ∗ (QCells x' ∗ M))) ∗ (DeclCells S d ∗ F) ⊢
      ∃∗ g' : A.G, ⌜A.Grows σ g σ g' ∧ A.fv σ g' = A.fv σ g ∧ A.LoOK g' lo⌝ ∗
        ((ACellsR A S B d σ g' ∗ O) ∗ M) := by
  rw [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim (fun x' => ?_)
  rw [sepConj_pure_left_comm, sepConj_assoc, pure_sepConj]
  intro h ⟨⟨hcs, hrep⟩, hh⟩
  obtain ⟨g', hent, hgr, hfv, hlo⟩ := hclose x' hcs hrep
  refine sepExists_intro (P := fun g' : A.G => ⌜A.Grows σ g σ g' ∧ A.fv σ g' = A.fv σ g ∧ A.LoOK g' lo⌝ ∗
    ((ACellsR A S B d σ g' ∗ O) ∗ M)) g' h ?_
  rw [pure_sepConj]
  refine ⟨⟨hgr, hfv, hlo⟩, ?_⟩
  unfold ACellsR
  have e : (O ∗ (QCells x' ∗ M)) ∗ (DeclCells S d ∗ F) = ((DeclCells S d ∗ (QCells x' ∗ F)) ∗ O) ∗ M := by
    ac_rfl
  rw [e] at hh
  exact sepConj_mono_left (sepConj_mono_left (sepConj_mono_right hent)) h hh

theorem qAC_meetsR {T : Tables2} {α : Type} {sig : QSig T α} {m : QX T → α → Option Bool} {Own : α → SepProp}
    {d : Nat} {l : Int64} (hP : PinsCIR A T) (hc : (qLC sig m (fun c => Own c.a)).Meets d l) :
    (qACR A sig m Own).Meets d l := by
  refine Contract.Meets.refine hc ?_
  intro y t _ _ hargs hacc hm
  obtain ⟨h14, h15, hregs, hlo, hneed⟩ := hargs
  obtain ⟨⟨hA, _⟩, hxacc, hsa⟩ := hacc
  have hH : VHeldR A y.S y.B y.σ y.g := vheld_ofR A hm (by simp only [qACR, ACellsR]; xent)
  obtain ⟨xq, F, hsplit, hS, hB, hst, hV, hlo', hrep, hqacc, hclose, -⟩ := hP.split y.S y.B y.σ y.g y.lo hlo hH
  refine ⟨⟨xq, y.a⟩, DeclCells y.S y.d ∗ F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (ACellsR A y.S y.B y.d y.σ y.g ∗ Own y.a) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (Own y.a ∗ (QCells xq ∗ memRegion xq.lo (t.noMem.regs.rsp.toBitVec.toNat - xq.lo.toNat))) ∗
        (DeclCells y.S y.d ∗ F)
    rw [hlo']
    unfold ACellsR
    refine entails_trans (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right hsplit))) ?_
    exact Entails.of_eq (by ac_rfl)
  · exact ⟨by rw [hS]; exact h14, by rw [hB]; exact h15, hregs xq hst hV, hrep, by rw [hlo']; exact hneed⟩
  · exact ⟨hqacc hA, hxacc, by rw [hlo']; exact hsa⟩
  · intro s
    show (Own y.a ∗ qKeep ⟨xq, y.a⟩ t.noMem) ∗ (DeclCells y.S y.d ∗ F) ⊢ _
    unfold qKeep
    rw [hlo']
    exact close_checkR A hclose
  · intro s hr
    obtain ⟨b, hb, hres⟩ := hr
    exact ⟨xq, b, hst, hV, hrep, hb, hres⟩
  · intro _ _ he; exact he

omit [XHost] in

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG
