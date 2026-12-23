import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinCutsR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt LpsAt CVAt)
namespace ConLecheX86.F2.Prove.F9.PinsC.ReducePin.Asm
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.F2.Prove.F9.PinsC.ReducePin
variable [XHost] (A : ArmsIR)
/-- **From the thirteen regions to the contract.** No region is needed to state it and none is unfolded: the
table's `runs_label` is applied at the entry, the entry's cut hypotheses come from the call itself. -/
theorem reduce_pin_meets_of_regionsR {k : Nat} (_hk : XInfixAt code k) {T : Tables2} (_H : RPHR A T)
    (e : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData),
      (kcutsR A (T := T) x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) .entry)
    (sb : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (q : KG T), q.b = false →
      (kcutsR A x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) (.stored q))
    (sn : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (q : KG T), q.b = true →
      (kcutsR A x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) (.stored q))
    (fb : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (q : KG T) (xc : QX T), q.b = false →
      (kcutsR A x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) (.find q xc))
    (fnat : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (q : KG T) (xc : QX T), q.b = true →
      (kcutsR A x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) (.find q xc))
    (gb : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (q : KG T) (xc : QX T) (cN : CInfoH),
      q.b = false → (kcutsR A x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) (.guard q xc cN))
    (gn : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (q : KG T) (xc : QX T) (cN : CInfoH),
      q.b = true → (kcutsR A x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) (.guard q xc cN))
    (vb : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (q : KG T) (xc : QX T) (cN : CInfoH),
      q.b = false → (kcutsR A x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) (.val q xc cN))
    (vn : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (q : KG T) (xc : QX T) (cN : CInfoH),
      q.b = true → (kcutsR A x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) (.val q xc cN))
    (ab : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (q : KG T) (cN : CInfoH)
      (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp), q.b = false →
      (kcutsR A x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) (.app q cN σ1 g1 x1 F1))
    (an : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (q : KG T) (cN : CInfoH)
      (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp), q.b = true →
      (kcutsR A x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) (.app q cN σ1 g1 x1 F1))
    (ib : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (q : KG T) (cN : CInfoH)
      (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp) (x2 : QX T) (vx : Handle), q.b = false →
      (kcutsR A x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) (.id q cN σ1 g1 x1 F1 x2 vx))
    (idn : ∀ (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData) (q : KG T) (cN : CInfoH)
      (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp) (x2 : QX T) (vx : Handle), q.b = true →
      (kcutsR A x R ra t).Region ((reducePinCR A).Outcome 0 x R ra t) (.id q cN σ1 g1 x1 F1 x2 vx)) :
    (reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (kcutsR A x R ra t).runs_label
    (fun
      | .entry => e x R ra t
      | .stored q => match hb : q.b with
        | false => sb x R ra t q hb
        | true => sn x R ra t q hb
      | .find q xc => match hb : q.b with
        | false => fb x R ra t q xc hb
        | true => fnat x R ra t q xc hb
      | .guard q xc cN => match hb : q.b with
        | false => gb x R ra t q xc cN hb
        | true => gn x R ra t q xc cN hb
      | .val q xc cN => match hb : q.b with
        | false => vb x R ra t q xc cN hb
        | true => vn x R ra t q xc cN hb
      | .app q cN σ1 g1 x1 F1 => match hb : q.b with
        | false => ab x R ra t q cN σ1 g1 x1 F1 hb
        | true => an x R ra t q cN σ1 g1 x1 F1 hb
      | .id q cN σ1 g1 x1 F1 x2 vx => match hb : q.b with
        | false => ib x R ra t q cN σ1 g1 x1 F1 x2 vx hb
        | true => idn x R ra t q cN σ1 g1 x1 F1 x2 vx hb)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem
end ConLecheX86.F2.Prove.F9.PinsC.ReducePin.Asm
