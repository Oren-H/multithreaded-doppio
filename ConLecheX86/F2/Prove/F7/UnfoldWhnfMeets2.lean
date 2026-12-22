import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.UnfoldWhnfBuf2
import ConLecheX86.Hand.Prove.F7.UwLBody

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg whnfCoreC)
open ConLecheX86.Prove.F7 (HD)

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- Where the head hands over: the tail with the `k = 0` value, the buffer path, the λ path, or an outcome (the
`none` returns and the callees' give-ups). -/
def HeadEnd0 (n nu : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) :
    Prop :=
  AtTail V K n nu x R ra t st
  ∨ (st.pc = Kraken.Labels.label! "unfold_whnf_c__buf" ∧
      ∃ (σ1 : RState) (x1 : KImg V) (φ1 v kk : Nat), BufPre V K n nu x t σ1 x1 φ1 v kk st.data ∧
        Satisfies (TailMem V x R ra t x1 φ1 st.data.regs.rsp.toBitVec) st.data.dmem)
  ∨ (st.pc = Kraken.Labels.label! "unfold_whnf_c__lam" ∧
      ∃ (σ1 : RState) (x1 : KImg V) (φ1 v kk ty b : Nat), LamPre V K n nu x t σ1 x1 φ1 v kk ty b st.data ∧
        Satisfies (TailMem V x R ra t x1 φ1 st.data.regs.rsp.toBitVec) st.data.dmem)
  ∨ (uwcC2 V K n nu).Outcome 0 x R ra t st

/-- The head's ends: the four of the inline walk (`HeadEnd0`) or the one walk's: at `unfold_whnf_c__lbody` with the
spine's arguments stored, the three tests passed and the fuel step taken (`LBodyH`, `LBodyMem`). -/
def HeadEnd (n nu : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) :
    Prop :=
  HeadEnd0 V K n nu x R ra t st
  ∨ (st.pc = Kraken.Labels.label! "unfold_whnf_c__lbody" ∧
      ∃ (σ1 : RState) (x1 : KImg V) (φ1 v kk ty b : Nat) (args : List Handle),
        LBodyH V K n nu x t σ1 x1 φ1 v kk ty b args st.data ∧
        Satisfies (LBodyMem V x R ra t x1 φ1 kk args) st.data.dmem)

def LamPathRuns (n nu : Nat) : Prop :=
  ∀ (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg V)
    (φ1 v kk ty b : Nat) (s : MachineData),
    LamPre V K n nu x t σ1 x1 φ1 v kk ty b s →
    Satisfies (TailMem V x R ra t x1 φ1 s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "unfold_whnf_c__lam") s
      (fun st => AtTail V K n nu x R ra t st ∨ (uwcC2 V K n nu).Outcome 0 x R ra t st)

/-- From the tail label, every run is an outcome (`tail_runs` at a state `AtTail` describes). -/
theorem atTail_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) {n nu : Nat} (hnu : 40 ≤ nu)
    (hwc : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    {x : KArgs V HD} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : AtTail V K n nu x R ra t st) :
    Runs st.pc st.data ((uwcC2 V K n nu).Outcome 0 x R ra t) := by
  obtain ⟨hpc, σ1, x1, φ1, a, hpre, hmem⟩ := h
  rw [hpc]
  exact tail_runs V K hk hnu hwc x R ra t σ1 x1 φ1 a hpre hmem

/-- From an end that is the tail or an outcome, every run is an outcome. -/
theorem tailOr_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) {n nu : Nat} (hnu : 40 ≤ nu)
    (hwc : (whnfCoreC V K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    {x : KArgs V HD} {R : SepProp} {ra : Int64} {t : MachineData} (st : MachineState)
    (h : AtTail V K n nu x R ra t st ∨ (uwcC2 V K n nu).Outcome 0 x R ra t st) :
    Runs st.pc st.data ((uwcC2 V K n nu).Outcome 0 x R ra t) := by
  rcases h with h | h
  · exact atTail_runs V K hk hnu hwc h
  · exact Runs.done h

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
