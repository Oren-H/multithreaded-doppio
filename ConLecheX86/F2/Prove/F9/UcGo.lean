import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F9.UcCuts
import ConLecheX86.F2.Prove.F9.UcOut
import ConLecheX86.F2.Prove.F9.UcCall
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Uc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

variable [XHost]

/-- The six regions of `uc_go`, as the composition needs them. -/
structure Regions (k : Nat) (ans : Handle → Option Bool) : Prop where
  entry : ∀ (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData),
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) .entry
  compound : ∀ (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Node),
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) (.compound v)
  miss : ∀ (x : UArgs), (ucGoBelow ans x.h).Meets 0 (Kraken.Labels.label! "uc_go") →
    ∀ (R : SepProp) (ra : Int64) (t : MachineData) (v : Node),
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) (.miss v)
  prj : ∀ (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) (aws : List (BitVec 64)),
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) (.prj v aws)
  second : ∀ (x : UArgs), (ucGoBelow ans x.h).Meets 0 (Kraken.Labels.label! "uc_go") →
    ∀ (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) (aws : List (BitVec 64)),
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) (.second v aws)
  mark : ∀ (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) (aws : List (BitVec 64)),
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) (.mark v aws)
  c3 : ∀ (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Node),
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) (.c3 v)
  m3 : ∀ (x : UArgs), (ucGoBelow ans x.h).Meets 0 (Kraken.Labels.label! "uc_go") →
    ∀ (R : SepProp) (ra : Int64) (t : MachineData) (v : Node),
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) (.m3 v)

/-- **The contract restricted to handles below `n`**, for every `n`, by strong induction on `n`. -/
theorem uc_go_below_meets {k : Nat} {ans : Handle → Option Bool} (hr : Regions k ans) :
    ∀ n, (ucGoBelow ans n).Meets 0 (Kraken.Labels.label! "uc_go") := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n hih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (d := 0) (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have hc : (ucGoBelow ans x.h).Meets 0 (Kraken.Labels.label! "uc_go") := hih x.h hargs.2
    exact (cuts ans x R ra t).runs_label (fun
      | .entry => hr.entry x R ra t
      | .compound v => hr.compound x R ra t v
      | .miss v => hr.miss x hc R ra t v
      | .prj v aws => hr.prj x R ra t v aws
      | .second v aws => hr.second x hc R ra t v aws
      | .mark v aws => hr.mark x R ra t v aws
      | .c3 v => hr.c3 x R ra t v
      | .m3 v => hr.m3 x hc R ra t v)
      .entry rfl
      ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs.1, hacc, hal, hstk.ret (by omega)⟩ hmem

/-- **`uc_go` meets `ucGoC`** for every answer function that satisfies the one-level equations: from the
restricted contract at `n = x.h + 1`. -/
theorem uc_go_meets_of {k : Nat} {ans : Handle → Option Bool} (hr : Regions k ans) :
    (ucGoC ans).Meets 0 (Kraken.Labels.label! "uc_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact uc_go_below_meets hr (x.h + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.F2.Prove.F9.Uc
