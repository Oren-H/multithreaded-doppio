import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F7.MipEntry
import ConLecheX86.F2.Prove.F7.MipFast
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.MajorIsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.MajorIsProof

theorem code_eq_text2 : MajorIsProof.code = ConLecheX86.Text.Version37.fn.major_is_proof := by rfl

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem major_is_proof_meets_code {k : Nat} (hk : XInfixAt MajorIsProof.code k) (n np : Nat)
    (hnp : np ≤ 65536)
    (hfd : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hpw : (propPwC W np).Meets 0 (Kraken.Labels.label! "prop_pw"))
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hIP : (isPropC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "is_prop_type")) :
    (majorIsProofC W K n).Meets 0 (Kraken.Labels.label! "major_is_proof") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [majorIsProofC, rmCX, rmC, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell] at hmem
  exact (cuts W K n x R ra t).runs_label
    (fun | .entry => r_entry W K hk n hfd x R ra t
         | .fast φc => r_fast W K hk n np hnp hpw hK hIP x R ra t φc) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`major_is_proof` meets its contract.** The code the reader reads from the pinned text of `major_is_proof`, placed anywhere in any host program, meets `majorIsProofC W K n` whenever `env_find`, `prop_pw` and
`is_prop_type` meet theirs and the knot's entries meet theirs at rank `n`: for every model state the bytes stand
for (`KRep`), every live major `m` in `rdi`, the recursor's CREC in `rsi` with its list base in `rdx` and depth
`d` in `rcx`, the call returns `rax` = the value of `majorIsProofH fe eager (K fe n eager) d rules m` with the
new state's image in memory, or ends at a give-up. -/
theorem major_is_proof_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.major_is_proof k)
    (n np : Nat) (hnp : np ≤ 65536)
    (hfd : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hpw : (propPwC W np).Meets 0 (Kraken.Labels.label! "prop_pw"))
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hIP : (isPropC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "is_prop_type")) :
    (majorIsProofC W K n).Meets 0 (Kraken.Labels.label! "major_is_proof") :=
  major_is_proof_meets_code W K (code_eq_text2 ▸ hk) n np hnp hfd hpw hK hIP

end Region

end ConLecheX86.F2.Prove.F7.MajorIsProof
