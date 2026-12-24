import ConLecheX86.Hand.Lx.EnvFindP
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Lx.EnvFindP

open ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Env.EnvFind
open ConLecheX86.Prove.Env (EnvCells FuelCell EnvAcc CRecAt COVL visited_zero slot0_toNat ofNat_eq_zero)
variable [XHost]

theorem env_find_meets_p {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_find k) :
    envFindPC.Meets 0 (Kraken.Labels.label! "env_find") := by
  intro x R ra t hcall hargs hacc hstk
  by_cases hN0 : x.e.n = 0
  · have hk' : XInfixAt code k := code_eq_text ▸ hk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨_, hdf, _⟩ := hcall
    exact (cutsP x R ra t).runs_label
      (fun | .entry => r_entryP hk' x R ra t hN0 | .probe d f => r_probeP hk' x R ra t d f)
      .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, hargs, hacc,
        hstk.ret (by decide)⟩ hmem
  · exact eventually_weaken _ _ _ _ (fun st h => outcome_p h fun hr => ⟨hr, fun h0 => absurd h0 hN0⟩)
      (env_find_meets hk x R ra t hcall hargs hacc hstk)

end ConLecheX86.Hand.Lx.EnvFindP
