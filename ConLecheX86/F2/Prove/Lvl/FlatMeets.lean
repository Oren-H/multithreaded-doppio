import ConLecheX86.F2.Prove.Lvl.FlatEntry
import ConLecheX86.F2.Prove.Lvl.FlatNode
import ConLecheX86.F2.Prove.Lvl.FlatMax
import ConLecheX86.F2.Prove.Lvl.FlatStep
import ConLecheX86.F2.Prove.Lvl.FlatProbe
import ConLecheX86.F2.Prove.Lvl.FlatProbeR
import ConLecheX86.F2.Prove.Lvl.FlatEnd

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Flat

namespace ConLecheX86.F2.Prove.Lvl.Flat

variable [XHost]

theorem lvl_flat_meets_code {k : Nat} (hk : XInfixAt code k) : flatC.Meets 0 (Kraken.Labels.label! "lvl_flat") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨-, hdf, -⟩ := hcall
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hargs
  have hE : Env x t := ⟨h1, h2, h3, h4, h5, h6, h7, h8, hacc.1, hacc.2⟩
  rw [memRegion_zero, emp_sepConj] at hmem
  refine (cuts x R ra t).runs_label (post := flatC.Outcome 0 x R ra t) ?_ .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ hmem
  intro i
  cases i with
  | entry => exact r_entry hk x R ra t hE
  | node o S a n =>
    cases a with
    | zero => exact r_zero hk x R ra t hE o S n
    | succ l1 => exact r_succ hk x R ra t hE o S l1 n
    | max l1 l2 => exact r_max hk x R ra t hE o S l1 l2 n
    | imax l1 l2 => exact r_imax hk x R ra t hE o S l1 l2 n
    | param q => exact r_param hk x R ra t hE o S q n
  | pop o S =>
    match S with
    | (a, n) :: S => exact r_pop_cons hk x R ra t hE o a n S
    | [] =>
      cases h : o.rt
      · exact r_pop_l hk x R ra t hE o h
      · exact r_pop_r hk x R ra t hE o h
  | probe o S y n d =>
    cases h : o.rt
    · exact r_probe_l hk x R ra t hE o h S y n d
    · exact r_probe_r hk x R ra t hE o h S y n d
  | k o m i => exact r_k hk x R ra t hE o m i
  | out o => exact r_out hk x R ra t hE o

end ConLecheX86.F2.Prove.Lvl.Flat
