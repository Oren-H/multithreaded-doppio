import ConLecheX86.F2.Prove.F11.NestState.WalkStackKeep
import ConLecheX86.F2.Prove.F11.NestState.KeyIn

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.NestSt

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt
open ConLecheX86.F2.Prove.F11.NestSt.WalkSt
variable [XHost]

theorem ib_nest_walk_stack_meets_keep {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k) (T : TierI)
    (hdc : (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed")) :
    (walkStackKC T).Meets 0 (Kraken.Labels.label! "ib_nest_walk_stack") := by
  replace hk : XInfixAt ConLecheX86.Prove.F11.NestState.Code.code k := ConLecheX86.F2.Prove.F11.NestSt.code_eq_f2 ▸ hk
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T x R ra t).runs_label (fun | .entry => r_entryK T hk hdc x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.NestSt
