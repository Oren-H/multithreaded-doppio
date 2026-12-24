import ConLecheX86.F2.Prove.F7.LeafMarkEntry
import ConLecheX86.F2.Prove.F7.LeafMarkEnter
import ConLecheX86.F2.Prove.F7.LeafMarkOut
import ConLecheX86.F2.Prove.F7.LeafMarkTwo
import ConLecheX86.F2.Prove.F7.LeafMarkLet
import ConLecheX86.F2.Prove.F7.LeafMarkScan
import ConLecheX86.F2.Prove.F7.LeafMarkType

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

theorem leafMark_meets_code {k : Nat} (hk : XInfixAt code k) :
    ∀ N, (leafMarkC N).Meets 0 (Kraken.Labels.label! "leaf_mark") := by
  intro N
  induction N with
  | zero =>
    intro x R ra t _ hargs _ _
    exact absurd hargs.2.1 (Nat.not_lt_zero _)
  | succ N ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts3 (N + 1) x R ra t).runs_label (fun
      | .entry => r_entry hk (N + 1) x R ra t
      | .enter => r_enter hk (N + 1) x R ra t
      | .two f a => r_two hk N ih x R ra t f a
      | .lt ty w b => r_let hk N ih x R ra t ty w b
      | .fvar i ty => r_fvar hk (N + 1) x R ra t i ty
      | .scan i ty j => r_scan hk (N + 1) x R ra t i ty j
      | .type c L0 b1 => r_type hk N ih x R ra t c L0 b1
      | .out b' ws' => r_out hk (N + 1) x R ra t b' ws')
      .entry rfl ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩
      hmem

end ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
