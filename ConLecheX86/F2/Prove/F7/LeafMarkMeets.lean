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

theorem leafMark_met_code {k : Nat} (hk : XInfixAt code k) (hlk : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) :
    ∀ N, MarkMet N := by
  intro N
  induction N with
  | zero =>
    intro x R ra t _ hargs _ _
    exact absurd hargs.2.1 (Nat.not_lt_zero _)
  | succ N ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts3 (N + 1) x R ra t).runs_label (fun
      | .entry => r_entry hk (N + 1) x R ra t
      | .over j => r_over hk hlk (N + 1) x R ra t j
      | .enter c1 i => r_enter hk (N + 1) x R ra t c1 i
      | .two f a c2 => r_two hk N ih x R ra t f a c2
      | .lt ty w b c2 => r_let hk N ih x R ra t ty w b c2
      | .fvar i ty c2 => r_fvar hk (N + 1) x R ra t i ty c2
      | .scan i ty j c2 => r_scan hk (N + 1) x R ra t i ty j c2
      | .type c L0 b1 c2 => r_type hk N ih x R ra t c L0 b1 c2
      | .out b' c' => r_out hk (N + 1) x R ra t b' c')
      .entry rfl ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩
      hmem

end ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
