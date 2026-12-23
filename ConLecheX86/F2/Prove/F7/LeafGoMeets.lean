import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.LeafGoEntry
import ConLecheX86.F2.Prove.F7.LeafGoEnter
import ConLecheX86.F2.Prove.F7.LeafGoOut
import ConLecheX86.F2.Prove.F7.LeafGoArmsA
import ConLecheX86.F2.Prove.F7.LeafGoArmsB
import ConLecheX86.F2.Prove.F7.LeafGoScan0
import ConLecheX86.F2.Prove.F7.LeafGoScan1
import ConLecheX86.F2.Prove.F7.LeafGuardText
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf hiding GoArgs GoMem GoPost GuardArgs GuardMem GuardPost code code_eq_text g0 g1 g2 g3 g4 g5 g6 l0 l1 l10 l11 l12 l13 l2 l3 l4 l5 l6 l7 l8 l9 leafGoC leafGuardNC
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

theorem leafGo_meets_code {k : Nat} (hk : XInfixAt code k) :
    ∀ N, (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go") := by
  intro N
  induction N with
  | zero =>
    intro x R ra t _ hargs _ _
    exact absurd hargs.2.1 (Nat.not_lt_zero _)
  | succ N ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts2 (N + 1) x R ra t).runs_label (fun
      | .entry => r_entry hk (N + 1) x R ra t
      | .enter => r_enter hk (N + 1) x R ra t
      | .two f a => r_two hk N ih x R ra t f a
      | .lt ty w b => r_let hk N ih x R ra t ty w b
      | .proj e' => r_proj hk N ih x R ra t e'
      | .fvar i ty => r_fvar hk (N + 1) x R ra t i ty
      | .scan0 i ty j => r_scan0 hk (N + 1) x R ra t i ty j
      | .scan1 i ty j => r_scan1 hk (N + 1) x R ra t i ty j
      | .app i ty => r_append hk (N + 1) x R ra t i ty
      | .type i ty b1 => r_type hk N ih x R ra t i ty b1
      | .out b' ws' => r_out hk (N + 1) x R ra t b' ws')
      .entry rfl ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩
      hmem

/-- **`leaf_go` meets `leafGoC N`** on the text of `leaf_guard.s`. -/
theorem leaf_go_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.leaf_guard k) (N : Nat) :
    (ConLecheX86.F2.Prove.F7.IotaB.Leaf.leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go") :=
  leafGo_meets_code (code_eq_text ▸ hk) N

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
