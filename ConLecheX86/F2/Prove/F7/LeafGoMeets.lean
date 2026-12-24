import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F7.LeafGoEntry
import ConLecheX86.F2.Prove.F7.LeafGoEnter
import ConLecheX86.F2.Prove.F7.LeafGoIn
import ConLecheX86.F2.Prove.F7.LeafGoOut
import ConLecheX86.F2.Prove.F7.LeafGoArmsA
import ConLecheX86.F2.Prove.F7.LeafGoArmsB
import ConLecheX86.F2.Prove.F7.LeafGoScan0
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
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Same SeenLE KeepA ParS putK Has)
open ConLecheX86.F2.Prove.F11 (KWalkCells)

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

theorem leafGo_met_code {k : Nat} (hk : XInfixAt code k) (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) :
    ∀ N, GoMet N := by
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
      | .over j => r_over hk look (N + 1) x R ra t j
      | .inq c1 i j => r_inq hk look (N + 1) x R ra t c1 i j
      | .enter c1 i => r_enter hk (N + 1) x R ra t c1 i
      | .two c1 f a => r_two hk N ih x R ra t c1 f a
      | .lt c1 ty w b => r_let hk N ih x R ra t c1 ty w b
      | .proj c1 e' => r_proj hk N ih x R ra t c1 e'
      | .fvar c1 i ty => r_fvar hk (N + 1) x R ra t c1 i ty
      | .scan0 c1 i ty j => r_scan0 hk (N + 1) x R ra t c1 i ty j
      | .app c1 i ty => r_append hk (N + 1) x R ra t c1 i ty
      | .type c1 i ty b1 => r_type hk N ih x R ra t c1 i ty b1
      | .out b' c' => r_out hk (N + 1) x R ra t b' c')
      .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩
      hmem

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
