import ConLecheX86.F2.Prove.F11.DabsGo152Arms
import ConLecheX86.F2.Prove.F11.DabsGo152ArmsLet
import ConLecheX86.F2.Prove.F11.DabsGo152Ends

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.TargetAbs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

namespace Go152

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs (code)

variable [XHost]

/-! ## The theorem -/

/-- **`ib_target_abs_go` meets `goCn V dm n`** for every bound `n`: by induction on `n`, the five regions of
`cuts` close every path of the code, and the recursive calls of a miss use the contract at the smaller bound. -/
theorem goCn_meets {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))

    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (hentry : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .entry)
    (hname : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) (.name j))
    (hmemo : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .memo)
    (hmiss : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .miss)
    : ∀ n, (goCn V dm n).Meets 0 (Kraken.Labels.label! "ib_target_abs_go") := by
  intro n
  induction n with
  | zero =>
    intro x R ra t _ hargs _ _
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | succ n ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V dm (n + 1) x R ra t).runs_label (fun
      | .entry => hentry (n + 1) x R ra t
      | .name j => hname (n + 1) x R ra t j
      | .memo => hmemo (n + 1) x R ra t
      | .miss => hmiss (n + 1) x R ra t
      | .armProj => r_proj hk V dm n hkeep hdecl hproj ih x R ra t
      | .armApp => r_app hk V dm n hkeep happ ih x R ra t
      | .armLam => r_lam hk V dm n hkeep hlam ih x R ra t
      | .armPi => r_pi hk V dm n hkeep hpi ih x R ra t
      | .armLet => r_let hk V dm n hkeep hdecl hlet ih x R ra t
      | .out st1 img1 vi1 mws1 => r_out hk V dm (n + 1) x R ra t st1 img1 vi1 mws1)
      .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1,
        hacc, hstk.ret (by decide), hargs.2⟩ hmem

end Go152

end ConLecheX86.F2.Prove.F11.TargetAbs
