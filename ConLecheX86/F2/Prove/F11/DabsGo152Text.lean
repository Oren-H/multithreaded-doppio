import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F11.DabsGo152
import ConLecheX86.F2.Prove.F11.DabsMissGo152
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbsText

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
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs (code code_eq_text)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)
variable {names : List Handle} {lvls : Handle} {holes : List Handle}
variable [XHost]

/-- **`ib_target_abs_go` meets `goC V dm`**:
the code the reader reads from the pinned text of `ib_target_abs`, placed
anywhere in any host program, meets the walk's contract with reservation 0, given the five makers' contracts. -/
theorem ib_target_abs_go_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_target_abs k)
    (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))

    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (hentry : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region (AbsOut V dm x R ra t) .entry)
    (hname : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat),
      (cuts V dm n x R ra t).Region (AbsOut V dm x R ra t) (.name j))
    (hmemo : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData), MemoGo152.MissRuns V dm n x R ra t →
      (cuts V dm n x R ra t).Region (AbsOut V dm x R ra t) .memo)
    (hmiss : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region (AbsOut V dm x R ra t) .miss)
    : MeetsW (goC V dm) AbsFull 0 (Kraken.Labels.label! "ib_target_abs_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact goCn_meets (code_eq_text ▸ hk) V dm hkeep hdecl happ hlam hpi hlet hproj hentry hname hmemo
    hmiss (t.regs.rdi.toBitVec.toNat + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

/-- **`ib_target_abs_go` meets `goC V dm`** with the entry region and the names loop taken from this file
(`r_entry152`, `r_name152`): only the memo probe and the miss are left as hypotheses. -/
theorem ib_target_abs_go_meets_em {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_target_abs k)
    (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))

    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (hmemo : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData), MemoGo152.MissRuns V dm n x R ra t →
      (cuts V dm n x R ra t).Region (AbsOut V dm x R ra t) .memo)
    (hmiss : ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region (AbsOut V dm x R ra t) .miss) :
    MeetsW (goC V dm) AbsFull 0 (Kraken.Labels.label! "ib_target_abs_go") :=
  ib_target_abs_go_meets hk V dm hkeep hdecl happ hlam hpi hlet hproj
    (fun n x R ra t => r_entry152 (code_eq_text ▸ hk) V dm n x R ra t)
    (fun n x R ra t j => r_name152 (code_eq_text ▸ hk) V dm n x R ra t j) hmemo hmiss

theorem ib_target_abs_go_meetsW {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_target_abs k)
    (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) :
    MeetsW (goC V dm) AbsFull 0 (Kraken.Labels.label! "ib_target_abs_go") :=
  ib_target_abs_go_meets_em hk V dm hkeep hdecl happ hlam hpi hlet hproj
    (MemoGo152.hmemo_of (code_eq_text ▸ hk) V dm look)
    (MissGo152.hmiss_of (code_eq_text ▸ hk) V dm)

end Go152

end ConLecheX86.F2.Prove.F11.TargetAbs
