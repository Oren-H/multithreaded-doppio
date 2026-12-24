import ConLecheX86.F2.Prove.F5.InstLiftGoE
import ConLecheX86.F2.Prove.F5.InstLiftGoWalk
import ConLecheX86Text.Version37
import ConLecheX86.Prove.F5.InstLiftGoRBin
import ConLecheX86.Prove.F5.InstLiftGoRLet
import ConLecheX86.F2.Prove.F5.InstLiftGoRMiss
import ConLecheX86.F2.Prove.F5.InstLiftGoRNotapp
import ConLecheX86.F2.Prove.F5.InstLiftGoROut
import ConLecheX86.F2.Prove.F5.InstLiftTop
import ConLecheX86.F2.Prove.F5.InstLiftGoRApp
import ConLecheX86.F2.Prove.F5.InstLiftGoRBin
import ConLecheX86.F2.Prove.F5.InstLiftGoRLet
import ConLecheX86.F2.Prove.F5.InstLiftGoRProj
import ConLecheX86.F2.Prove.F5.InstLiftTopText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

variable [XHost]

theorem instLiftGo_met_all {k ke : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k)
    (hke : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e ke) {V : Tables2} {mk : Nat}
    (keep : TablesKeep2 V) (decl : ConLecheX86.F2.Prove.Walk.VDecl V)
    (loose : ∀ dd', (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC V mk dd').Meets (dd' + 16) (Kraken.Labels.label! "lift_loose"))
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets mk (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets mk (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets mk (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj"))
    (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) (room : 32 ≤ mk) :
    ∀ dd, MetGo V mk dd ∧ MetEdge V mk dd := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih =>
    have cal : Callees V mk dd :=
      ⟨keep, decl, fun h48 => (ih (dd - 48) (by lia)).1, fun h48 => (ih (dd - 48) (by lia)).2, loose, app, lam, pi, bvar,
        lett, proj, room, look⟩
    have go := instLiftGo_met_code hk cal
    exact ⟨go, E.instLiftGoE_met_code hke cal go⟩

theorem inst_lift_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_lift k) {V : Tables2} {mk : Nat}
    (keep : TablesKeep2 V) (decl : ConLecheX86.F2.Prove.Walk.VDecl V)
    (loose : ∀ dd', (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC V mk dd').Meets (dd' + 16) (Kraken.Labels.label! "lift_loose"))
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets mk (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets mk (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets mk (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj"))
    (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns)
    (clear : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) (room : 32 ≤ mk)
    (hold : ∀ dd, (instLiftC V mk dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift_b")) :
    ∀ dd, (instLiftC V mk dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift__door") := fun dd =>
  let ⟨_, hleaf⟩ := look.2
  instLift_meets hk hleaf
    (instLiftGo_met_all (ConLecheX86.F2.Prove.F5.InstLiftCode.go_infix hk)
      (ConLecheX86.F2.Prove.F5.InstLiftCode.go_e_infix hk) keep decl loose app lam pi bvar lett proj look room (dd - 64)).1 clear (hold dd)

end ConLecheX86.F2.Prove.F5.InstLift.Go
