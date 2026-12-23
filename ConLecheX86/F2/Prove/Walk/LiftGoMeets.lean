import ConLecheX86.F2.Prove.Walk.LiftGoREntry
import ConLecheX86.F2.Prove.Walk.LiftGoRMiss
import ConLecheX86.F2.Prove.Walk.LiftGoRNotapp
import ConLecheX86.F2.Prove.Walk.LiftGoRApp
import ConLecheX86.F2.Prove.Walk.LiftGoRBin
import ConLecheX86.F2.Prove.Walk.LiftGoRLet
import ConLecheX86.F2.Prove.Walk.LiftGoROut
import ConLecheX86.F2.Prove.Walk.LiftGoE
import ConLecheX86.F2.Prove.Walk.LiftLoose
import ConLecheX86.F2.Prove.Store.MakerC
import X86WP.Mech.Conseq
import ConLecheX86.Prove.Walk.LiftGoMeets

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.LiftGo

open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LiftCode

variable [XHost]

/-- **`lift_go` meets `liftGoC V mk dd` at the reservation `dd`**, given its callees (`lift_go` at `dd - 48`). -/
theorem liftGo_meets_at {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd) :
    (liftGoC V mk dd).Meets dd (Kraken.Labels.label! "lift_go") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨hok, hvok, -, -, -, -, -, -, hlen, -, hmemo, hst, -, -⟩ := id hargs
    obtain ⟨-, hvacc, -⟩ := id hacc
    have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hok hvok hvacc hlen hmemo hst
    exact (cuts V mk dd x R ra t).runs_label (fun
      | .entry => r_entry hk V mk dd hdd x R ra t
      | .bvar => r_bvar hk V mk dd hdd hc x R ra t
      | .miss => r_miss hk V mk dd hdd hc x R ra t
      | .notapp => r_notapp hk V mk dd x R ra t hE
      | .appF f a ls => r_appF hk V mk dd hc x R ra t f a ls
      | .appA f a f' st1 ls => r_appA hk V mk dd hc x R ra t f a f' st1 ls
      | .bin ty b => r_bin hk V mk dd hc x R ra t ty b hE
      | .binT ty b ls => r_binT hk V mk dd hc x R ra t ty b ls
      | .binE ty b ty' ls => r_binE hk V mk dd hc x R ra t ty b ty' ls
      | .binB ty b ty' st1 ls => r_binB hk V mk dd hc x R ra t ty b ty' st1 ls
      | .lett ty v b => r_lett hk V mk dd hc x R ra t ty v b hE
      | .letT ty v b ls => r_letT hk V mk dd hc x R ra t ty v b ls
      | .letV ty v b ty' st1 ls => r_letV hk V mk dd hc x R ra t ty v b ty' st1 ls
      | .lettE ty v b ty' v' st1 ls => r_lettE hk V mk dd hc x R ra t ty v b ty' v' st1 ls
      | .letB ty v b ty' v' st1 st2 ls => r_letB hk V mk dd hc x R ra t ty v b ty' v' st1 st2 ls
      | .proj => r_proj hk V mk dd hc x R ra t hE
      | .out r ls => r_out hk V mk dd x R ra t r ls) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hal, hargs, hacc, hstk⟩
      hmem
  · exact Contract.Meets.of_large hdd _

/-- **`lift_go` meets `liftGoC V mk dd` at every reservation `dd`** (strong induction on `dd`). -/
theorem liftGo_meets {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk : Nat)
    (keep : TablesKeep2 V) (decl : VDecl V)
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj")) :
    ∀ dd, (liftGoC V mk dd).Meets dd (Kraken.Labels.label! "lift_go") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih =>
    exact liftGo_meets_at hk V mk dd ⟨keep, decl, fun h48 => ih (dd - 48) (by omega),
      fun _ => LiftGoE.liftGoE_meets hk (dd - 48),
      meets_of_zero app mk, meets_of_zero lam mk, meets_of_zero pi mk, bvar, lett, proj⟩

theorem liftLoose_meets {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat)
    (keep : TablesKeep2 V) (decl : VDecl V)
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj"))
    (wrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (LiftLoose.liftLooseC' V mk dd).Meets (dd + 16) (Kraken.Labels.label! "lift_loose") :=
  LiftLoose.liftLoose_meets_code hk (liftGo_meets hk V mk keep decl app lam pi bvar lett proj dd) wrap

theorem liftLooseK_meets {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat)
    (keep : TablesKeep2 V) (decl : VDecl V)
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj"))
    (wrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (LiftLoose.liftLooseKC V mk dd).Meets (dd + 16) (Kraken.Labels.label! "lift_loose") :=
  LiftLoose.liftLooseK_meets_code hk (liftGo_meets hk V mk keep decl app lam pi bvar lett proj dd) wrap

end ConLecheX86.F2.Prove.Walk.LiftGo
