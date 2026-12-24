import ConLecheX86.F2.Prove.Walk.LnREntry
import ConLecheX86.F2.Prove.Walk.LnRMiss
import ConLecheX86.F2.Prove.Walk.LnRNotapp
import ConLecheX86.F2.Prove.Walk.LnRApp
import ConLecheX86.F2.Prove.Walk.LnRBin
import ConLecheX86.F2.Prove.Walk.LnRLet
import ConLecheX86.F2.Prove.Walk.LnROut
import ConLecheX86.F2.Prove.Walk.LnE
import ConLecheX86.F2.Prove.Walk.LnTop
import ConLecheX86.F2.Prove.Store.MakerC
import X86WP.Mech.Conseq
import ConLecheX86.Prove.Walk.LiftGoMeets

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.Ln

open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LnCode

variable [XHost]

theorem memo_of_miss {V : Tables2} {mk dd : Nat} {x : LnArgs V} {R : SepProp} {ra : Int64} {t s : MachineData} (h : (cuts V mk dd x R ra t).pre .miss s) : LnMemo x.amount x.st x.nst x.nst :=
  h.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1

theorem regions {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hdd : dd < 2 ^ 64) (hc : Callees V mk dd) (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x)) : ∀ c, (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) c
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
  | .out r ls => r_out hk V mk dd x R ra t r ls

theorem lnGo_meets_at {k : Nat} (hk : XInfixAt code k) (look : Wn.Key.KLookRuns) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd) :
    Whole.MeetsW (lnGoC V mk dd) (LnWay dd) dd (Kraken.Labels.label! "lift_gn") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨hok, hvok, -, -, -, -, -, -, -, hmemo, -, -⟩ := id hargs
    obtain ⟨-, hvacc, -⟩ := id hacc
    exact (fcuts V mk dd x R ra t).runs_label (fun
      | .entry => r_entry hk V mk dd hdd x R ra t
          (fun s m hp hm => (cuts V mk dd x R ra t).runs_label (regions hk V mk dd hdd hc x R ra t (LS.OK.ofArgs hok hvok hvacc hmemo)) .bvar rfl hp hm)
          (fun i hi s m hp hm => Runs.mono ((cuts V mk dd (x.withPl i x.nst.wk) R ra t).runs_label
            (regions hk V mk dd hdd hc (x.withPl i x.nst.wk) R ra t (LS.OK.ofArgs hok hvok hvacc hmemo)) .miss rfl hp hm) fun _ h => outcome_withPl rfl h)
      | .over => r_over hk V mk dd hdd look x R ra t
          (fun w i hmk hi s m hp hm => Runs.mono ((cuts V mk dd (x.withPl i w) R ra t).runs_label
            (regions hk V mk dd hdd hc (x.withPl i w) R ra t (LS.OK.ofArgs hok hvok hvacc (memo_of_miss hp))) .miss rfl hp hm) fun _ h => outcome_withPl hmk h)) .entry rfl
      ⟨rfl, hdf, hal, hargs, hacc, hstk⟩ hmem
  · exact Whole.MeetsW.of_large hdd _

theorem lnGo_meets {k : Nat} (hk : XInfixAt code k) (look : Wn.Key.KLookRuns) (V : Tables2) (mk : Nat) (hmk : 32 ≤ mk)
    (keep : TablesKeep2 V) (decl : VDecl V)
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj")) :
    ∀ dd, Whole.MeetsW (lnGoC V mk dd) (LnWay dd) dd (Kraken.Labels.label! "lift_gn") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih =>
    exact lnGo_meets_at hk look V mk dd ⟨keep, decl, fun h48 => ih (dd - 48) (by lia),
      fun _ => E.lnGoE_meets hk look (dd - 48),
      meets_of_zero app mk, meets_of_zero lam mk, meets_of_zero pi mk, bvar, lett, proj, hmk⟩

theorem ln_meets {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hmk : 32 ≤ mk)
    (keep : TablesKeep2 V) (decl : VDecl V)
    (app : (ConLecheX86.F2.Prove.Store.binC Store.mkApp2).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (lam : (ConLecheX86.F2.Prove.Store.binC Store.mkLam2).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (pi : (ConLecheX86.F2.Prove.Store.binC Store.mkForallE2).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets mk (Kraken.Labels.label! "st_mk_bvar"))
    (lett : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets mk (Kraken.Labels.label! "st_mk_let"))
    (proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets mk (Kraken.Labels.label! "st_mk_proj"))
    (look : Wn.Key.KLookRuns) (clear : Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (loose : (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC V mk dd).Meets (dd + 16) (Kraken.Labels.label! "lift_loose")) :
    (lnC V mk dd).Meets (dd + 16) (Kraken.Labels.label! "lift_ln__door") :=
  let ⟨_, hleaf⟩ := look.2
  LnTop.lnTop_meets_code hk hleaf (lnGo_meets hk look V mk hmk keep decl app lam pi bvar lett proj (dd - 48)) clear loose

end ConLecheX86.F2.Prove.Walk.Ln
