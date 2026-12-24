import ConLecheX86.F2.Prove.Walk.WnGDefs
import ConLecheX86.F2.Prove.F11.RappGoREntry
import ConLecheX86.F2.Prove.F11.RappGoRBin
import ConLecheX86.F2.Prove.F11.RappGoRLet
import ConLecheX86.F2.Prove.F11.RappGoRProj
import ConLecheX86.F2.Prove.F11.RappGoRApp
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

open ConLecheX86.F2.Prove.Walk.Wn (NumSt Place IsPlace)
open ConLecheX86.Hand.Kept.WkTab (WkSt)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

theorem visit_at [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2) (dm dd : Nat) (cal : Callees V dm dd) (x : PA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) (w : WkSt) (i : Place) (_ : IsPlace i) (_ : RappM x.names x.us x.n x.st x.num { x.nst with wk := w }) (_ : w.mark = x.mark)
    (s : MachineData) (hpre : (cuts V dm dd (x.far w i) R ra t).pre (.miss v) s) (hm : (cuts V dm dd (x.far w i) R ra t).mem (.miss v) s s.dmem) :
    X86WP.Runs (Kraken.Labels.label! "ib_replace_apps_go__miss") s (ConLecheX86.F2.Prove.F11.Rapp.RappOut V dm dd x R ra t) :=
  ConLecheX86.F2.Prove.Walk.GoN.runs_below (cuts V dm dd (x.far w i) R ra t) (N := 19) (fun j s hp hlt m hm => (match j with
      | .entry => fun h => absurd h (by show ¬ 20 < 19; decide)
      | .const .. => fun h => absurd h (by show ¬ 19 < 19; decide)
      | .memo .. => fun h => absurd h (by show ¬ 19 < 19; decide)
      | .miss v => fun _ => r_miss hk V dm dd (x.far w i) R ra t v
      | .app a b => fun _ => r_app hk V dm dd cal (x.far w i) R ra t a b
      | .bin tag a b g => fun _ => r_bin hk V dm dd cal (x.far w i) R ra t tag a b g
      | .lett ty v b => fun _ => r_let hk V dm dd cal (x.far w i) R ra t ty v b
      | .proj sn i' e => fun _ => r_proj hk V dm dd cal (x.far w i) R ra t sn i' e
      | .put r g => fun _ => r_put hk V dm dd (x.far w i) R ra t r g : (cuts V dm dd (x.far w i) R ra t).meas j s < 19 →
        (cuts V dm dd (x.far w i) R ra t).Region (ConLecheX86.F2.Prove.F11.Rapp.RappOut V dm dd (x.far w i) R ra t) j) hlt s hp m hm)
    (i := .miss v) rfl hpre (by show 18 < 19; decide) hm

theorem rgo_meets_code [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2)
    (dm dd : Nat)
    (hc : ConLecheX86.F2.Prove.F11.Rapp.RappCallees V dm)
    (hph : ConLecheX86.F2.Prove.F11.Rapp.phC.Meets 0 (Kraken.Labels.label! "ib_ph_app"))
    (hcs : (ConLecheX86.F2.Prove.F11.Rapp.csC V).Meets (dm + 16) (Kraken.Labels.label! "ib_canon_sub"))
    (hb : ConLecheX86.F2.Prove.F11.Rapp.RappBelow V dm dd) :
    MeetsW (ConLecheX86.F2.Prove.F11.Rapp.rgoC V dm dd) (ConLecheX86.F2.Prove.F11.Rapp.RappFull dd) dd (Kraken.Labels.label! "ib_replace_apps_go") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · have cal := Callees.of hc hph hcs hb hdd
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V dm dd x R ra t).runs_label (fun
      | .entry => r_entry hk V dm dd x R ra t
      | .const c u => r_const hk V dm dd cal x R ra t c u
      | .memo v => r_memo hk V dm dd cal.look x R ra t v (visit_at hk V dm dd cal x R ra t v)
      | .miss v => r_miss hk V dm dd x R ra t v
      | .app a b => r_app hk V dm dd cal x R ra t a b
      | .bin tag a b g => r_bin hk V dm dd cal x R ra t tag a b g
      | .lett ty v b => r_let hk V dm dd cal x R ra t ty v b
      | .proj sn i e => r_proj hk V dm dd cal x R ra t sn i e
      | .put r g => r_put hk V dm dd x R ra t r g) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, kept_refl t, rfl, hal, hargs, hacc, hstk, hdd⟩ hmem
  · exact MeetsW.of_large hdd _

theorem rgo_whole_code [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2) (dm : Nat)
    (hc : ConLecheX86.F2.Prove.F11.Rapp.RappCallees V dm)
    (hph : ConLecheX86.F2.Prove.F11.Rapp.phC.Meets 0 (Kraken.Labels.label! "ib_ph_app"))
    (hcs : (ConLecheX86.F2.Prove.F11.Rapp.csC V).Meets (dm + 16) (Kraken.Labels.label! "ib_canon_sub")) (dd : Nat) :
    MeetsW (ConLecheX86.F2.Prove.F11.Rapp.rgoC V dm dd) (ConLecheX86.F2.Prove.F11.Rapp.RappFull dd) dd (Kraken.Labels.label! "ib_replace_apps_go") := by
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact rgo_meets_code hk V dm dd hc hph hcs fun dd' h => ih dd' h

end ConLecheX86.F2.Prove.F11.Rapp.GoM
