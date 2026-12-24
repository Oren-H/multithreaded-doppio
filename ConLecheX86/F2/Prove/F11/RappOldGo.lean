import ConLecheX86.F2.Prove.F11.RappGo
import ConLecheX86.F2.Prove.F11.RappOldGoREntry
import ConLecheX86.F2.Prove.F11.RappOldGoRBin
import ConLecheX86.F2.Prove.F11.RappOldGoRLet
import ConLecheX86.F2.Prove.F11.RappOldGoRProj
import ConLecheX86.F2.Prove.F11.RappOldGoRApp
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.RappsOldCode

open Kraken.X64

open Kraken.X64.Parser

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.Old.GoM
open ConLecheX86.F2.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.Prove.F11.Replace

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

theorem rgo_meets_code [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsOldCode.code k) (V : Tables2)
    (dm dd : Nat)
    (hc : ConLecheX86.F2.Prove.F11.Rapp.Old.RappCallees V dm)
    (hph : ConLecheX86.F2.Prove.F11.Rapp.phC.Meets 0 (Kraken.Labels.label! "ib_ph_app"))
    (hcs : (ConLecheX86.F2.Prove.F11.Rapp.csC V).Meets (dm + 16) (Kraken.Labels.label! "ib_canon_sub"))
    (hb : ConLecheX86.F2.Prove.F11.Rapp.Old.RappBelow V dm dd) :
    (ConLecheX86.F2.Prove.F11.Rapp.Old.rgoC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_apps_go_b") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · have cal := Callees.of hc hph hcs hb hdd
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V dm dd x R ra t).runs_label (fun
      | .entry => r_entry hk V dm dd x R ra t
      | .const c u => r_const hk V dm dd cal x R ra t c u
      | .memo v => r_memo hk V dm dd x R ra t v
      | .miss v => r_miss hk V dm dd x R ra t v
      | .app a b => r_app hk V dm dd cal x R ra t a b
      | .bin tag a b g => r_bin hk V dm dd cal x R ra t tag a b g
      | .lett ty v b => r_let hk V dm dd cal x R ra t ty v b
      | .proj sn i e => r_proj hk V dm dd cal x R ra t sn i e
      | .put r g => r_put hk V dm dd x R ra t r g) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, kept_refl t, rfl, hal, hargs, hacc, hstk, hdd⟩ hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.F11.Rapp.Old.GoM
