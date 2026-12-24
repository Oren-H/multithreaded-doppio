import ConLecheX86.F2.Prove.F11.FvAtMKey
import ConLecheX86.F2.Prove.F11.FvAtMHole
import ConLecheX86.F2.Prove.F11.FvAtMErase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvCode
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rfv.FvAtM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv

open ConLecheX86.F2.Prove.F11.RfvCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace

theorem fv_map_at_meets_code [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat)
    (hc : RfvCallees V dm)
    (hh : ConLecheX86.F2.Prove.Walk.Whole.MeetsW (holeC V dm dd) (RBack fvRun dd) dd (Kraken.Labels.label! "ib_nest_hole_img")) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW (fvAtC V dm dd) (RBack fvRun dd) dd (Kraken.Labels.label! "ib_fv_map_at") := by
  intro x R ra t hcall hargs hacc hstk
  have hd := Call.reserve_lt hcall
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hk' := fvCode_infix hk
  have hreg : ∀ c : Cut, (cuts V dm dd x R ra t).Region (FvOut V dm dd x R ra t) c := by
    intro c
    cases c
    cases hF : x.F with
    | holeImg ctx prog N => exact r_hole hk' V dm dd hh x R ra t ctx prog N hF
    | keyMap ds holes => exact r_key hk' V dm dd x R ra t ds holes hF
    | erase => exact r_erase hk' V dm dd hc x R ra t hF
    | canon pfvs => exact r_canon hk' V dm dd x R ra t pfvs hF
  exact (cuts V dm dd x R ra t).runs_label hreg .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, hargs, hacc, hstk, hd⟩ hmem

end ConLecheX86.F2.Prove.F11.Rfv.FvAtM
