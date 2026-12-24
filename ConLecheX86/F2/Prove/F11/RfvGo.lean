import ConLecheX86.F2.Prove.F11.RfvGoREntry
import ConLecheX86.F2.Prove.F11.RfvGoRMemo2
import ConLecheX86.F2.Prove.F11.RfvGoRMissLP
import ConLecheX86.F2.Prove.F11.RfvGoRProj
import ConLecheX86.F2.Prove.F11.RfvGoRFvar
import ConLecheX86.F2.Prove.F11.RfvGoRMissApp
import ConLecheX86.F2.Prove.F11.RfvGoRMissLam
import ConLecheX86.F2.Prove.F11.RfvGoRMissPi
import ConLecheX86.F2.Prove.F11.RfvGoRApp
import ConLecheX86.F2.Prove.F11.RfvGoRLet
import ConLecheX86.F2.Prove.F11.RfvGoRPut
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.RfvGoArm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rfv.GoM
open ConLecheX86.F2.Prove.Walk.Wn (NumSt Place IsPlace)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM

open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rfv

variable [XHost]

abbrev MissAt (V : Tables2) (dm dd : Nat) (v : NodeE) : Prop :=
  ∀ (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (pl : Place) (c0 : NumSt),
    (ConLecheX86.F2.Prove.F11.Rfv.GoM.cuts V dm dd x R ra t).Region (GoOut V dm dd x R ra t) (.miss v pl c0)

/-- The region of a cut, for every entry. -/
abbrev RegionAt (V : Tables2) (dm dd : Nat) (c : Cut V) : Prop :=
  ∀ (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData),
    (ConLecheX86.F2.Prove.F11.Rfv.GoM.cuts V dm dd x R ra t).Region (GoOut V dm dd x R ra t) c

theorem r_miss_of {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat)
    (happ : ∀ a b, MissAt V dm dd (.app a b)) (hlam : ∀ a b, MissAt V dm dd (.lam a b))
    (hpi : ∀ a b, MissAt V dm dd (.forallE a b))
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) (pl : Place) (c0 : NumSt) :
    (ConLecheX86.F2.Prove.F11.Rfv.GoM.cuts V dm dd x R ra t).Region (GoOut V dm dd x R ra t)
      (.miss v pl c0) := by
  match v with
  | .app a b => exact happ a b x R ra t pl c0
  | .lam a b => exact hlam a b x R ra t pl c0
  | .forallE a b => exact hpi a b x R ra t pl c0
  | .letE a b c => exact r_miss_let hk V dm dd x R ra t pl c0 a b c
  | .proj sn i e => exact r_miss_proj hk V dm dd x R ra t pl c0 sn i e
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .natLit _ | .strLit _ =>
    intro s hpre
    obtain ⟨-, -, -, -, -, hcp, -⟩ := hpre
    exact (show False from hcp).elim

theorem go_meets_of_arms {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2)
    (dm dd : Nat) (hc : RfvCallees V dm) (hb : RBelow V dm dd)
    (hfvar : ∀ i ty, RegionAt V dm dd (.fvar i ty))
    (hmapp : ∀ a b, MissAt V dm dd (.app a b)) (hmlam : ∀ a b, MissAt V dm dd (.lam a b))
    (hmpi : ∀ a b, MissAt V dm dd (.forallE a b))
    (happ : ∀ pl a b a2 st1 g, RegionAt V dm dd (.app pl a b a2 st1 g))
    (hlam : ∀ pl a b a2 st1 g, RegionAt V dm dd (.lam pl a b a2 st1 g))
    (hlet : ∀ pl a b c c0, RegionAt V dm dd (.lett pl a b c c0))
    (hput : ∀ pl r g, RegionAt V dm dd (.put pl r g)) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW (goC V dm dd) (RBack goRun dd) dd (Kraken.Labels.label! "ib_replace_fvars_go") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (ConLecheX86.F2.Prove.F11.Rfv.GoM.cuts V dm dd x R ra t).runs_label (fun
      | .entry => r_entry hk V dm dd x R ra t
      | .fvar i ty => hfvar i ty x R ra t
      | .memo v => r_memo hk V dm dd hc x R ra t v
      | .miss v pl c0 => r_miss_of hk V dm dd hmapp hmlam hmpi x R ra t v pl c0
      | .app pl a b a2 st1 g => happ pl a b a2 st1 g x R ra t
      | .lam pl a b a2 st1 g => hlam pl a b a2 st1 g x R ra t
      | .lett pl a b c c0 => hlet pl a b c c0 x R ra t
      | .proj pl sn i e c0 => r_proj hk V dm dd hc hb x R ra t pl c0 sn i e
      | .put pl r g => hput pl r g x R ra t) .entry rfl ⟨rfl, EF.of hargs hacc hstk hal hdf hdd⟩ hmem
  · exact ConLecheX86.F2.Prove.Walk.Whole.MeetsW.of_large hdd _

theorem go_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat)
    (hc : RfvCallees V dm) (hb : RBelow V dm dd) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW (goC V dm dd) (RBack goRun dd) dd (Kraken.Labels.label! "ib_replace_fvars_go") :=
  go_meets_of_arms hk V dm dd hc hb
    (fun i ty x R ra t => r_fvar hk V dm dd hb x R ra t i ty)
    (fun a b x R ra t pl c0 => r_miss_app hk V dm dd hb x R ra t pl c0 a b)
    (fun a b x R ra t pl c0 => r_miss_lam hk V dm dd hb x R ra t pl c0 a b)
    (fun a b x R ra t pl c0 => r_miss_pi hk V dm dd hc hb x R ra t pl c0 a b)
    (fun pl a b a2 st1 g x R ra t => r_app hk V dm dd hc x R ra t pl a b a2 st1 g)
    (fun pl a b a2 st1 g x R ra t => r_lam hk V dm dd hc x R ra t pl a b a2 st1 g)
    (fun pl a b c c0 x R ra t => r_let hk V dm dd hc hb x R ra t pl c0 a b c)
    (fun pl r g x R ra t => r_put hk V dm dd x R ra t pl r g)

end ConLecheX86.F2.Prove.F11.Rfv.GoM
