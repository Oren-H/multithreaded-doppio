import ConLecheX86.F2.Prove.F5.InstLiftGoEEntry
import ConLecheX86.F2.Prove.F5.InstLiftGoEMiss
import ConLecheX86.F2.Prove.F5.InstLiftGoEOut
import ConLecheX86.F2.Prove.F5.InstLiftGoEApp
import ConLecheX86.F2.Prove.F5.InstLiftGoEBin
import ConLecheX86.F2.Prove.F5.InstLiftGoELet
import ConLecheX86.F2.Prove.F5.InstLiftGoEProj

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go.E

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

variable [XHost]

theorem instLiftGoE_walk {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) {V : Tables2} {mk dd : Nat} (cal : Callees V mk dd)
    (hgo : MetGo V mk dd) (x : GoArgs V) {pl : BitVec 64} (hpl : PlOK pl)
    (R : SepProp) (ra : Int64) (t : MachineData) (c : Cut V) (s : MachineData) (hpre : ((cuts V mk dd x pl R ra t).pre c) s) (hm : (((cuts V mk dd x pl R ra t).mem c) s) s.dmem) :
    Runs (Kraken.Labels.label! ((cuts V mk dd x pl R ra t).lab c)) s (OutE V mk dd x R ra t) :=
  (cuts V mk dd x pl R ra t).runs_label (fun
      | .bvar => r_bvar hk V mk dd x pl R ra t hgo
      | .miss => r_miss hk V mk dd x pl R ra t
      | .app f a => r_app hk V mk dd x pl R ra t cal f a
      | .appF f a ls => r_appF hk V mk dd x pl R ra t cal f a ls
      | .appA f a f' st1 ls => r_appA hk V mk dd x pl R ra t cal f a f' st1 ls
      | .bin ty b => r_bin hk V mk dd x pl R ra t cal ty b
      | .binT ty b ls => r_binT hk V mk dd x pl R ra t cal ty b ls
      | .lett ty v b => r_lett hk V mk dd x pl R ra t cal ty v b
      | .letT ty v b ls => r_letT hk V mk dd x pl R ra t cal ty v b ls
      | .letV ty v b ty' st1 ls => r_letV hk V mk dd x pl R ra t cal ty v b ty' st1 ls
      | .proj sn i e => r_proj hk V mk dd x pl R ra t cal sn i e
      | .projE sn i e ls => r_projE hk V mk dd x pl R ra t cal sn i e ls
      | .out r ls => r_out hk V mk dd x pl hpl R ra t r ls) c rfl hpre hm

theorem instLiftGoE_met_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) {V : Tables2}
    {mk dd : Nat} (cal : Callees V mk dd) (hgo : MetGo V mk dd) :
    MetEdge V mk dd := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact front cal.look hk (x := x) (R := R) (ra := ra) ⟨hal, hargs, hacc, hstk, hdd⟩ hdf hmem
      (fun s hp hm => instLiftGoE_walk hk cal hgo x (pl := 0#64) ⟨.own 0, by show 0 < Walk.Wn.wnSlots; decide, rfl⟩ R ra t .bvar s hp hm)
      (fun x' pl hpl _ s hp hm => instLiftGoE_walk hk cal hgo x' hpl R ra t .miss s hp hm)
  · exact ConLecheX86.F2.Prove.Walk.Whole.MeetsW.of_large hdd _

end ConLecheX86.F2.Prove.F5.InstLift.Go.E
