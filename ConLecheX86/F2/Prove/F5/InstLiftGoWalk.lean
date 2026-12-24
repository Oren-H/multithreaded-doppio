import ConLecheX86.F2.Prove.F5.InstLiftGoREntry
import ConLecheX86.F2.Prove.F5.InstLiftGoRMiss
import ConLecheX86.F2.Prove.F5.InstLiftGoRNotapp
import ConLecheX86.F2.Prove.F5.InstLiftGoRBvar
import ConLecheX86.F2.Prove.F5.InstLiftGoROut
import ConLecheX86.F2.Prove.F5.InstLiftGoRApp
import ConLecheX86.F2.Prove.F5.InstLiftGoRBin
import ConLecheX86.F2.Prove.F5.InstLiftGoRLet
import ConLecheX86.F2.Prove.F5.InstLiftGoRProj

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

variable [XHost]

theorem instLiftGo_walk {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) {V : Tables2} {mk dd : Nat} (cal : Callees V mk dd) (x : GoArgs V) {pl : BitVec 64} (hpl : PlOK pl)
    (R : SepProp) (ra : Int64) (t : MachineData) (c : Cut V) (s : MachineData) (hpre : ((cuts V mk dd x pl R ra t).pre c) s) (hm : (((cuts V mk dd x pl R ra t).mem c) s) s.dmem) :
    Runs (Kraken.Labels.label! ((cuts V mk dd x pl R ra t).lab c)) s (OutW V mk dd x R ra t) :=
  (cuts V mk dd x pl R ra t).runs_label (fun
      | .bvar => r_bvar hk V mk dd x pl R ra t cal
      | .miss => r_miss hk V mk dd x pl R ra t cal
      | .notapp => r_notapp hk V mk dd x pl R ra t
      | .appF f a ls => r_appF hk V mk dd x pl R ra t cal f a ls
      | .appA f a f' st1 ls => r_appA hk V mk dd x pl R ra t cal f a f' st1 ls
      | .bin ty b => r_bin hk V mk dd x pl R ra t cal ty b
      | .binT ty b ls => r_binT hk V mk dd x pl R ra t cal ty b ls
      | .binB ty b ty' st1 ls => r_binB hk V mk dd x pl R ra t cal ty b ty' st1 ls
      | .lett ty v b => r_lett hk V mk dd x pl R ra t cal ty v b
      | .letT ty v b ls => r_letT hk V mk dd x pl R ra t cal ty v b ls
      | .letV ty v b ty' st1 ls => r_letV hk V mk dd x pl R ra t cal ty v b ty' st1 ls
      | .letB ty v b ty' v' st1 st2 ls => r_letB hk V mk dd x pl R ra t cal ty v b ty' v' st1 st2 ls
      | .proj => r_proj hk V mk dd x pl R ra t cal
      | .out r ls => r_out hk V mk dd x pl hpl R ra t r ls) c rfl hpre hm

theorem instLiftGo_met_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) {V : Tables2} {mk dd : Nat} (cal : Callees V mk dd) :
    MetGo V mk dd := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (fcuts V mk dd x R ra t).runs_label (fun
      | .entry => r_entry hk V mk dd x R ra t
          (fun s m hp h => instLiftGo_walk hk cal x (pl := 0#64) ⟨.own 0, by show 0 < Walk.Wn.wnSlots; decide, rfl⟩ R ra t .bvar { s with dmem := m } hp h)
          (fun pl hpl s m hp h => instLiftGo_walk hk cal x hpl R ra t .miss { s with dmem := m } hp h)
      | .over => r_over hk V mk dd cal.look x R ra t
          (fun w pl hw hpl s m hp h => Runs.mono (instLiftGo_walk hk cal (x.withWk w) hpl R ra t .miss { s with dmem := m } hp h) (fun _ h => outcome_withWk hw h))) .entry rfl
      ⟨rfl, hdf, hal, hargs, hacc, hstk, hdd⟩ hmem
  · exact ConLecheX86.F2.Prove.Walk.Whole.MeetsW.of_large hdd _

end ConLecheX86.F2.Prove.F5.InstLift.Go
