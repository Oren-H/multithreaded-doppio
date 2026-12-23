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

/-- **`inst_lift_go_e` meets `instLiftGoEC V mk dd` at `dd`**, given its callees at `dd` and `inst_lift_go` at `dd`. -/
theorem instLiftGoE_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) {V : Tables2}
    {mk dd : Nat} (cal : Callees V mk dd) (hgo : (instLiftGoC V mk dd).Meets dd (Kraken.Labels.label! "inst_lift_go")) :
    (instLiftGoEC V mk dd).Meets dd (Kraken.Labels.label! "inst_lift_go_e") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V mk dd x R ra t).runs_label (fun
      | .entry => r_entry hk V mk dd x R ra t
      | .bvar => r_bvar hk V mk dd x R ra t hgo
      | .miss => r_miss hk V mk dd x R ra t
      | .app f a => r_app hk V mk dd x R ra t cal f a
      | .appF f a ls => r_appF hk V mk dd x R ra t cal f a ls
      | .appA f a f' st1 ls => r_appA hk V mk dd x R ra t cal f a f' st1 ls
      | .bin ty b => r_bin hk V mk dd x R ra t cal ty b
      | .binT ty b ls => r_binT hk V mk dd x R ra t cal ty b ls
      | .lett ty v b => r_lett hk V mk dd x R ra t cal ty v b
      | .letT ty v b ls => r_letT hk V mk dd x R ra t cal ty v b ls
      | .letV ty v b ty' st1 ls => r_letV hk V mk dd x R ra t cal ty v b ty' st1 ls
      | .proj sn i e => r_proj hk V mk dd x R ra t cal sn i e
      | .projE sn i e ls => r_projE hk V mk dd x R ra t cal sn i e ls
      | .out r ls => r_out hk V mk dd x R ra t r ls) .entry rfl
      ⟨rfl, hdf, hal, hargs, hacc, hstk, hdd⟩ hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.F5.InstLift.Go.E
