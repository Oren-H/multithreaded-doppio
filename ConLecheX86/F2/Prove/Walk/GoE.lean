import ConLecheX86.F2.Prove.Walk.GoEEntry
import ConLecheX86.F2.Prove.Walk.GoEBvar
import ConLecheX86.F2.Prove.Walk.GoEMiss
import ConLecheX86.F2.Prove.Walk.GoEApp
import ConLecheX86.F2.Prove.Walk.GoEBin
import ConLecheX86.F2.Prove.Walk.GoEMk
import ConLecheX86.F2.Prove.Walk.GoELet
import ConLecheX86.F2.Prove.Walk.GoEProj
import ConLecheX86.F2.Prove.Walk.GoEOut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk

variable [XHost]

theorem goE_meets_at {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm) (ih : GoEBelow V dm dd) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_e k) :
    (goEC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_go_e") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (GoE.cuts V dd x R ra t).runs_label (fun c => match c with
      | .entry => GoE.r_entry hk x R ra t hargs hacc hstk hdd hal
      | .bvar => GoE.r_bvar hk x R ra t hargs hacc hstk hdd hal
      | .miss => GoE.r_miss hk x R ra t hargs hacc hstk hdd hal
      | .app f a => GoE.r_app hk ih x R ra t hargs hacc hstk hdd hal f a
      | .appF a c f' => GoE.r_appF hk ih x R ra t hargs hacc hstk hdd hal a c f'
      | .appA c f' a' => GoE.r_appA hk cal x R ra t hargs hacc hstk hdd hal c f' a'
      | .bin lam ty b => GoE.r_bin hk ih x R ra t hargs hacc hstk hdd hal lam ty b
      | .binT lam b c ty' => GoE.r_binT hk cal x R ra t hargs hacc hstk hdd hal lam b c ty'
      | .letE ty v b => GoE.r_letE hk ih x R ra t hargs hacc hstk hdd hal ty v b
      | .letT v b c ty' => GoE.r_letT hk ih x R ra t hargs hacc hstk hdd hal v b c ty'
      | .letV b c ty' v' => GoE.r_letV hk cal x R ra t hargs hacc hstk hdd hal b c ty' v'
      | .proj sn i e => GoE.r_proj hk ih x R ra t hargs hacc hstk hdd hal sn i e
      | .projE sn i c e' => GoE.r_projE hk cal x R ra t hargs hacc hstk hdd hal sn i c e'
      | .out c r => GoE.r_out hk x R ra t hargs hacc hstk hdd hal c r) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ hmem
  · exact Contract.Meets.of_large hdd _

/-- **`inst_rev_go_e` meets its contract**, at every reservation, when the makers meet theirs. -/
theorem goE_meets {V : Tables2} {dm : Nat} (cal : CalleesM V dm) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_e k) :
    ∀ dd, (goEC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_go_e") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact goE_meets_at cal (fun dd' h => ih dd' h) hk

end ConLecheX86.F2.Prove.Walk
