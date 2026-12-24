import ConLecheX86.F2.Prove.Walk.GoInduct
import ConLecheX86.F2.Prove.Walk.GoM
import ConLecheX86.F2.Prove.Walk.GoP
import ConLecheX86.F2.Prove.Walk.GoE
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.Inst1N
import ConLecheX86.Compose.Bridge.Room

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

open X86WP ConLecheX86.Prove.Store

variable [XHost]

theorem go_meets {V : Tables2} {dm : Nat} (cal : CalleesM V dm) {km kp : Nat}
    (hkm : XInfixAt GoCode.code_inst_rev_go_m km)
    (hkp : XInfixAt (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e) kp) :
    ∀ dd, (goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m") ∧
      (GoP.goPC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_go_p") := fun dd =>
  ⟨go_induct (fun _ ih => GoM.goM_meets_at cal ih (fun dd' _ => goE_meets cal hkp.append_right dd') hkm) dd,
    GoP.goP_meets_at cal hkp.append_left dd⟩

end ConLecheX86.F2.Prove.Walk
