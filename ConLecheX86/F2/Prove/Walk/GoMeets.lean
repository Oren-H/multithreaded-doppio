import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.Walk.GoInduct
import ConLecheX86.F2.Prove.Walk.GoM
import ConLecheX86.F2.Prove.Walk.GoP
import ConLecheX86.F2.Prove.Walk.GoText
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.RangeText
import ConLecheX86.F2.Prove.Walk.Inst1N
import ConLecheX86.Compose.Bridge.Room

namespace ConLecheX86.F2.Prove.Walk

open X86WP ConLecheX86.Prove.Store

variable [XHost]

theorem go_meets {V : Tables2} {dm : Nat} (cal : CalleesM V dm) {km kp : Nat}
    (hkm : XInfixAt GoCode.code_inst_rev_go_m km) (hkp : XInfixAt GoCode.code_inst_rev_go_p kp) :
    ∀ dd, (goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m") ∧
      (goMC V dm false dd).Meets dd (Kraken.Labels.label! "inst_rev_go_p") :=
  go_induct (fun _ ih => GoM.goM_meets_at cal ih hkm) (fun _ ih => GoP.goP_meets_at cal ih hkp)

end ConLecheX86.F2.Prove.Walk
