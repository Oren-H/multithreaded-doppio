import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Walk.GoInduct
import ConLecheX86.F2.Prove.Walk.GoM
import ConLecheX86.F2.Prove.Walk.GoP
import ConLecheX86.F2.Prove.Walk.GoE
import ConLecheX86.F2.Prove.Walk.GoText
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.RangeText
import ConLecheX86.F2.Prove.Walk.Inst1N
import ConLecheX86.Compose.Bridge.Room

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

open X86WP ConLecheX86.Prove.Store

variable [XHost]

theorem go_meets_of {V : Tables2} {dm : Nat} (cal : CalleesM V dm) {km kp : Nat}
    (hkm : XInfixAt GoCode.code_inst_rev_go_m km)
    (hkp : XInfixAt (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e) kp)
    (goM_meets_at : ∀ {dd : Nat}, CalleesM V dm → GoBelow V dm dd → GoEBelow V dm dd → ∀ {k : Nat},
      XInfixAt GoCode.code_inst_rev_go_m k → (goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m"))
    (goP_meets_at : ∀ {dd : Nat}, CalleesM V dm → GoBelow V dm dd → ∀ {k : Nat},
      XInfixAt GoCode.code_inst_rev_go_p k → (goMC V dm false dd).Meets dd (Kraken.Labels.label! "inst_rev_go_p")) :
    ∀ dd, (goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m") ∧
      (goMC V dm false dd).Meets dd (Kraken.Labels.label! "inst_rev_go_p") :=
  go_induct (fun _ ih => goM_meets_at cal ih (fun dd' _ => goE_meets cal hkp.append_right dd') hkm)
    (fun _ ih => goP_meets_at cal ih hkp.append_left)

theorem rangeM_meets_text4_of {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k) {V : Tables2}
    {dm : Nat} (cal : CalleesM V dm)
    (goM_meets_at : ∀ {dd : Nat}, CalleesM V dm → GoBelow V dm dd → GoEBelow V dm dd → ∀ {k : Nat},
      XInfixAt GoCode.code_inst_rev_go_m k → (goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m"))
    (goP_meets_at : ∀ {dd : Nat}, CalleesM V dm → GoBelow V dm dd → ∀ {k : Nat},
      XInfixAt GoCode.code_inst_rev_go_p k → (goMC V dm false dd).Meets dd (Kraken.Labels.label! "inst_rev_go_p"))
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT V g) dm dd).Meets dd
      (Kraken.Labels.label! "inst_rev_range_m") :=
  let ⟨_, _, hkm, hkp⟩ := go_infix hk
  Range.rangeM_meets_text hk cal (go_meets_of cal hkm hkp goM_meets_at goP_meets_at) g dd

theorem go_meets {V : Tables2} {dm : Nat} (cal : CalleesM V dm) {km kp : Nat}
    (hkm : XInfixAt GoCode.code_inst_rev_go_m km)
    (hkp : XInfixAt (GoCode.code_inst_rev_go_p ++ GoCode.code_inst_rev_go_e) kp) :
    ∀ dd, (goMC V dm true dd).Meets dd (Kraken.Labels.label! "inst_rev_go_m") ∧
      (goMC V dm false dd).Meets dd (Kraken.Labels.label! "inst_rev_go_p") :=
  go_induct (fun _ ih => GoM.goM_meets_at cal ih (fun dd' _ => goE_meets cal hkp.append_right dd') hkm)
    (fun _ ih => GoP.goP_meets_at cal ih hkp.append_left)

theorem rangeM_meets_text4 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k) {V : Tables2}
    {dm : Nat} (cal : CalleesM V dm) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT V g) dm dd).Meets dd
      (Kraken.Labels.label! "inst_rev_range_m") :=
  let ⟨_, _, hkm, hkp⟩ := go_infix hk
  Range.rangeM_meets_text hk cal (go_meets cal hkm hkp) g dd

theorem rangeM_meets_checker2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k) {V : Tables2}
    {dm : Nat} (cal : CalleesM V dm) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT V g) dm dd).Meets dd
      (Kraken.Labels.label! "inst_rev_range_m") :=
  rangeM_meets_text4 hk cal g dd

end ConLecheX86.F2.Prove.Walk
