import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.Walk.RangeText
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Prove.Walk.WnGText
import ConLecheX86.F2.Prove.Walk.WnClear
import ConLecheX86.F2.Prove.Walk.WnOld
import ConLecheX86.Hand.Memo.Inst1Meets

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk.Inst1M

open X86WP ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

variable [XHost]

theorem memo_inst1_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.inst_rev_m k) :
    ∃ k', XInfixAt ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m k' := by
  obtain ⟨_, _, _, _, h⟩ := doors_infix hk
  exact ⟨_, h⟩

/-- **`inst1_m` meets `inst1C (imT V g) dm dd`** at every reservation and every image `g` of the kept memo
tables, given the callees at `V`. It runs the numbered walk, which the callees and the text give (`GoN.goNC_meets_text`), as they give
`inst_rev_n_clear` and `inst_rev_n_old`; for a value with variables of its own the older walk `inst_rev_go_m`. -/
theorem inst1M_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.inst_rev_m k) {V : Tables2}
    {dm : Nat} (cal : CalleesM V dm)
    (hgo : ∀ dd', (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m") ∧
      (ConLecheX86.F2.Prove.Walk.GoP.goPC V dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p"))
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT V g) dm dd).Meets dd (Kraken.Labels.label! "inst1_m") :=
  let ⟨_, h⟩ := memo_inst1_infix hk
  let ⟨_, _, _, _, hko, hkz⟩ := wn_infix hk
  ConLecheX86.F2.Prove.Kept.Inst1MF3.inst1MF3_meets_code h (Wn.clear_meets hkz cal.zero) (GoN.goNC_meets_text cal hk) (Wn.oldW_meets hko cal.wrap)
    (fun dd' => (hgo dd').1) dd

end ConLecheX86.F2.Prove.Walk.Inst1M
