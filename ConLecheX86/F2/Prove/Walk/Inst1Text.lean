import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Walk.RangeText
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.Hand.Memo.Inst1Meets

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk.Inst1M

open X86WP ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

variable [XHost]

theorem memo_inst1_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k) :
    ∃ k', XInfixAt ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m k' := by
  rw [text_split] at hk
  exact ⟨_, hk.append_left.append_right⟩

/-- **`inst1_m` meets `inst1C (imT V g) dm dd`** at every reservation and every image `g` of the kept memo
tables, given the callees and both walks at every reservation at `V`. -/
theorem inst1M_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_rev_m k) {V : Tables2}
    {dm : Nat} (cal : CalleesM V dm)
    (hgo : ∀ dd', (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m") ∧
      (goMC V dm false dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p"))
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (inst1C (ConLecheX86.F2.Prove.Kept.MemoTable.imT V g) dm dd).Meets dd (Kraken.Labels.label! "inst1_m") :=
  let ⟨_, h⟩ := memo_inst1_infix hk
  ConLecheX86.F2.Prove.Kept.Inst1MF3.inst1MF3_meets_code h cal hgo dd

end ConLecheX86.F2.Prove.Walk.Inst1M
