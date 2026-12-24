import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Walk.GoText
import ConLecheX86.F2.Prove.Walk.GoMeets
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86Text.F2
import ConLecheX86.Hand.Memo.RangeCode
import ConLecheX86.Hand.Memo.DoorCode
import ConLecheX86.Hand.Memo.DoorMeets
import ConLecheX86.Hand.Memo.Inst1Code
import ConLecheX86.Hand.Memo.RangeWhole
import ConLecheX86.F2.Prove.Walk.WnGText
import ConLecheX86.F2.Prove.Walk.WnBackText
import ConLecheX86.F2.Prove.Walk.WkClear
import ConLecheX86.F2.Prove.Walk.WnClear
import ConLecheX86.F2.Prove.Walk.WnOld
import ConLecheX86.F2.Prove.Store.MkApp2Far

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk

set_option maxRecDepth 8192

open X86WP

/-- `inst_rev_m.s` begins with the blocks of `inst_rev_range_m`, `inst_rev_range_c` and `inst1_m`. -/
theorem range_text_take : ConLecheX86.Text.Version37.fn.inst_rev_m.take 488 =
    ConLecheX86.F2.Prove.Kept.DoorCode.code_inst_rev_range_m ++ (ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_c ++
      ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m) := by
  rfl

variable [XHost]

/-- Where the three doors sit in a placement of `inst_rev_m.s`. -/
theorem doors_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) :
    ∃ kc k1, XInfixAt ConLecheX86.F2.Prove.Kept.DoorCode.code_inst_rev_range_m k ∧ XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_c kc ∧
      XInfixAt ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m k1 := by
  rw [← List.take_append_drop 488 ConLecheX86.Text.Version37.fn.inst_rev_m, range_text_take] at hk
  have h := hk.append_left
  exact ⟨_, _, h.append_left, h.append_right.append_left, h.append_right.append_right⟩

end ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.Range

open X86WP ConLecheX86.Prove.Store

variable [XHost]

theorem rangeS_meets_text [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) {V : Tables2} {dm : Nat} (cal : CalleesM V dm)
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (en : BitVec 32) (dd : Nat) (lows : List (BitVec 32)) :
    (ConLecheX86.F2.Prove.Walk.Wn.rangeSC (ConLecheX86.F2.Prove.Kept.MemoTable.imT0E V g en) dm dd lows en).Meets dd (Kraken.Labels.label! "inst_rev_range_c") :=
  let ⟨_, _, _, hc, _⟩ := doors_infix hk
  let ⟨_, hl⟩ := ConLecheX86.F2.Prove.Store.MkApp.FarOK.low
  let ⟨_, _, _, _, hko, hkz⟩ := wn_infix hk
  let ⟨_, hw⟩ := cal.wk
  let ⟨_, _, _, _, _, _, q⟩ := WkCode.placed hw
  let ⟨_, _, hkm, hkp⟩ := go_infix hk
  have hg := go_meets cal hkm hkp
  ConLecheX86.F2.Prove.Kept.RangeMF3.rangeMF3_meets_num hc hl (ConLecheX86.F2.Prove.Walk.Wn.turn_meets q.clear (ConLecheX86.F2.Prove.Walk.Wn.clear_meets hkz cal.zero))
    (ConLecheX86.F2.Prove.Walk.GoN.walkN_text cal hk en) (fun dd' => (hg dd').2) (ConLecheX86.F2.Prove.Walk.Wn.oldW_meets hko cal.wrap) (fun dd' => (hg dd').1) dd lows

/-- **`inst_rev_range_c` meets `Wn.rangeShC (imT V g) dm dd`** at every placement of the text, from the callees. -/
theorem rangeSh_meets_text [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) {V : Tables2} {dm : Nat} (cal : CalleesM V dm)
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Wn.rangeShC (ConLecheX86.F2.Prove.Kept.MemoTable.imT V g) dm dd).Meets dd (Kraken.Labels.label! "inst_rev_range_c") :=
  let ⟨_, _, _, hc, _⟩ := doors_infix hk
  let ⟨_, hl⟩ := ConLecheX86.F2.Prove.Store.MkApp.FarOK.low
  let ⟨_, _, _, _, hko, hkz⟩ := wn_infix hk
  let ⟨_, hw⟩ := cal.wk
  let ⟨_, _, _, _, _, _, q⟩ := WkCode.placed hw
  let ⟨_, _, hkm, hkp⟩ := go_infix hk
  have hg := go_meets cal hkm hkp
  ConLecheX86.F2.Prove.Kept.RangeMF3.rangeMF3_meets_code hc hl (ConLecheX86.F2.Prove.Walk.Wn.turn_meets q.clear (ConLecheX86.F2.Prove.Walk.Wn.clear_meets hkz cal.zero))
    (ConLecheX86.F2.Prove.Walk.GoN.walkN_text cal hk) (fun dd' => (hg dd').2) (ConLecheX86.F2.Prove.Walk.Wn.oldW_meets hko cal.wrap) (fun dd' => (hg dd').1) dd

/-- **`inst_rev_range_m` meets `rangeC (imT V g) dm dd`** at every reservation and every image `g` of the kept
memo tables, given the callees and both walks at every reservation at `V`. -/
theorem rangeM_meets_text [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) {V : Tables2}
    {dm : Nat} (cal : CalleesM V dm)
    (hgo : ∀ dd', (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m") ∧
      (ConLecheX86.F2.Prove.Walk.GoP.goPC V dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p"))
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT V g) dm dd).Meets dd
      (Kraken.Labels.label! "inst_rev_range_m") :=
  let ⟨_, _, hm, _, _⟩ := doors_infix hk
  let ⟨_, _, _, _, hko, _⟩ := wn_infix hk
  ConLecheX86.F2.Prove.Kept.DoorMeets.rangeDoor_meets_code hm (fun dd' => rangeSh_meets_text hk cal g dd') (ConLecheX86.F2.Prove.Walk.Wn.oldW_meets hko cal.wrap)
    (fun dd' => (hgo dd').1) dd

end ConLecheX86.F2.Prove.Walk.Range
