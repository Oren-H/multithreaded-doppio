import ConLecheX86.Prove.View.HFacts
import ConLecheX86.Prove.F7.DefeqIface
import ConLecheX86.Prove.F11.DpinsCallees

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin (PinsOK gH)

namespace ConLecheX86.Prove.View

variable {fe : EnvV} {st : Store} {hs : List (BitVec 32)}

/-- A level list that decodes to `[]` views as `[]`. -/
theorem viewLs_nil_of_decode {h : Handle} (hd : st.decodeLs h = some []) : st.viewLs? h = some [] := by
  obtain ⟨l, hv, -, hl⟩ := decodeLs_inv hd
  cases l with
  | nil => exact hv
  | cons u us =>
    simp only [decodeLList, opt2] at hl
    split at hl <;> cases hl

/-- An expression handle that decodes to the constant `k.name` with no levels is pinned to `fe.wk.get k`. -/
theorem pinnedConst_of_decode (hwf : st.WF) (hk : WkOK st fe.wk) {k : WkN} {h : Handle}
    (hd : st.decodeE h = some (.const k.name [])) : F7.Arm.PinnedConst st fe k h := by
  obtain ⟨nh, ush, hv, -, -, hn, hus⟩ := decodeE_const_inv hd
  have e1 : nh = fe.wk.get k := decodeN_inj hwf hn (hk k)
  subst e1
  exact ⟨ush, hv, viewLs_nil_of_decode hus⟩

/-- **`Arm.HSlots`'s pin-level half** (slots 70, 71: `Nat.zero`, `Nat.succ`). -/
theorem hslots_of_pins (hwf : st.WF) (hk : WkOK st fe.wk) (hbi : PinsOK st hs) :
    hs.length = 4096 ∧ F7.Arm.PinnedConst st fe .natZeroName (F7.Arm.slotH hs 70) ∧
      F7.Arm.PinnedConst st fe .natSuccName (F7.Arm.slotH hs 71) :=
  ⟨hbi.1, pinnedConst_of_decode (k := .natZeroName) hwf hk (hbi.2 70 _ gH_natZero),
    pinnedConst_of_decode (k := .natSuccName) hwf hk (hbi.2 71 _ gH_natSucc)⟩

end ConLecheX86.Prove.View
