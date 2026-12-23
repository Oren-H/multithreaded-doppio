import ConLecheX86.Prove.F7.SlcLink
import ConLecheX86.Prove.F7.LitFlags

open Kraken.X64

open ConLecheX86.Model
open ConLeche ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.Prove.F7.LitOk

/-! ## Lookups that hit -/

theorem byteLitH_run {s : RState} {V : EnvV} {hs : List (BitVec 32)} (hw : ∀ k : WkN, slotH hs k.idx = V.wk.get k) :
    (Red.byteLitH V).run s = .ok (found s.store V hs (slotsOf 4), s) := by
  rw [found_byteLitH hw]; rfl

theorem strLitH_run {s : RState} {V : EnvV} {hs : List (BitVec 32)} (hw : ∀ k : WkN, slotH hs k.idx = V.wk.get k) :
    (Red.strLitH V).run s = .ok (found s.store V hs (slotsOf 2), s) := by
  rw [found_strLitH hw]; rfl

end ConLecheX86.Prove.F7.LitOk
