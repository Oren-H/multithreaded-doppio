import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.M1.LinkBase
import ConLecheX86.Prove.F11.Blk.InstallForms

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf (LiveNm)

namespace ConLecheX86.Prove.F11.Tbl.TabLiveB

/-- A name that decodes is a NAME node. -/
theorem isNameN_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome = true) : IsNameN st h := by
  rw [Store.decodeN] at hd
  cases hn : st.node? h with
  | none => simp [Store.viewN?, hn] at hd
  | some nd =>
    cases nd with
    | n v => exact ⟨v, hn⟩
    | _ => simp [Store.viewN?, hn] at hd

end ConLecheX86.Prove.F11.Tbl.TabLiveB
