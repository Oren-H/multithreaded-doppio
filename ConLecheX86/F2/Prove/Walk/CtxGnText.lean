import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.Walk.CtxGnCode
import ConLecheX86.F2.Prove.Ctx.PlaceCode

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Walk.CtxGnCode

set_option maxRecDepth 100000 in
theorem code_eq_text : code ++ ConLecheX86.F2.Prove.Ctx.PlaceCode.codeK = ConLecheX86.Text.Version37.fn.close_keep := by rfl

theorem placed [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.close_keep k) :
    XInfixAt code_gn k ∧ XInfixAt code_gn_old (k + code_gn.length) ∧ XInfixAt ConLecheX86.F2.Prove.Ctx.PlaceCode.codeK (k + code.length) := by
  rw [← code_eq_text] at hk
  have h : XInfixAt code k := hk.append_left
  exact ⟨h.append_left, h.append_right, hk.append_right⟩

end ConLecheX86.F2.Prove.Walk.CtxGnCode
