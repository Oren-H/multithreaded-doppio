import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinCuts
import ConLecheX86.M4a.NatPinsLink
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Repair1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.NatPins

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

/-- A decoding expression handle is an expression node (DMV's `dec_nodes`, the second half). -/
theorem exprNode_of_decodeE {st : Store} {h : Handle} {E : Expr} (hd : st.decodeE h = some E) : ExprNode st h := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd
  | some w => exact ⟨w, ConLecheX86.Link.node?_of_viewE hv⟩

theorem sc0_ext_node {n r e e' : Handle} {st st' : Store} {N : Name} {R E : Expr} (hwf : st.WF)
    (hn : st.decodeN n = some N) (hr : st.decodeE r = some R) (he : st.decodeE e = some E)
    (h : substConst0HF2 n r st e = some (e', st')) :
    st.Ext st' ∧ st'.WF ∧ ExprNode st' e' ∧ st'.decodeE e' = some (Expr.substConst0 N R E) := by
  obtain ⟨hg, hd⟩ := ConLecheX86.Link.NatPins.substConst0H_specF2 e hwf hn hr he h
  obtain ⟨hwf', hx⟩ := hg.wf_ext hwf
  exact ⟨hx, hwf', exprNode_of_decodeE hd, hd⟩

variable [X86WP.XHost]

/-- **A one-hypothesis statement appended** (`subst_const0` of the hypothesis to `h₁'` at `st₁`, of the equation to
`e'` at `st₂`). -/
theorem ExOK.stmt1 {st st₁ st₂ : Store} {done : List (List Handle × Handle)} {h₁' e' : Handle}
    (h : ExOK st done []) (x₁ : st.Ext st₁) (x₂ : st₁.Ext st₂) (n₁ : ExprNode st₁ h₁') (ne : ExprNode st₂ e') :
    ExOK st₂ (done ++ [([h₁'], e')]) [] := by
  refine ((h.ext x₁).ext x₂).snoc_stmt (fun y hy => ?_) ne
  rw [List.mem_singleton] at hy
  rw [hy]; exact exprNode_ext x₂ n₁

/-- **A two-hypothesis statement appended** (the hypotheses to `h₁'` at `st₁` and `h₂'` at `st₂`, the equation to
`e'` at `st₃`). -/
theorem ExOK.stmt2 {st st₁ st₂ st₃ : Store} {done : List (List Handle × Handle)} {h₁' h₂' e' : Handle}
    (h : ExOK st done []) (x₁ : st.Ext st₁) (x₂ : st₁.Ext st₂) (x₃ : st₂.Ext st₃) (n₁ : ExprNode st₁ h₁')
    (n₂ : ExprNode st₂ h₂') (ne : ExprNode st₃ e') :
    ExOK st₃ (done ++ [([h₁', h₂'], e')]) [] := by
  refine (((h.ext x₁).ext x₂).ext x₃).snoc_stmt (fun y hy => ?_) ne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with hy | hy
  · rw [hy]; exact exprNode_ext x₃ (exprNode_ext x₂ n₁)
  · rw [hy]; exact exprNode_ext x₃ n₂

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
