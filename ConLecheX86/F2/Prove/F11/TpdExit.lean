import ConLecheX86.F2.Prove.F11.TpdForm
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.TpdModel
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.TpdExit

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.PartTpd
open_if_ns ConLecheX86.Prove.F11.PartTpd
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.PartTpd

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.TargetParamsDefeq (Args cells regs acc sig)
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code code_eq_text)

variable (T : TierI)

theorem rest_min (a : Args) (fe : EnvV) :
    rest T a fe (ConLecheX86.Prove.F11.PartTpd.nmin a) = Pure.pure (decide (a.M.ds.length = a.eds.length)) := by
  unfold rest
  cases hd : a.M.ds.drop (ConLecheX86.Prove.F11.PartTpd.nmin a) with
  | nil =>
    cases he : a.eds.drop (ConLecheX86.Prove.F11.PartTpd.nmin a) with
    | nil =>
      have hdl := congrArg List.length hd
      have hel := congrArg List.length he
      simp only [List.length_drop, List.length_nil, ConLecheX86.Prove.F11.PartTpd.nmin] at hdl hel
      have hq : a.M.ds.length = a.eds.length := by omega
      rw [decide_eq_true hq]
      first | rfl | simp only [targetParamsDefEqF2] | simp [targetParamsDefEqF2]
    | cons y ys =>
      have hdl := congrArg List.length hd
      have hel := congrArg List.length he
      simp only [List.length_drop, List.length_nil, List.length_cons, ConLecheX86.Prove.F11.PartTpd.nmin] at hdl hel
      have hq : ¬ (a.M.ds.length = a.eds.length) := by omega
      rw [decide_eq_false hq]
      first | rfl | simp only [targetParamsDefEqF2] | simp [targetParamsDefEqF2]
  | cons x xs =>
    cases he : a.eds.drop (ConLecheX86.Prove.F11.PartTpd.nmin a) with
    | nil =>
      have hdl := congrArg List.length hd
      have hel := congrArg List.length he
      simp only [List.length_drop, List.length_nil, List.length_cons, ConLecheX86.Prove.F11.PartTpd.nmin] at hdl hel
      have hq : ¬ (a.M.ds.length = a.eds.length) := by omega
      rw [decide_eq_false hq]
      first | rfl | simp only [targetParamsDefEqF2] | simp [targetParamsDefEqF2]
    | cons y ys =>
      exfalso
      have hdl := congrArg List.length hd
      have hel := congrArg List.length he
      simp only [List.length_drop, List.length_cons, ConLecheX86.Prove.F11.PartTpd.nmin] at hdl hel
      omega

variable [XHost]

/-- The TMAJ's words go back under their existential: the form `sig.xcells` asks for. -/
theorem argCells_cells (a : IArgs T Args) (tm : List (BitVec 64)) :
    argCells T a tm ⊢ TargetParamsDefeq.cells a.a := by
  unfold argCells TargetParamsDefeq.cells
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (Entails.sepExists_right tm (entails_refl _)))))

end
end ConLecheX86.F2.Prove.F11.PartTpd
