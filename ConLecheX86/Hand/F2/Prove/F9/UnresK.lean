import ConLecheX86.F2.Prove.F9.UcBridge
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.Hand.F2.Prove.F9.R2.UcTop
import ConLecheX86.Hand.F2.Prove.F9.R2.UcGoMeets

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.Resolve (EArg unresClass stopLabel)
open ConLecheX86.F2.Prove.F9.Resolve (unresDC)

namespace ConLecheX86.F2.Prove.F9.Uc

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

/-- **`unres_class` in the knot form.** The function never returns, so the entry facts, the cells and the exit class are
all there is to carry over; `96 ≤ nd` is the stack that `ucTopC` asks for. -/
theorem unresDC_of_ucTopC {nd : Nat} (L : UcLink T.V) (hnd : 96 ≤ nd)
    (hU : ucTopC.Meets 0 (Kraken.Labels.label! "unres_class")) :
    (unresDC T nd).Meets 0 (Kraken.Labels.label! "unres_class") := by
  refine Contract.Meets.refine hU ?_
  intro a t m R hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hdi, hlive⟩, hrep, hφ, -, hslack, hneed⟩, hsorry⟩ := hargs
  obtain ⟨hka, -, harea⟩ := hacc
  have hlen := (L.memo a.fe a.x.img a.x.kept a.σ hrep.2.2.2.2).1
  refine ⟨cOf T L a, restU T L a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pre_eq T L nd a t.noMem]; exact entails_refl _
  · exact args_of T L hnd a t.noMem h14 h15 hdi hlive hrep hφ hslack hneed hsorry
  · exact acc_of T L a t.noMem hka harea hlen
  · intro s h hh
    simp only [ucTopC, pure_sepConj] at hh
    exact hh.1.elim
  · intro s h
    exact h.elim
  · intro l s hends
    obtain ⟨hgu, hclass⟩ := hends
    refine ⟨hgu, ?_⟩
    rcases hclass with hex | ⟨ex, hex, hl⟩
    · exact Or.inr hex
    · left
      have hcl : unresClass a.σ.store a.fe a.a.e = ex := by
        simp only [unresClass]
        rw [show ConLecheX86.Model.unresolvedExitH a.σ.store (a.fe.wk.get .sorryAxName)
          (ConLecheX86.Model.strLitH a.σ.store a.fe a.fe.wk) a.a.e = some ex from hex]
        rfl
      rw [hl, hcl]
      cases ex <;> rfl

/-- **`unres_class` meets `unresDC` at the map's whole view**, from the placement of its code and the contracts of
`lit_ok` at the string mask and of `walk_wrap`. -/
theorem unres_class_meets_viewM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {k nd : Nat} (hnd : 96 ≤ nd)
    {L2 : ConLecheX86.Model.Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)
    (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hL : (ConLecheX86.F2.Prove.F7.LitC.litOkX 2).Meets 16 (Kraken.Labels.label! "lit_ok"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (unresDC T nd).Meets 0 (Kraken.Labels.label! "unres_class") := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  exact unresDC_of_ucTopC ⟨_, K, I, I_eq, cn⟩ (ConLecheX86.F2.Prove.F9.UcM.ucLinkOfWholeM M LW) hnd
    (ConLecheX86.F2.Prove.F9.Uc.R2.unres_class_meets_of hk hL hw
      (fun ans => ConLecheX86.F2.Prove.F9.Uc.R2.uc_go_meets_of_six hk ans))

end ConLecheX86.F2.Prove.F9.Uc
