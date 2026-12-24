import ConLecheX86.Hand.F2.Prove.F9.UcLinkWholeR
import ConLecheX86.F2.Prove.F9.UnTopC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.Resolve (EArg unresClass stopLabel)
open ConLecheX86.F2.Prove.F9.Resolve (unresDC)
open ConLecheX86.F2.Prove.F9.Un (ucTopN)
open ConLecheX86.F2.Prove.Walk.Wn (NumCells)

namespace ConLecheX86.F2.Prove.F9.Uc

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

theorem pre_eq_ucN (L : CvLink T.V) (nd : Nat) (a : ConLecheX86.F2.Prove.F7.KArgs T.V EArg) (t : MachineData) :
    (unresDC T nd).pre a t = (ucTopN.pre (gOf T L a) t ∗ (restV T L a ∗ memRegion (a.S + 3920#64) 8)) := by
  rw [pre_eq T L.toUcLink nd a t]
  simp only [ucTopN, ucTopC, gOf, cOf, restU, restV, L.rest_num]
  generalize NumCells a.S (L.num a.x.kept) = N0
  ac_rfl

theorem unresDC_of_ucTopN {nd : Nat} (L : CvLink T.V) (hnd : 112 ≤ nd)
    (hU : ucTopN.Meets 0 (Kraken.Labels.label! "unres_walk")) :
    (unresDC T nd).Meets 0 (Kraken.Labels.label! "unres_walk") := by
  refine Contract.Meets.refine hU ?_
  intro a t m R hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hdi, hlive⟩, hrep, hφ, -, hslack, hneed⟩, hsorry⟩ := hargs
  obtain ⟨hka, -, harea⟩ := hacc
  have hlen := (L.memo a.fe a.x.img a.x.kept a.σ hrep.2.2.2.2).1
  refine ⟨gOf T L a, restV T L a ∗ memRegion (a.S + 3920#64) 8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pre_eq_ucN T L nd a t.noMem]; exact entails_refl _
  · exact ⟨args_of T L.toUcLink (Nat.le_trans (by decide) hnd) a t.noMem h14 h15 hdi hlive hrep hφ hslack hneed hsorry, L.num_ok _,
      Nat.le_trans (Nat.add_le_add_left hnd _) hneed⟩
  · exact ⟨acc_of T L.toUcLink a t.noMem hka harea hlen, L.accN a.S a.B a.x.kept hka.2.2.2.2⟩
  · intro s h hh
    simp only [ucTopN, pure_sepConj] at hh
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

theorem unres_walk_meets_viewM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {nd : Nat} (hnd : 112 ≤ nd)
    {L2 : ConLecheX86.Model.Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)
    (hU : ucTopN.Meets 0 (Kraken.Labels.label! "unres_walk")) :
    (unresDC T nd).Meets 0 (Kraken.Labels.label! "unres_walk") := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  exact unresDC_of_ucTopN ⟨_, K, I, I_eq, cn⟩ (cvLinkOfWholeM M LW) hnd hU

end ConLecheX86.F2.Prove.F9.Uc
