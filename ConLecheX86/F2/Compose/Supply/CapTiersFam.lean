import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Prove.F9.ClCheckCapTierViewM
import ConLecheX86.Compose.Supply.CapTiersFam

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG Outer)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM CapPureM)
open ConLecheX86.F2.Prove.F9.ClCheckCap (twCM VTCM v_tierCM t_argsCM)
open ConLecheX86.F2.Flush.Tiers (Args reads inWords)
open ConLecheX86.Prove.F0.Layout (cellsAt)
open ConLecheX86.Compose.OuterCap (smallBit_full)

namespace ConLecheX86.F2.Prove.F9.ClCheckJoin

section

variable [XHost] {L2 : Lim2} (F11 Front : Outer L2) (Mc : LMap) (Ln : Nat)

theorem vw_capPureM (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front Mc Ln) M S B σ g ⊢
      ⌜CapPureM Mc Ln σ g.o.2⌝ ∗
        ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front Mc Ln) M S B σ g := by
  intro hh h
  rw [pure_sepConj]
  refine ⟨?_, h⟩
  have h' := h
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole] at h'
  simp only [SepProp.sepConj] at h'
  obtain ⟨_, h₂, -, -, -, hr⟩ := h'
  simp only [ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW, SepProp.sepConj] at hr
  obtain ⟨_, _, -, -, -, _, _, -, -, hc, -⟩ := hr
  rw [ConLecheX86.F2.Compose.OuterCap.theOuterCM_cells] at hc
  simp only [SepProp.sepConj] at hc
  obtain ⟨_, _, -, -, -, _, _, -, -, hp, -⟩ := hc
  exact hp.2

/-- **The eight words at a full-map call**: `twCM` with the small word taken from the map (`0`) instead of the
cap ghost. The other seven are `twCM`'s, so `inWords` is literally the same list. -/
def twFM (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) : Args :=
  { twCM F11 Front Mc Ln σ g with small := 0 }

/-- At a ghost that keeps the tie with a full map the two `Args` are the same. -/
theorem twCM_eq_twFM (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) (h : g.o.2.small = 0#64) :
    twCM F11 Front Mc Ln σ g = twFM F11 Front Mc Ln σ g := by
  simp [twFM, twCM, h]

/-- **Nothing satisfies the rest of the view at a ghost that breaks the tie at a full map**: `VTCM` carries
`⌜CapPureM Mc Ln σ g.o.2⌝`, whose `CapTie` half says the cap word is `smallBit Ln`, and that is `0#64` when the
map is full (`smallBit_full`). -/
theorem vtcm_vacuous (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln))
    (hLn : ConLecheX86.F2.Model.Layout.W_END ≤ Ln) (hsm : g.o.2.small ≠ 0#64) :
    ∀ hh, ¬ (VTCM F11 Front Mc Ln M S B σ g).holds hh := by
  intro hh h
  simp only [VTCM, pure_sepConj] at h
  exact hsm (by rw [h.2.1.2.1, smallBit_full hLn])

/-- **`v_tier` at `twFM`**, by cases on the cap word: equal `Args`, or a view nothing satisfies. -/
theorem v_tierFM (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln))
    (hLn : ConLecheX86.F2.Model.Layout.W_END ≤ Ln) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front Mc Ln) M S B σ g =
      ((reads S (twFM F11 Front Mc Ln σ g) ∗ cellsAt S (inWords (twFM F11 Front Mc Ln σ g))) ∗
        VTCM F11 Front Mc Ln M S B σ g) := by
  rw [v_tierCM F11 Front Mc Ln M S B σ g]
  by_cases hsm : g.o.2.small = 0#64
  · rw [twCM_eq_twFM F11 Front Mc Ln σ g hsm]
  · exact ConLecheX86.Prove.F9.ClCheckJoin.sep_eq_of_vacuous_right
      (vtcm_vacuous F11 Front Mc Ln M S B σ g hLn hsm)

/-- **`t_args` at `twFM`**: `t_argsCM`'s bounds, with `0 < 2 ^ 64` for the small word. -/
theorem t_argsFM (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front Mc Ln) M S B σ g ⊢
      ⌜(twFM F11 Front Mc Ln σ g).small < 2 ^ 64 ∧
          (twFM F11 Front Mc Ln σ g).P ≤ (twFM F11 Front Mc Ln σ g).A ∧
          (twFM F11 Front Mc Ln σ g).A ≤ ConLecheX86.Model.Layout.C_ARENA_WORDS ∧ (twFM F11 Front Mc Ln σ g).P = (St.rs σ).store.top⌝ ∗
        ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front Mc Ln) M S B σ g := by
  refine entails_trans (t_argsCM F11 Front Mc Ln M S B σ g) (pure_elim (fun hc => ?_))
  exact Entails.pure_right ⟨by simp [twFM], hc.2.1, hc.2.2.1, hc.2.2.2⟩ (Entails.refl _)

end

end ConLecheX86.F2.Prove.F9.ClCheckJoin
