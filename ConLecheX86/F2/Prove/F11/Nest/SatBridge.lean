import ConLecheX86.Prove.F11.StreamClosed
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.StreamClosed

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

/-- **The replacement for `hsat`**: when the window test says there is no loose bound variable of index below
`65536`, the model's `bvarB` answers `0` and leaves the state.  This is `BvOK T x g j` at `y`. -/
theorem bvarB_zero_of_window (T : TierI) {sg : RState} {y : Handle}
    (hwf : sg.store.WF) (hv : (sg.store.viewE? y).isSome = true) (h32 : y < 2 ^ 32)
    (hw : hasLooseBVarInH 0 65536 y sg = .ok (false, sg)) :
    @bvarB RState T.I coreWalkFuel y sg = .ok (0, sg) := by
  obtain ⟨E, hE⟩ := dec_of_view hwf hv
  have hrun : hasLooseBVarInH 0 65536 y sg = .ok (decide (0 < E.bvarBound), sg) :=
    ConLecheX86.Prove.F5.HLB.hasLooseBVarInH_run (by
      first
        | show looseBVarInS sg.store 65536 y 0 = some (decide (0 < E.bvarBound))
        | simp only [reduceIte]
      exact lbi_spec hwf (by decide) hE)
  have hb0 : E.bvarBound = 0 := by
    have h2 := hrun.symm.trans hw
    simp only [Except.ok.injEq, Prod.mk.injEq] at h2
    have h3 : decide (0 < E.bvarBound) = false := h2.1
    simp only [decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero] at h3
    exact h3
  have hbr : @bvarB RState T.I coreWalkFuel y sg = .ok (bvAns sg.store y, sg) := by
    have h4 := @bvarB_run RState T.I sg (by rw [T.store_eq]; exact hwf) y
      (by rw [T.store_eq]; exact hv) h32
    rwa [T.store_eq] at h4
  rw [hbr]
  have hans : bvAns sg.store y = 0 := by
    unfold bvAns
    split
    · rw [bvP_of_dec hE]; exact hb0
    · next hns =>
      obtain ⟨hle, hex⟩ := ConLecheX86.Link.lbr_spec hwf hE
      rw [hex (Nat.lt_of_le_of_ne hle hns)]
      exact hb0
  rw [hans]

end ConLecheX86.F2.Prove.F11.Nest.Cont
