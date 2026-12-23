import ConLecheX86.Compose.FrPost.BiStore
import ConLecheX86.F2.Compose.FrPost.BiStore
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin (PinsOK)
open ConLecheX86.Prove.View (HOKW hOKW)

namespace ConLecheX86.F2.Compose.FrPost

noncomputable def wkTopC (cap : Nat) : WK :=
  match biInitTF2 (Store.empty2 cap) with
  | some (o, _) => o.wk
  | none => default

/-- `wkTopC cap` is the names of the pinned run's slots. -/
theorem wkOfH_topC {cap : Nat} (h1 : 2 ≤ cap) (h2 : cap ≤ 2 ^ 32) {rN : BiSt}
    (hrun : runStepsF2 biStrs biSteps ⟨Store.empty2 cap, emptyH, []⟩ = some rN) :
    wkOfH rN.H = some (wkTopC cap) := by
  obtain ⟨o, ho, -, -⟩ := biStore_biInitT (ConLecheX86.Link.empty2_WF h1 h2) hrun
  have e : wkTopC cap = o.wk := by
    unfold wkTopC
    rw [ho]
  rw [e]
  have ho' := ho
  unfold biInitTF2 at ho'
  rw [hrun] at ho'
  cases hw : wkOfH rN.H with
  | none => simp [hw] at ho'
  | some wk =>
    simp [hw] at ho'
    subst ho'
    rfl

/-- The pinned run's names and slots at `cap`. -/
theorem biStore_pins_runC {cap : Nat} (h1 : 2 ≤ cap) (h2 : cap ≤ 2 ^ 32) {rN : BiSt} {hs : List (BitVec 32)}
    (hrun : runStepsF2 biStrs biSteps ⟨Store.empty2 cap, emptyH, []⟩ = some rN)
    (hH : ConLecheX86.Prove.F10.BiInit.HRel rN.H hs) :
    rN.st.WF ∧ PinsOK rN.st hs ∧ WkOK rN.st (wkTopC cap).names := by
  have hwf0 : (Store.empty2 cap).WF := ConLecheX86.Link.empty2_WF h1 h2
  have hbi : PinsOK rN.st hs :=
    biStore_pinsOK (r0 := ⟨Store.empty2 cap, emptyH, []⟩) hwf0 (by simp [ConLecheX86.Link.FRel]) hrun hH
  obtain ⟨o, ho, -, -⟩ := biStore_biInitT hwf0 hrun
  have hWK := (ConLecheX86.Link.biInitT_specF2 hwf0 ho).2.2.1
  have hwk : WkOK rN.st (wkTopC cap).names := by
    have e : wkTopC cap = o.wk := by
      unfold wkTopC
      rw [ho]
    rw [e]
    exact hWK.names
  exact ⟨(biStore_run_grows hwf0 hrun).1, hbi, hwk⟩

theorem grows_runC {cap : Nat} (h1 : 2 ≤ cap) (h2 : cap ≤ 2 ^ 32) {rN : BiSt}
    (hrun : runStepsF2 biStrs biSteps ⟨Store.empty2 cap, emptyH, []⟩ = some rN) :
    rN.st.WF ∧ ConLecheX86.Link.Kept.Grows (Store.empty2 cap) rN.st :=
  biStore_run_grows (ConLecheX86.Link.empty2_WF h1 h2) hrun

/-- `hh` at `cap`. -/
theorem hOKW_runC {cap : Nat} (h1 : 2 ≤ cap) (h2 : cap ≤ 2 ^ 32) {rN : BiSt} {hs : List (BitVec 32)}
    (hrun : runStepsF2 biStrs biSteps ⟨Store.empty2 cap, emptyH, []⟩ = some rN)
    (hH : ConLecheX86.Prove.F10.BiInit.HRel rN.H hs) :
    hOKW (EnvV.ofT EnvT.empty (wkTopC cap).names) rN.st hs := by
  obtain ⟨-, hbi, hwk⟩ := biStore_pins_runC h1 h2 hrun hH
  have hW := wkOfH_topC h1 h2 hrun
  refine ⟨fun k => ?_, hwk, hbi⟩
  obtain ⟨hk, hs'⟩ := ConLecheX86.Link.wkOfH_slot hW k
  refine ⟨?_, hH.2 _ _ hs'⟩
  rw [hH.1]
  exact hk

/-- `hbl0` at `cap`. -/
theorem biStore_bools_runC {cap : Nat} (h1 : 2 ≤ cap) (h2 : cap ≤ 2 ^ 32) {rN : BiSt} {hs : List (BitVec 32)}
    (hrun : runStepsF2 biStrs biSteps ⟨Store.empty2 cap, emptyH, []⟩ = some rN)
    (hH : ConLecheX86.Prove.F10.BiInit.HRel rN.H hs) :
    ∃ nil : Handle, rN.st.node? nil = some (.ls []) ∧
      rN.st.node? (ConLecheX86.Prove.F10.BiInit.boolW hs 67).toNat =
        some (.e (.const ((EnvV.ofT EnvT.empty (wkTopC cap).names).wk.get .boolTrueName) nil)) ∧
      rN.st.node? (ConLecheX86.Prove.F10.BiInit.boolW hs 68).toNat =
        some (.e (.const ((EnvV.ofT EnvT.empty (wkTopC cap).names).wk.get .boolFalseName) nil)) := by
  obtain ⟨hwf, hbi, hwk⟩ := biStore_pins_runC h1 h2 hrun hH
  exact ConLecheX86.Compose.FrPost.biStore_bools_of_pins hwf hbi hwk

end ConLecheX86.F2.Compose.FrPost
