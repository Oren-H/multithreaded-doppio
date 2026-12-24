import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.Prove.F7.WhnfCoreBase

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.F2.Prove.Kept (isFv isFv_congr)
open Kraken.X64

namespace ConLecheX86.F2.Prove.F7

/-- An expression node seen as anything but a variable is no variable. -/
theorem isFv_of_view {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) (hn : ∀ i t, v ≠ .fvar i t) : isFv st h = false := by
  unfold isFv
  rw [ConLecheX86.Link.node?_of_viewE hv]
  cases v <;> first
    | rfl
    | exact absurd rfl (hn _ _)

/-- A live expression node that is no variable. -/
structure KeyE (st : Store) (h : Handle) : Prop where
  live : LiveE st h
  nv : isFv st h = false

instance {st : Store} {h : Handle} : CoeOut (KeyE st h) (LiveE st h) := ⟨KeyE.live⟩

theorem KeyE.of_view {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) (hn : ∀ i t, v ≠ .fvar i t) : KeyE st h :=
  ⟨by show (st.viewE? h).isSome = true; rw [hv]; rfl, isFv_of_view hv hn⟩

theorem KeyE.ext {st st' : Store} {h : Handle} (hk : KeyE st h) (hx : st.Ext st') : KeyE st' h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hk.live)
  have hv' : st'.viewE? h = some v := hx.viewE? hv
  refine ⟨by show (st'.viewE? h).isSome = true; rw [hv']; rfl, ?_⟩
  rw [← hk.nv]
  exact isFv_congr (by rw [ConLecheX86.Link.node?_of_viewE hv, ConLecheX86.Link.node?_of_viewE hv'])

/-- `kr_wcore_get`'s registers: the key, a live node that is no variable. -/
def keyRegsN (σ : RState) (h : Handle) (t : MachineData) : Prop := ConLecheX86.Prove.F7.WhnfCore.keyRegs σ h t ∧ isFv σ.store h = false

/-- `kr_wcore_put`'s registers: the key, a live node that is no variable, and the live value. -/
def putRegsN (σ : RState) (p : ConLecheX86.Prove.F7.WhnfCore.HV) (t : MachineData) : Prop :=
  ConLecheX86.Prove.F7.WhnfCore.putRegs σ p t ∧ isFv σ.store p.h = false

end ConLecheX86.F2.Prove.F7
