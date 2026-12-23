import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.Kept.TypeGet
import ConLecheX86.Prove.Kept.XGetC
import ConLecheX86.Prove.Kept.ModelT12
import ConLecheX86.Prove.Kept.ModelX
import ConLecheX86.Prove.Kept.LocTie

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open ConLecheX86.Prove.F7.Infer.Entry

namespace ConLecheX86.Compose.Bridge.Kept

/-! ## Small facts -/

theorem live_isE {st : Store} {h : Handle} (hl : LiveE st h) : IsE st h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact (IsE_def st h).mpr ⟨v, ConLecheX86.Link.node?_of_viewE hv⟩

theorem memoLive_get {σ : RState} (hl : MemoLive σ) {e : Bool} {sl : Slot} {k v : Handle}
    (h : σ.getU e sl k = some v) : LiveE σ.store v :=
  hl e sl k v (by cases sl <;> exact h)

/-- **The answer register of any probe value**: `rax` holds `r`, whose `dec32` is `v`, and a hit of `v` is live. -/
theorem resOH_of_opt {σ : RState} {s : MachineData} {r : Nat} {v : Option Handle}
    (hlv : ∀ w, v = some w → LiveE σ.store w) (hd : dec32 r = v) (hr : s.regs.rax.toBitVec.toNat = r) :
    resOH v σ s := by
  cases v with
  | none =>
    show s.regs.rax.toBitVec.toNat = 0
    rw [hr]
    unfold dec32 at hd
    split at hd
    · assumption
    · cases hd
  | some w =>
    refine ⟨?_, hlv w rfl⟩
    rw [hr]
    unfold dec32 at hd
    split at hd
    · cases hd
    · cases hd; rfl

/-- **A hit of the phase-armed probe is live**: a slot hit by `MemoLive`, a T15 hit by `hl`. -/
theorem probe_live {σ : RState} (hm : MemoLive σ) (hl : ∀ sid h w, σ.getL sid h = some w → LiveE σ.store w)
    {fe : EnvV} {e : Bool} {sl : Slot} {k w : Handle}
    (hw : (σ.getU e sl k).or (if !fe.ovl.isEmpty then σ.getL (sl.sid e) k else none) = some w) :
    LiveE σ.store w := by
  cases hu : σ.getU e sl k with
  | some v =>
    rw [hu] at hw
    change some v = some w at hw
    cases hw
    exact memoLive_get hm hu
  | none =>
    rw [hu] at hw
    change (if !fe.ovl.isEmpty then σ.getL (sl.sid e) k else none) = some w at hw
    split at hw
    · exact hl _ _ _ hw
    · cases hw

/-- Every phase id is below 8 (the key's three `sid` bits). -/
theorem sid_lt (e : Bool) (sl : Slot) : sl.sid e < 8 := by
  cases e <;> cases sl <;> decide

variable {V : KView}

theorem kgeom_refl (x : KImg V) : KGeom V x x :=
  ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩

theorem ext_refl (st : Store) : st.Ext st := ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩

variable [XHost]

/-! ## `kr_type_get` -/

/-! ## `kr_x_get` -/

end ConLecheX86.Compose.Bridge.Kept
