import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Prove.F9.UcTopSpec
import ConLecheX86.Prove.View.HFacts
import ConLecheX86.Compose.Views

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.View
open ConLecheX86.Prove.Store (StoreCells StoreAcc StoreImg StoreImgOK)
open ConLecheX86.Prove.Env (EnvImg EnvRep EnvCells EnvAcc)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Model.Layout (W_END W_ARENA C_STACK_SLACK)
open ConLecheX86.Prove.F9

namespace ConLecheX86.Compose.Bridge.CcvArmsB.Resolve

open ConLecheX86.Prove.F9.Arms.Whole
open ConLecheX86.Prove.F9.Arms (ACells AArgs calleeNeed fvx resU)

/-! ## 1. The consequence rule with the callee's answer in hand -/

section Refine
open Kraken.Stack (Owned Reserve)
open Std Std.ExtHashMap
variable {α β : Type}

/-- **`Contract.Meets.refine` with `res` handed to the post** (the proof of `ArmsBridgePins.meets_refine_res`). -/
theorem meets_refine_res [XHost] {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

end Refine

theorem rs_ent_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ entails_refl P

/-! ## 2. Facts of the store and the H area -/

/-- A handle that decodes as an expression is an expression node. -/
theorem node_e_of_dec {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) :
    ∃ v, st.node? h = some (.e v) := by
  rw [Store.decodeE] at hd
  cases hn : st.node? h with
  | none => simp [Store.viewE?, hn] at hd
  | some n =>
    cases n
    all_goals first
      | exact ⟨_, rfl⟩
      | simp [Store.viewE?, hn] at hd

/-- The `sorryAx` slot (24) is the view's `sorryAxName` (`HSorry`), from the H area's meaning. -/
theorem hsorry_of {fe : EnvV} {st : Store} {hs : List (BitVec 32)} (hH : hOKW fe st hs) : Uc.HSorry hs fe.wk := by
  unfold Uc.HSorry
  have h1 : 24 < hs.length := (hH.wk .sorryAxName).1
  exact ⟨by omega, (hH.wk .sorryAxName).2⟩

/-! ## 3. The view's cells in the native's order -/

section View
variable [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB) {l : Int64}

end View

end ConLecheX86.Compose.Bridge.CcvArmsB.Resolve
