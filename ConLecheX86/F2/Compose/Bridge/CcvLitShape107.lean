import ConLecheX86.F2.Prove.F11.CcvBridge
import ConLecheX86.F2.Compose.Bridge.PinViewWhole
import ConLecheX86.Prove.F11.DgenP0Laws
import ConLecheX86.Prove.F11.G4.LsDecNs
import ConLecheX86.Prove.F11.G4.Part144.RecTysOkFv
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR
import ConLecheX86.F2.Prove.F9.PinRO.Eql2
import ConLecheX86.F2.Prove.F9.PinRO.Eqll2
import ConLecheX86.F2.Prove.F9.PinRO.EqeEntry2
import ConLecheX86.F2.Prove.F9.PinRO.EqeTwo2
import ConLecheX86.F2.Prove.F9.PinsB.LitShape

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Model.Store
  ConLecheX86.Prove.Store
open Std Std.ExtHashMap

namespace ConLecheX86.F2.Compose.Bridge.CcvLitShape107

/-- An entailment from an equation. -/
theorem ent_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ entails_refl _

/-! ## A consequence rule: the native's result in the post, the post may lose read-only cells -/

/-- `m ⊨ P ∗ anyHeap` gives `m ⊨ P`. -/
theorem sat_drop_any {P : SepProp} {m : Mem 64} (h : m ⊨ P ∗ anyHeap) : m ⊨ P :=
  SepProp.Satisfies.drop_left (SepProp.Satisfies.mono (Entails.of_eq (sepConj_comm _ _)) h)

/-- **`Contract.Meets.refine` with the native's result in the post obligation and a post that may lose cells**. -/
theorem meets_refine_res_any [XHost] {α β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s ∗ anyHeap) ∧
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
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, ?_⟩, hk, hres _ hr⟩
    refine sep_mono (fun _ hh => hh) (fun _ hh => sep_mono (fun _ hh => hh) (fun _ hh => ?_) hh) hmem
    refine sat_drop_any (SepProp.Satisfies.mono ?_ hh)
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) ?_
    refine Entails.trans (sepConj_mono_left (hpo _ hr)) ?_
    exact Entails.of_eq (by ac_rfl)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-! ## The list out of BLOCK, read only -/

/-- **BLOCK holds a read-only copy of each of its level-parameter lists beside itself**, with a leftover. -/
theorem blk_copy_lps [XHost] {b : ConLecheX86.Prove.F11.Blk} {L : BitVec 64} {lps : List Handle}
    (hL : b.LpsL L lps) (htop : b.top ≤ b.bw.length) (hacc : b.acc) :
    b.cells ⊢ ConLecheX86.Prove.F11.LpsRO L lps ∗ anyHeap ∗ b.cells := by
  have hR : ConLecheX86.Prove.F11.ROAcc [(b.bb, b.bw)] := by
    simp only [ConLecheX86.Prove.F11.ROAcc]; exact ⟨hacc, trivial⟩
  have hc := ConLecheX86.Prove.F11.Dgen.Copy.lps (R := [(b.bb, b.bw)]) SepProp.emp hR
    (ConLecheX86.Prove.F11.G4.Part144.Rto.Fv.lpsIn_of_lpsL htop hL)
  unfold ConLecheX86.Prove.F11.Dgen.Copy at hc
  have e : (ConLecheX86.Prove.F11.ROCells [(b.bb, b.bw)] ∗ SepProp.emp) = b.cells := by
    simp only [ConLecheX86.Prove.F11.ROCells, ConLecheX86.Prove.F11.Blk.cells, sepConj_emp]
  rw [e] at hc
  exact hc

/-! ## The memory at the call and at the return -/

/-- The entry: the knot's cells and words are the pin cells and the frame, the list's copy out of BLOCK. -/
theorem pre_ent {K W P F Rm Bk Md M Lp A : SepProp} (h : K ∗ W = P ∗ F) (hb : Bk ⊢ Lp ∗ A ∗ Bk) :
    (K ∗ W ∗ Rm ∗ Bk ∗ Md) ∗ M ⊢ (P ∗ Lp ∗ M) ∗ (F ∗ Rm ∗ Bk ∗ Md ∗ A) := by
  refine entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left hb))))) ?_
  rw [← sepConj_assoc K W, h]
  exact ent_of_eq (by ac_rfl)

/-- The return: the same equation read backwards, the list's copy and the leftover dropped. -/
theorem post_ent {K W P F Rm Bk Md M Lp A : SepProp} (h : K ∗ W = P ∗ F) :
    (P ∗ Lp ∗ M) ∗ (F ∗ Rm ∗ Bk ∗ Md ∗ A) ⊢ ((K ∗ W ∗ Rm ∗ Bk ∗ Md) ∗ M) ∗ anyHeap := by
  rw [← sepConj_assoc K W, h]
  refine entails_trans ?_ (sepConj_mono_right (entails_anyHeap (Lp ∗ A)))
  exact ent_of_eq (by ac_rfl)

/-- An existential of the post, beside a leftover. -/
theorem ex_any {γ : Type} {X A : SepProp} {P : γ → SepProp} (v : γ) (h : X ⊢ P v ∗ A) :
    X ⊢ (∃∗ v, P v) ∗ A := by
  rw [sepExists_sepConj]
  exact Entails.sepExists_right v h

/-- A pure fact of the post, beside a leftover. -/
theorem pure_any {φ : Prop} {X P A : SepProp} (hφ : φ) (h : X ⊢ P ∗ A) : X ⊢ (⌜φ⌝ ∗ P) ∗ A := by
  rw [sepConj_assoc]
  exact entails_trans h (SepProp.pure_intro hφ)

theorem resZ_of_resB {σ' : Type} {b : Bool} {σ : σ'} {s : MachineData} (h : ConLecheX86.Prove.F9.PinsB.resB b s) :
    ConLecheX86.F2.Prove.F9.Arms.resZ b σ s := by
  unfold ConLecheX86.Prove.F9.PinsB.resB at h
  unfold ConLecheX86.F2.Prove.F9.Arms.resZ
  cases b <;> simp [h] <;> decide

/-! ## The transfer -/

variable [XHost]

end ConLecheX86.F2.Compose.Bridge.CcvLitShape107
