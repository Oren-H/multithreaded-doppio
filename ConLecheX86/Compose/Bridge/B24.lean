import ConLecheX86.Compose.Bridge.B22
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.CrestForms
import ConLecheX86.Prove.F5.Spine
import AsmRead

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge.B24

open ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.WalkPureAux
open ConLecheX86.Prove.F11.StreamClosedK (storeRest kRest kgeom_refl)
open ConLecheX86.Compose.Bridge.B22 (numArgsS_eq pre_split post_join)
open ConLecheX86.Prove.F11.G2 (spineFillG SfA)
open ConLecheX86.Prove.F11.Leaf (u32s)

/-! ## The model: M3a's argument list is the pure reading -/

/-- M3a's `appArgsAccS h acc` is `appArgsP h ++ acc` at a live node of a well-formed store. -/
theorem appArgsAccS_eq {st : Store} (hwf : st.WF) (h : Handle) (acc : List Handle) (hl : LiveX st h) :
    Red.appArgsAccS st h acc = some (appArgsP st h ++ acc) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf hv
    rw [Red.appArgsAccS, appArgsP_app hv (lt3 hf3)]
    simp only [hv, lt3 hf3, ↓reduceIte]
    rw [appArgsAccS_eq hwf f (a :: acc) hf, List.append_assoc, List.singleton_append]
  | _ =>
    rw [Red.appArgsAccS, appArgsP_not (by intro f a h; cases h.symm.trans hv)]
    simp only [hv, List.nil_append]
termination_by h
decreasing_by exact lt3 hf3

/-- A spine at `h` has at most `h` arguments. -/
theorem appArgsP_length_le (st : Store) (h : Handle) : (appArgsP st h).length ≤ h := by
  by_cases hx : ∃ f a, st.viewE? h = some (.app f a)
  · obtain ⟨f, a, hv⟩ := hx
    by_cases hf : f < h
    · rw [appArgsP_app hv hf, List.length_append, List.length_singleton]
      have := appArgsP_length_le st f
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt this hf)
    · rw [appArgsP.eq_1, hv]
      simp [hf]
  · rw [appArgsP_not (fun f a hv => hx ⟨f, a, hv⟩)]
    simp
termination_by h
decreasing_by exact hf

variable [XHost]

/-! ## The form with the fit -/

/-! ## A refinement whose pre step reads the caller's memory -/

open Std Std.ExtHashMap in
/-- **`meets_refine_res` with the pre step at the caller's memory**: the inner ghost `x` and the frame `F` may be
chosen from the memory `m` the outer pre and the caller's frame `R` hold of (`m ⊨ c1.pre x ∗ (F ∗ R)`), e.g. the
contents of cells the outer contract owns with any contents. -/
theorem meets_refine_sat {α β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (m ⊨ c1.pre x t.noMem ∗ (F ∗ R)) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  obtain ⟨a, bc, hu, hi, ha, hbc⟩ := hm
  obtain ⟨b, c, hu2, hi2, hb, hc⟩ := hbc
  obtain ⟨x, F, hc', hxa, hxacc, hpo, hres, hends⟩ := hpre y t c R hargs hacc hc
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, a, bc, hu, hi, ha, b, c, hu2, hi2, hb, hc'⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-! ## The bridge -/

end ConLecheX86.Compose.Bridge.B24
