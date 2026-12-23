import ConLecheX86.F2.Prove.Head.Cuts
import ConLecheX86.F2.Models.Head.Zero

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link.Head

namespace ConLecheX86.F2.Prove.Head

variable {L : Lim2} {P : WmP} {σ : RState} {A : Area}

/-- **The start of `wm_run`.** -/
theorem RunIs.start {t : Handle} (h1 : A.hp.length = 2048) (h2 : A.rc.length = 4140) :
    RunIs L P (wmLoopF2 L P .round (wmStart Area.zero t) σ) .round (wmStart A t) σ :=
  ⟨Area.zero, by unfold Twin; rw [ite_eq_left rfl]; exact ⟨h1, h2, zero_wf.hp, zero_wf.rc⟩, rfl⟩

/-- **The start of `wm_core`.** `args`: closed nodes. -/
theorem RunIs.start_core {l : Lab} (hl : l ≠ .round) {b M : Handle} {args : List Handle} {i : Nat} (hA : A.Wf) (hwf : σ.store.WF) (h512 : args.length ≤ 512)
    (hargs : ∀ x ∈ args, Clo σ.store x) (hlive : (σ.store.decodeE b).isSome) (hb : σ.store.lbr b ≤ i) (hi : i ≤ args.length) :
    RunIs L P (wmLoopF2 L P l (wmCoreStart Area.zero b M args i) σ) l (wmCoreStart A b M args i) σ := by
  have hn : Area.nSlots = 1024 := rfl
  have s0 := Sim.start (st := σ.store) hA.hp hA.rc zero_wf.hp zero_wf.rc
  have hzl : ((args.take i).reverse ++ (args.drop i).reverse).length = args.length := by
    rw [List.length_append, List.length_reverse, List.length_reverse, List.length_take, List.length_drop]; omega
  have s1 := s0.fillDown ((args.take i).reverse ++ (args.drop i).reverse) (i := Area.nSlots) (by rw [hzl]; omega) (Nat.le_refl _)
    (fun x hx => clo_bounds hwf (hargs x (by
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_of_mem_take (List.mem_reverse.mp h)
      · exact List.mem_of_mem_drop (List.mem_reverse.mp h))))
  rw [hzl] at s1
  have e : ∀ (xs : List Handle) (A : Area) (k : Nat), ({ A.fillDown k xs with nx := Area.recLo } : Area) = ({ A with nx := Area.recLo } : Area).fillDown k xs := by
    intro xs
    induction xs with
    | nil => intro A k; rfl
    | cons x xs ih => intro A k; exact ih (A.setH (k - 1) x) (k - 1)
  refine ⟨(wmCoreStart Area.zero b M args i).A, Tw.twin (E := fun k => False ∨ (Area.nSlots - args.length ≤ k ∧ k < Area.nSlots)) (O := fun _ => False)
    ⟨?_, fun k k1 k2 => ?_, .none (Nat.le_refl _), fun _ => ⟨hlive, fun j hj => ?_⟩⟩ hl, rfl⟩
  · show Sim _ _ _ ({ A.fillDown Area.nSlots ((args.take i).reverse ++ (args.drop i).reverse) with nx := Area.recLo } : Area)
      ({ Area.zero.fillDown Area.nSlots ((args.take i).reverse ++ (args.drop i).reverse) with nx := Area.recLo } : Area)
    rw [e, e]; exact s1
  · have k1 : Area.nSlots - args.length ≤ k := k1
    have k2 : k < Area.nSlots - i := k2
    exact .inr ⟨k1, by omega⟩
  · have hj : j < σ.store.lbr b := hj
    show False ∨ (Area.nSlots - args.length ≤ Area.nSlots - 1 - j ∧ Area.nSlots - 1 - j < Area.nSlots)
    exact .inr (by omega)

end ConLecheX86.F2.Prove.Head
