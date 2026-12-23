import X86WP.Mech.Conseq
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open Kraken.Stack (Owned Reserve)
open Std Std.ExtHashMap

namespace ConLecheX86.Prove.Cap16

variable {α β : Type}

theorem meets_room_of_pre [XHost] {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (hd : d ≤ 2 ^ 64) (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp),
        (c2.pre y t.noMem ⊢
          memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c1.pre x t.noMem ∗ F)) ∧
        StackOK d t ∧ c1.args x t.noMem ∧ c1.acc x t.noMem ∧
        (∀ s, memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c1.post x t.noMem s ∗ F) ⊢
          c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets 0 entry := by
  intro y R ra t hcall hargs hacc _hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hz : Reserve 0 t.regs.rsp.toBitVec = Std.ExtHashMap.emp := Owned.zero _
  rw [hz, Std.ExtHashMap.emp_sep] at hm
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right hm
  obtain ⟨x, F, hpe, hstk', hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  refine h.use (x := x) (R := F ∗ R) (ra := ra) ⟨hal, hdf, ?_⟩ hxa hxacc hstk' ?_
  · refine sep_mono (fun _ hx => hx) (fun m2 h2 => ?_) hm
    refine sat_split_region hd (Satisfies.mono ?_ h2)
    exact entails_trans (sepConj_mono_left hpe) (Entails.of_eq (by ac_rfl))
  · intro st ho
    apply Eventually.done
    rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
    · refine Or.inl ⟨hpc, ⟨h1, h2, h3, ?_⟩, hk, hres _ hr⟩
      rw [hz, Std.ExtHashMap.emp_sep]
      refine sep_mono (fun _ hx => hx) (fun m2 h2' => ?_) hmem
      exact Satisfies.mono (entails_trans (Entails.of_eq (by ac_rfl)) (sepConj_mono_left (hpo _)))
        (sat_join_owned hd h2')
    · refine Or.inr ⟨hends _ _ he, Satisfies.mono ?_ hany⟩
      rw [← sepConj_assoc]
      exact sepConj_mono_left (entails_anyHeap _)

end ConLecheX86.Prove.Cap16
