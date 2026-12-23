import X86WP.Mech.Conseq
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open Std Std.ExtHashMap

namespace ConLecheX86.Prove.F9.Arms.Room

variable {α β : Type}

/-- **A contract with the caller's guarded stack area**: the ghost `(x, lo)`; the pre and the post hold the area
`[lo, rsp)` beside `c`'s; the args ask `lo + D ≤ rsp`; the access facts ask the area (`StackArea lo rsp`). -/
def roomC [XHost] (c : Contract α) (D : Nat) : Contract (α × BitVec 64) where
  pre p t := c.pre p.1 t ∗ memRegion p.2 (t.regs.rsp.toBitVec.toNat - p.2.toNat)
  args p t := c.args p.1 t ∧ p.2.toNat + D ≤ t.regs.rsp.toBitVec.toNat
  post p t s := c.post p.1 t s ∗ memRegion p.2 (t.regs.rsp.toBitVec.toNat - p.2.toNat)
  res p t s := c.res p.1 t s
  ends p t a s := c.ends p.1 t a s
  acc p t := c.acc p.1 t ∧ StackArea p.2 t.regs.rsp.toBitVec

theorem meets_room [XHost] {c : Contract α} {D : Nat} {entry : Int64} (h : c.Meets D entry) :
    (roomC c D).Meets 0 entry := by
  intro p R ra t hcall hargs hacc _
  obtain ⟨hal, hdf, hm⟩ := hcall
  obtain ⟨hca, hlo⟩ := hargs
  obtain ⟨hcacc, harea⟩ := hacc
  have hlo' : p.2.toNat + D ≤ t.regs.rsp.toBitVec.toNat := hlo
  have hr := t.regs.rsp.toBitVec.isLt
  have hsplit := memRegion_split_below (lo := p.2) (r := t.regs.rsp.toBitVec) hlo'
  have hm' : t.dmem =⋆ Kraken.X64.Stack.RetCell ra t.regs.rsp.toBitVec ⋆
      (Kraken.Stack.Reserve D t.regs.rsp.toBitVec ⋆ SepProp.Satisfies (c.pre p.1 t.noMem ∗
        (memRegion p.2 (t.regs.rsp.toBitVec.toNat - D - p.2.toNat) ∗ R))) := by
    refine sep_mono (fun _ h => h) (fun m2 h2 => ?_) hm
    simp only [Kraken.Stack.Reserve, Kraken.Stack.Owned.zero, Std.ExtHashMap.emp_sep] at h2
    have h3 : m2 ⊨ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗ (c.pre p.1 t.noMem ∗
        (memRegion p.2 (t.regs.rsp.toBitVec.toNat - D - p.2.toNat) ∗ R)) := by
      refine SepProp.Satisfies.mono ?_ h2
      show (c.pre p.1 t.noMem ∗ memRegion p.2 (t.regs.rsp.toBitVec.toNat - p.2.toNat)) ∗ R ⊢ _
      rw [hsplit]
      exact Entails.of_eq
    exact sat_split_region (by omega) h3
  have hstk : StackOK D t := StackArea.guard harea hlo'
  refine h.use (x := p.1) (R := memRegion p.2 (t.regs.rsp.toBitVec.toNat - D - p.2.toNat) ∗ R)
    ⟨hal, hdf, hm'⟩ hca hcacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hres⟩ | ⟨he, hany⟩
  ·
    refine Or.inl ⟨hpc, ⟨h1, h2, h3, ?_⟩, hk, hres⟩
    refine sep_mono (fun _ h => h) (fun m2 h4 => ?_) hmem
    have h5 := sat_join_owned (n := D) (a := t.regs.rsp.toBitVec - BitVec.ofNat 64 D) (by omega) h4
    simp only [Kraken.Stack.Reserve, Kraken.Stack.Owned.zero, Std.ExtHashMap.emp_sep]
    refine SepProp.Satisfies.mono ?_ h5
    show _ ⊢ (c.post p.1 t.noMem st.data.noMem ∗ memRegion p.2 (t.regs.rsp.toBitVec.toNat - p.2.toNat)) ∗ R
    rw [hsplit]
    exact Entails.of_eq
  · refine Or.inr ⟨he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-- `Contract.Meets.refine` with the inner contract's `res` in the post step. -/
private theorem refine_res [XHost] {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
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

theorem meets_of_room [XHost] {c1 : Contract α} {c2 : Contract β} {D : Nat} {entry : Int64}
    (h : c1.Meets D entry) (lo : β → BitVec 64) (X : β → MachineData → SepProp)
    (hpre2 : ∀ y t, c2.pre y t = (X y t ∗ memRegion (lo y) (t.regs.rsp.toBitVec.toNat - (lo y).toNat)))
    (hroom : ∀ y t, c2.args y t → (lo y).toNat + D ≤ t.regs.rsp.toBitVec.toNat)
    (harea : ∀ y t, c2.acc y t → StackArea (lo y) t.regs.rsp.toBitVec)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (X y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → (c1.post x t.noMem s ∗ F) ∗
          memRegion (lo y) (t.regs.rsp.toBitVec.toNat - (lo y).toNat) ⊢ c2.post y t.noMem s) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets 0 entry := by
  refine refine_res (meets_room h) ?_
  intro y t m R hargs hacc hsat
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t m R hargs hacc hsat
  refine ⟨(x, lo y), F, ?_, ⟨hxa, hroom y _ hargs⟩, ⟨hxacc, harea y _ hacc⟩, ?_, hres, hends⟩
  · rw [hpre2]
    show X y t.noMem ∗ memRegion (lo y) (t.regs.rsp.toBitVec.toNat - (lo y).toNat) ⊢
      (c1.pre x t.noMem ∗ memRegion (lo y) (t.regs.rsp.toBitVec.toNat - (lo y).toNat)) ∗ F
    refine Entails.trans (sepConj_mono_left hpe) ?_
    exact Entails.of_eq
  · intro s hr
    show (c1.post x t.noMem s ∗ memRegion (lo y) (t.regs.rsp.toBitVec.toNat - (lo y).toNat)) ∗ F ⊢ _
    refine Entails.trans ?_ (hpo s hr)
    exact Entails.of_eq

end ConLecheX86.Prove.F9.Arms.Room
