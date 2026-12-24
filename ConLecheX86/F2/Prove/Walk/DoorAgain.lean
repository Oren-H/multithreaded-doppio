import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.F2.Prove.Walk.WkFull

open Kraken.X64

open Std Std.ExtHashMap
open X86WP X86WP.Mech X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.Walk.Whole

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells setEnts)

theorem area_step {lo r : BitVec 64} (n m : Nat) (hm : m = n + 8) (h : lo.toNat + m ≤ r.toNat) :
    memRegion lo ((r - BitVec.ofNat 64 n).toNat - lo.toNat) = memRegion (r - BitVec.ofNat 64 m) 8 ∗ memRegion lo ((r - BitVec.ofNat 64 m).toNat - lo.toNat) := by
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e2 : (r - BitVec.ofNat 64 m).toNat = r.toNat - m := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h1 := memRegion_split_below (lo := lo) (r := r - BitVec.ofNat 64 n) (n := 8) (by lia)
  rw [h1, show r - BitVec.ofNat 64 n - BitVec.ofNat 64 8 = r - BitVec.ofNat 64 m by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia, e1, e2, show r.toNat - n - 8 = r.toNat - m by lia]

def setMark (c : NumSt) (v : BitVec 64) : NumSt := { c with wk := { c.wk with mark := v } }

theorem setMark_ok {c : NumSt} (h : NumOK c) (v : BitVec 64) : NumOK (setMark c v) := ⟨h.num, h.old, h.len, h.fresh, ⟨h.wk.len, h.wk.nlen, h.wk.turns, h.wk.fresh⟩⟩

theorem numCells_two (S : BitVec 64) (c : NumSt) : ∃ Z, NumCells S c = ((S + 3908#64) ↦₃₂ c.wk.ents) ∗ (((S + 96#64) ↦₆₄ c.wk.mark) ∗ Z) ∧
    ∀ v w, NumCells S (setMark (setEnts c v) w) = ((S + 3908#64) ↦₃₂ v) ∗ (((S + 96#64) ↦₆₄ w) ∗ Z) := by
  refine ⟨((S + 3640#64) ↦₃₂ ConLecheX86.F2.Prove.Walk.Wn.numW c.num) ∗ ((S + 3644#64) ↦₃₂ ConLecheX86.F2.Prove.Walk.Wn.numW c.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗
    ((S + ConLecheX86.F2.Prove.Walk.Wn.oWn) ↦₆₄* c.wn) ∗ ((S + 3896#64) ↦₃₂ c.wk.tree) ∗ ((S + 3900#64) ↦₃₂ c.wk.turn) ∗ ((S + 3936#64) ↦₆₄ c.wk.acct) ∗ ((S + 3944#64) ↦₆₄ c.wk.took) ∗
    ((S + 3904#64) ↦₃₂ c.wk.ser) ∗ ((S + 3912#64) ↦₃₂ c.wk.kept) ∗ ((S + ConLecheX86.Hand.Kept.WkTab.oNd) ↦₆₄* c.wk.nodes) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oWk1) ↦₆₄* c.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oWk) ↦₆₄* c.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)), ?_, fun v w => ?_⟩ <;>
  · simp only [NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints, setMark, setEnts]
    ac_rfl

def setHints (c : NumSt) (v k : BitVec 32) (w : BitVec 64) : NumSt := { c with wk := { c.wk with ents := v, kept := k, mark := w } }

theorem setHints_ok {c : NumSt} (h : NumOK c) (v k : BitVec 32) (w : BitVec 64) : NumOK (setHints c v k w) := ⟨h.num, h.old, h.len, h.fresh, ⟨h.wk.len, h.wk.nlen, h.wk.turns, h.wk.fresh⟩⟩

theorem numCells_three (S : BitVec 64) (c : NumSt) : ∃ Z, NumCells S c = ((S + 3908#64) ↦₃₂ c.wk.ents) ∗ (((S + 3912#64) ↦₃₂ c.wk.kept) ∗ (((S + 96#64) ↦₆₄ c.wk.mark) ∗ Z)) ∧
    ∀ v k w, NumCells S (setHints c v k w) = ((S + 3908#64) ↦₃₂ v) ∗ (((S + 3912#64) ↦₃₂ k) ∗ (((S + 96#64) ↦₆₄ w) ∗ Z)) := by
  refine ⟨((S + 3640#64) ↦₃₂ ConLecheX86.F2.Prove.Walk.Wn.numW c.num) ∗ ((S + 3644#64) ↦₃₂ ConLecheX86.F2.Prove.Walk.Wn.numW c.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗
    ((S + ConLecheX86.F2.Prove.Walk.Wn.oWn) ↦₆₄* c.wn) ∗ ((S + 3896#64) ↦₃₂ c.wk.tree) ∗ ((S + 3900#64) ↦₃₂ c.wk.turn) ∗ ((S + 3936#64) ↦₆₄ c.wk.acct) ∗ ((S + 3944#64) ↦₆₄ c.wk.took) ∗
    ((S + 3904#64) ↦₃₂ c.wk.ser) ∗ ((S + ConLecheX86.Hand.Kept.WkTab.oNd) ↦₆₄* c.wk.nodes) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oWk1) ↦₆₄* c.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oWk) ↦₆₄* c.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)), ?_, fun v k w => ?_⟩ <;>
  · simp only [NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints, setHints]
    ac_rfl

variable {α : Type} [XHost]

def Again (c : Contract α) (d : Nat) (up : α → MachineData → α → MachineData → Prop) (B : Int64) (x : α) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  ∃ y : α, up x t y st.data ∧ st.pc = B ∧ st.data.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t st.data ∧
    Kraken.X64.SysV.Call d (Satisfies (c.pre y st.data.noMem ∗ R)) ra st.data ∧ c.args y st.data.noMem ∧ c.acc y st.data.noMem ∧ StackOK d st.data

theorem again_exit {c : Contract α} {up : α → MachineData → α → MachineData → Prop} {B : Int64} {x y : α} {R P : SepProp} {ra : Int64} {t s : MachineData} {T : MachineState → Prop} (hT : ∀ st, Again c 0 up B x R ra t st → T st)
    (hup : ∀ m, up x t y { s with dmem := m }) (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false)
    (ha : c.args y s.noMem) (hac : c.acc y s.noMem) (hstk : StackOK 0 t) (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (c.pre y s.noMem ∗ R)) :
    ExitS (fun a s' => Runs a s' T) B s (Satisfies P) := by
  intro m hm
  refine Runs.done (hT _ ⟨y, hup m, rfl, UInt64.toBitVec_inj.mp hsp, hsv, ⟨by show s.regs.rsp.toBitVec.toNat % 16 = 8; rw [hsp]; exact hal, hdf, ?_⟩, ha, hac, by show StackAt 0 s.regs.rsp.toBitVec; rw [hsp]; exact hstk⟩)
  have h1 : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (c.pre y s.noMem ∗ R)) := by
    rw [memRegion_zero, emp_sepConj, hsp]; exact Satisfies.mono hP hm
  have h2 := sat_split_retCell h1
  exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (by decide) h) h2

theorem Again.refine {β : Type} {c1 : Contract α} {c2 : Contract β} {d : Nat} {up1 : α → MachineData → α → MachineData → Prop} {up2 : β → MachineData → β → MachineData → Prop} {B : Int64} {x : α} {w : β}
    {F R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState} (h : Again c1 d up1 B x (F ∗ R) ra t st)
    (hy : ∀ (y : α) (s : MachineData), up1 x t y s → s.regs.rsp = t.regs.rsp → Kraken.X64.SysV.SavedRegs t s → c1.args y s.noMem → c1.acc y s.noMem →
      ∃ z : β, up2 w t z s ∧ (c1.pre y s.noMem ∗ F ⊢ c2.pre z s.noMem) ∧ c2.args z s.noMem ∧ c2.acc z s.noMem) : Again c2 d up2 B w R ra t st := by
  obtain ⟨y, hup, hpc, hsp, hsv, ⟨hal, hdf, hm⟩, ha, hac, hstk⟩ := h
  obtain ⟨z, h1, h2, h3, h4⟩ := hy y st.data hup hsp hsv ha hac
  refine ⟨z, h1, hpc, hsp, hsv, ⟨hal, hdf, ?_⟩, h3, h4, hstk⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono ?_ h) h) hm
  rw [← sepConj_assoc]
  exact sepConj_mono_left h2

theorem meets_again {c : Contract α} {d : Nat} {up : α → MachineData → α → MachineData → Prop} {e B : Int64} (hA : MeetsW c (Again c d up B) d e) (hB : c.Meets d B)
    (hpost : ∀ (x y : α) (t t' s : MachineData), up x t y t' → t'.regs.rsp = t.regs.rsp → Kraken.X64.SysV.SavedRegs t t' → c.args x t.noMem → c.args y t'.noMem → c.post y t'.noMem s ⊢ c.post x t.noMem s)
    (hres : ∀ (x y : α) (t t' s : MachineData), up x t y t' → t'.regs.rsp = t.regs.rsp → Kraken.X64.SysV.SavedRegs t t' → c.args x t.noMem → c.args y t'.noMem → c.res y t'.noMem s → c.res x t.noMem s)
    (hends : ∀ (x y : α) (t t' : MachineData) (a : Int64) (s : MachineData), up x t y t' → Kraken.X64.SysV.SavedRegs t t' → c.ends y t'.noMem a s → c.ends x t.noMem a s) : c.Meets d e := by
  refine hA.meets fun x R ra t hargs _ _ st hst => ?_
  obtain ⟨y, hup, hpc, hsp, hsv, hcall, ha, hac, hstk⟩ := hst
  have hrun := hB y R ra st.data hcall ha hac hstk
  rw [hpc]
  refine Runs.mono hrun fun st' ho => ?_
  rcases ho with ⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1, ⟨by rw [h2, hsp], h3, ⟨h4.1.trans hsv.1, h4.2.1.trans hsv.2.1, h4.2.2.1.trans hsv.2.2.1, h4.2.2.2.1.trans hsv.2.2.2.1, h4.2.2.2.2.1.trans hsv.2.2.2.2.1,
      h4.2.2.2.2.2.trans hsv.2.2.2.2.2⟩, ?_⟩, Kept.intro, hres x y t st.data _ hup hsp hsv hargs ha h7⟩
    rw [hsp] at h5
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (sepConj_mono_left (hpost x y t st.data _ hup hsp hsv hargs ha)) h) h) h5
  · exact Or.inr ⟨hends x y t st.data _ _ hup hsv h1, h2⟩

end ConLecheX86.F2.Prove.Walk.Whole
