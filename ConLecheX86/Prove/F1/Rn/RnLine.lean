import ConLecheX86.Prove.F1.Rn.RnLineBind
import ConLecheX86.Prove.F1.Rn.RnLineEntry
import ConLecheX86.Prove.F1.Rn.RnLineTwo
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.PgView ConLecheX86.Prove.F1.PgLine ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.Rn.RnLine

variable [XHost]

omit [XHost] in
/-- The entry's stack room at the return: the callee's room, its return cell, the saved register's cell. -/
theorem room_ret (r : BitVec 64) {dc : Nat} (hdc : dc + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dc + 16)) (dc + 16) =
      (memRegion (r - 8#64 - 8#64 - BitVec.ofNat 64 dc) dc ∗ memRegion (r - 8#64 - 8#64) 8) ∗ memRegion (r - 8#64) 8 := by
  have a1 := memRegion_split (r - BitVec.ofNat 64 (dc + 16)) (dc + 8) 8 (by omega)
  have b1 : r - BitVec.ofNat 64 (dc + 16) = r - 8#64 - BitVec.ofNat 64 (dc + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  have b2 : r - 8#64 - BitVec.ofNat 64 (dc + 8) + BitVec.ofNat 64 (dc + 8) = r - 8#64 := by
    generalize BitVec.ofNat 64 (dc + 8) = D; bv_omega
  rw [b1, b2, room_split r hdc] at a1
  rw [b1]
  exact a1

theorem line_ret {dc : Nat} (hdc : dc + 16 < 2 ^ 64) {x : RnArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {wi1 : LImg} {T1 : TabImg}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (h : RecAt x.base x.L wi1 (renPl x.m x.pl) (renIdx x.m x.idx) ∧ FreeIdx x.m x.idx ∧ TabsOK (after x.m x.idx) T1 ∧
      Reworded x.wi wi1)
    (hm : st.dmem ⊨ Mem dc x R ra t wi1 T1 (t.regs.rsp.toBitVec - 8#64)) :
    lineC.Outcome (dc + 16) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  rw [room_ret _ hdc]
  have e8 : t.regs.rsp.toBitVec - 8#64 + 8#64 = t.regs.rsp.toBitVec := by bv_omega
  simp only [Mem] at hm
  rw [e8] at hm
  have hm1 := SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ ra.toBitVec)
    (SepProp.sepConj_mono_left (pointsTo64_memRegion _ t.regs.rbx.toBitVec))) hm
  refine SepProp.Satisfies.mono ?_ hm1
  refine entails_trans (?_ : _ ⊢ memRegion t.regs.rsp.toBitVec 8 ∗
      ((memRegion (t.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 dc) dc ∗
        memRegion (t.regs.rsp.toBitVec - 8#64 - 8#64) 8) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8) ∗
      ((RecCells t.regs.r14.toBitVec wi1 ∗ IdCells t.regs.r14.toBitVec x.ids ∗ TabCells t.regs.r14.toBitVec T1) ∗ R)) ?_
  · xent
  · refine SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))
    refine entails_trans ?_ (sepExists_intro (P := fun wi' : LImg => ∃∗ T' : TabImg,
      ⌜RecAt x.base x.L wi' (renPl x.m x.pl) (renIdx x.m x.idx) ∧ FreeIdx x.m x.idx ∧ TabsOK (after x.m x.idx) T' ∧
        Reworded x.wi wi'⌝ ∗
        (RecCells t.regs.r14.toBitVec wi' ∗ IdCells t.regs.r14.toBitVec x.ids ∗ TabCells t.regs.r14.toBitVec T')) wi1)
    refine entails_trans ?_ (sepExists_intro (P := fun T' : TabImg =>
      ⌜RecAt x.base x.L wi1 (renPl x.m x.pl) (renIdx x.m x.idx) ∧ FreeIdx x.m x.idx ∧ TabsOK (after x.m x.idx) T' ∧
        Reworded x.wi wi1⌝ ∗
        (RecCells t.regs.r14.toBitVec wi1 ∗ IdCells t.regs.r14.toBitVec x.ids ∗ TabCells t.regs.r14.toBitVec T')) T1)
    exact pure_intro h

/-- Region `ret`: the saved register is popped, the function returns. -/
theorem r_ret {k0 : Nat} (hk : XInfixAt code k0) (dc : Nat) (x : RnArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (wi1 : LImg) (T1 : TabImg) :
    (cuts dc x R ra t).Region (lineC.Outcome (dc + 16) x R ra t) (.ret wi1 T1) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hbx⟩, hal, hstk, hdc, hrec, hfree, hT, hrw⟩ := hpre
  have hrd : RdOK (s.regs.rsp.toBitVec) 16 := by
    refine hstk.1.within ?_
    rw [hsp, BitVec.ofNat_add]
    have hd : (BitVec.ofNat 64 dc).toNat = dc := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    generalize BitVec.ofNat 64 dc = D at hd ⊢
    subst hd; bv_omega
  have hr1 : RdOK (s.regs.rsp.toBitVec) 8 := by
    refine hrd.within ?_
    rw [BitVec.sub_self, BitVec.toNat_zero]; omega
  have hr2 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hrd.sub 8 8 (by omega)
  simp only [Mem]
  xrun hk
  xend
  exact line_ret hdc (by show s.regs.rsp.toBitVec + 16#64 = _; rw [hsp]; bv_omega) hdf ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept
    ⟨hrec, hfree, hT, hrw⟩ (by rw [← hsp]; exact hm)

/-- **`rn_line` meets its contract**: the code above, placed anywhere in any host program, when `rn_ids` and `rn_ind`
meet theirs. -/
theorem rn_line_meets_code {k : Nat} (hk : XInfixAt code k)
    (hids : RnIds.rnIdsC.Meets 0 (Kraken.Labels.label! "rn_ids"))
    (hind : indC.Meets 48 (Kraken.Labels.label! "rn_ind")) :
    lineC.Meets 64 (Kraken.Labels.label! "rn_line") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hseg : segC.Meets 48 (Kraken.Labels.label! "rn_ids") := (seg_meets hids).mono_room (by omega) (by omega)
  exact (cuts 48 x R ra t).runs_label
    (fun
      | .entry => r_entry hk 48 hind x R ra t
      | .two => r_two hk 48 hseg x R ra t
      | .last wi1 inList a n k => r_last hk 48 hseg x R ra t wi1 inList a n k
      | .bind wi1 => r_bind hk 48 x R ra t wi1
      | .ret wi1 T1 => r_ret hk 48 x R ra t wi1 T1)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hargs, hacc, hal, hstk, by omega⟩ hmem

end ConLecheX86.Prove.F1.Rn.RnLine
