import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.Spec

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.Fresh.E

variable [XHost]

theorem wpS_callSet {m0 : Nat} (hih : SetRuns m0) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (y : RArgs) (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "res_walk_set").toBitVec)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (rwCells s.regs.r15.toBitVec s.regs.r14.toBitVec y y.us (s.regs.rsp.toBitVec - 8#64) ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hrax : s.regs.rax.toBitVec = 1#64)
    (hargs : (resWalkXB m0).args y (callEntry s 0).noMem) (hnew : y.vis.contains y.h = false) (hacc : (resWalkXB m0).acc y (callEntry s 0).noMem)
    (hw : WrOK (s.regs.rsp.toBitVec - 8#64) 8)
    (hyes : ∀ (s' : MachineData) (vis' : HSet) (us' : List (BitVec 32)), RwRes y true vis' → ArenaOK2 { y.st with res := vis' } us' → FreshW y.st y.us us' →
      s'.regs.rdx = s.regs.rdx → s'.regs.rax.toBitVec = 1#64 →
      wpS rest Q E (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (rwCells s.regs.r15.toBitVec s.regs.r14.toBitVec y us' (s.regs.rsp.toBitVec - 8#64) ∗ F))))
    (hno : ∀ (s' : MachineData) (vis' : HSet) (us' : List (BitVec 32)), RwRes y false vis' → ArenaOK2 { y.st with res := vis' } us' → FreshW y.st y.us us' →
      Kraken.X64.SysV.SavedRegs s s' → s'.df = false → s'.regs.rdx = s.regs.rdx →
      s'.dmem ⊨ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (rwCells s.regs.r15.toBitVec s.regs.r14.toBitVec y us' (s.regs.rsp.toBitVec - 8#64) ∗ F) →
      E (Kraken.Labels.label! "res_walk_set__no") s')
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem → a' = Kraken.Labels.label! "cl_exhausted" → (s'.dmem ⊨ anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hrsp : ∀ ra, (callEntry s ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := fun ra => callEntry_rsp s ra
  have hget : s.regs.get64 .rsp - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
  refine wpS_call_runs (a := (Kraken.Labels.label! "res_walk_set").toBitVec) (T := fun ra st => ∃ m, SetOut y F ra (callEntry { s with dmem := m } ra) st) htgt ?_ hw ?_ ?_
  · intro m hm
    exact ⟨_, sat_split_region (by decide) (Satisfies.mono hmem hm)⟩
  · intro m hm ra
    rw [Int64.ofBitVec_toBitVec]
    have hm0 : m ⊨ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0) 0 ∗
        (rwCells s.regs.r15.toBitVec s.regs.r14.toBitVec y y.us (s.regs.rsp.toBitVec - 8#64) ∗ F) := by
      rw [memRegion_zero, emp_sepConj]; exact Satisfies.mono hmem hm
    have hcall := callEntry_call (s := { s with dmem := m }) (ra := ra) (d := 0) (sysv_ret_mem (by decide) hm0) hal hdf
    have hh := sysv_call_heap (by decide) hcall
    rw [memRegion_zero, emp_sepConj] at hh
    refine Runs.mono (hih y F ra (callEntry { s with dmem := m } ra) ⟨hargs, hnew, hacc, hcall.1, hdf, hrax, ?_⟩) fun st h => ⟨m, h⟩
    have e : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    rw [e] at hh ⊢
    exact hh
  · intro ra st hst
    obtain ⟨m, hst⟩ := hst
    have e : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    have hmem' : ∀ us' : List (BitVec 32), st.data.dmem ⊨ ((callEntry { s with dmem := m } ra).regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (rwCells (callEntry { s with dmem := m } ra).regs.r15.toBitVec (callEntry { s with dmem := m } ra).regs.r14.toBitVec y us'
          (callEntry { s with dmem := m } ra).regs.rsp.toBitVec ∗ F) →
        st.data.dmem ⊨ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (rwCells s.regs.r15.toBitVec s.regs.r14.toBitVec y us' (s.regs.rsp.toBitVec - 8#64) ∗ F) := by
      intro us' h
      rw [e] at h
      exact Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) h
    rcases hst with ⟨hpc, hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf', hdx, hax, vis', us', h1, h2, h3, h4⟩ | ⟨hpc, hsv, hdf', hdx, vis', us', h1, h2, h3, h4⟩ | ⟨hg, hpc, hany⟩
    · refine .inl ⟨hpc, ?_⟩
      have hsp' : st.data.regs.rsp = s.regs.rsp := by
        apply UInt64.toBitVec_inj.mp
        rw [hsp, e]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have hst' : { afterCall s st.data with dmem := st.data.dmem } = st.data := by
        obtain ⟨⟨regs, zmms, status, df, dmem⟩, pc⟩ := st
        cases regs
        simp only [callEntry, Reg64s.set64] at hbx hbp h12 h13 h14 h15 hdf' hsp'
        simp only [afterCall, hbx, hbp, h12, h13, h14, h15, hdf', hsp']
      have h := hyes st.data vis' us' h1 h2 h3 hdx hax st.data.dmem (hmem' us' h4)
      rwa [hst'] at h
    · refine .inr ?_
      rw [hpc]
      exact hno st.data vis' us' h1 h2 h3 hsv hdf' hdx (hmem' us' h4)
    · exact .inr (hend ra st.pc st.data hg hpc hany)

end ConLecheX86.F2.Prove.Kept.Fresh.E
