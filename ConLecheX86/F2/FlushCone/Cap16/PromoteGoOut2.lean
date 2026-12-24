import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.F2.Store.Core2
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoEntry2

open Kraken.X64

set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.F2.Prove.Cap16.GoOut
open_if_ns ConLecheX86.Prove.Cap16.GoOut ConLecheX86.Prove.Cap16 ConLecheX86.Prove

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable

variable [XHost]

omit [XHost] in
/-- A memory that satisfies an existential satisfies it at some witness. -/
theorem satisfies_sepExists {α : Sort _} {P : α → SepProp} {m : DataMem} (h : m ⊨ ∃∗ y, P y) :
    ∃ y, m ⊨ P y := by
  obtain ⟨hp, ⟨y, hy⟩, hk⟩ := h
  exact ⟨y, hp, hy, hk⟩

/-- **Behind `popq %rbx; retq`**: a state `st` whose registers are the cut's (`s`) with `rbx` and `rsp` given back, and
whose memory is the cut's, is `goBelow`'s outcome at the entry's frame. -/
theorem ret_out {V : Tables2} {n : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (hbody : BodyRegs V n x t s) (hres0 : s.regs.rax.toBitVec.toNat < 2 ^ 32) (e0 : st.regs.rax = s.regs.rax)
    (e1 : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (e2 : st.regs.rbx = t.regs.rbx)
    (e3 : st.regs.rbp = s.regs.rbp) (e4 : st.regs.r12 = s.regs.r12) (e5 : st.regs.r13 = s.regs.r13)
    (e6 : st.regs.r14 = s.regs.r14) (e7 : st.regs.r15 = s.regs.r15) (e8f : st.df = false) (ek : Kept t st)
    (hm : st.dmem ⊨ OutMem x R ra t s) : (goBelow V n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  obtain ⟨hrsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hg⟩ := id hbody
  obtain ⟨hsa, hva, harea, hsacc⟩ := id hacc
  obtain ⟨⟨hio, hvok, hwf, hsb, hlit, hscr, hagree, hlimsb, hdi32, hsbdi, hditop, hnode, hfit, hpads, hma0⟩, hdin⟩ :=
    id hargs
  have hslack : x.lo.toNat + 331776 ≤ x.lim.toNat := hfit.1
  have h8 : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hres : st.regs.rax.toBitVec.toNat < 2 ^ 32 := by rw [e0]; exact hres0
  have hrsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by
    rw [hrsp]
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have e8 : s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  simp only [OutMem, hrsp', e8] at hm
  simp only [GoDone, sepExists_sepConj_left, sepExists_sepConj_right] at hm
  obtain ⟨st', hm⟩ := satisfies_sepExists hm
  obtain ⟨img', hm⟩ := satisfies_sepExists hm
  obtain ⟨vi', hm⟩ := satisfies_sepExists hm
  obtain ⟨sus', hm⟩ := satisfies_sepExists hm
  refine Or.inl ⟨rfl, ⟨e1, e8f, ⟨e2, e3.trans hbp, e4.trans h12, e5.trans h13, e6.trans h14, e7.trans h15⟩, ?_⟩, ek, hres⟩
  apply sysv_ret_mem (by lia)
  simp only [goBelow, goC, e0, memRegion_zero, SepProp.emp_sepConj, sepExists_sepConj_left,
    sepExists_sepConj_right]
  refine SepProp.Satisfies.mono ?_ hm
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right sus' ?_)))
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hrsp]
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have hsn : (s.regs.rsp.toBitVec + 8#64).toNat = s.regs.rsp.toBitVec.toNat + 8 := by
    rw [hrsp]
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have hjoin : memRegion x.lo ((s.regs.rsp.toBitVec + 8#64).toNat - x.lo.toNat)
      = memRegion s.regs.rsp.toBitVec 8 ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) := by
    rw [memRegion_split_below (lo := x.lo) (r := s.regs.rsp.toBitVec + 8#64) (n := 8) (by lia), e8,
      show (s.regs.rsp.toBitVec + 8#64).toNat - 8 = s.regs.rsp.toBitVec.toNat by lia]
  rw [hrsp', e8]
  refine Entails.trans (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _))) ?_
  simp only [GoArgs.cells, hjoin]
  xent

/-- **The region of `ret`**: `popq %rbx; retq` from the cut's registers and memory. -/
theorem r_ret (V : Tables2) (n nw : Nat) (L : LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V n nw L x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) .ret := by
  xenter hk
  obtain ⟨hbody, hres⟩ := id hpre
  obtain ⟨hrsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hg⟩ := id hbody
  obtain ⟨hsa, hva, harea, hsacc⟩ := id hacc
  obtain ⟨⟨hio, hvok, hwf, hsb, hlit, hscr, hagree, hlimsb, hdi32, hsbdi, hditop, hnode, hfit, hpads, hma0⟩, hdin⟩ :=
    id hargs
  have hslack : x.lo.toNat + 331776 ≤ x.lim.toNat := hfit.1
  have h8 : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hat : StackAt 8 t.regs.rsp.toBitVec := harea.guard h8
  have hrd1 : RdOK s.regs.rsp.toBitVec 16 := by rw [hrsp]; exact hat.1
  have hrsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by
    rw [hrsp]
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have e8 : s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have e16 : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64 := by rw [hrsp', BitVec.add_assoc]; rfl
  simp only [OutMem, hrsp', e8]
  xrun hk
  xend
  exact ret_out hbody hres rfl e16 rfl rfl rfl rfl rfl rfl hdf hkept (by simp only [OutMem, hrsp', e8]; exact hm)

/-- **The run from `ret`** at a state that satisfies the cut, in the form in which `out` runs into it. -/
theorem ret_at {V : Tables2} {n nw : Nat} {L : LoopCuts V} {k : Nat} (hk : XInfixAt GoTable.code k) {x : GoArgs V}
    {R : SepProp} {ra : Int64} {t st : MachineData} (hbody : BodyRegs V n x t st)
    (hres : st.regs.rax.toBitVec.toNat < 2 ^ 32) (hm : st.dmem ⊨ OutMem x R ra t st) :
    Runs (Kraken.Labels.label! "cap_promote_go__ret") st
      ((cuts V n nw L x R ra t).Tgt ((goBelow V n).Outcome 0 x R ra t) (GoCut.meas nw GoCut.out)) :=
  r_ret V n nw L hk x R ra t st ⟨hbody, hres⟩ st.dmem hm

set_option maxHeartbeats 4000000 in
theorem r_out (V : Tables2) (n nw : Nat) (L : LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V n nw L x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) .out := by
  xenter hk
  obtain ⟨hbody, hres, hrbx⟩ := id hpre
  obtain ⟨hrsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hg⟩ := id hbody
  obtain ⟨hsa, hva, harea, hsacc⟩ := id hacc
  obtain ⟨⟨hio, hvok, hwf, hsb, hlit, hscr, hagree, hlimsb, hdi32, hsbdi, hditop, hnode, hfit, hpads, hma0⟩, hdin⟩ :=
    id hargs
  have hll : x.img.us.length = x.img.limit := GoEntry.len_limit hio
  have hLE : x.img.limit ≤ t.regs.rdi.toBitVec.toNat := Nat.le_trans hlimsb hsbdi
  obtain ⟨v, hv⟩ : ∃ v, x.src.node? t.regs.rdi.toBitVec.toNat = some v := Option.isSome_iff_exists.mp hnode
  have hspan : t.regs.rdi.toBitVec.toNat + 3 ≤ x.src.cap := by
    have h3 := Moved.three_le_units v
    have hv' := hv
    unfold Store.node? at hv'
    obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.mp hv'
    have h1 := (hscr.1.span _ ent he).2
    have h2 := hscr.1.top_le
    simp only [Handle] at *
    lia
  simp only [OutMem, GoDone]
  rw [← h14, ← h15]
  refine Moved.wpS_open4 (fun st' img' vi' sus' hφ => ?_)
  obtain ⟨hP, hok', hvok', hva', hgr', hlr', hsc', hsag', hdecl', hnw', hcz', hpz', hma', hke'⟩ := hφ
  have hlen : (x.img.us ++ sus').length = x.src.cap := Moved.joined_len hscr hma'
  rw [List.length_append, hll] at hlen
  have hsl : sus'.length = x.sus.length := hma'.len.trans hma0.len.symm
  have hin : t.regs.rdi.toBitVec.toNat + 1 < x.img.limit + sus'.length := by lia
  have hent : Moved.MovedEnt x.src st' t.regs.rdi.toBitVec.toNat (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat := by
    have e : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = s.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hres]
    rw [e]; exact Moved.MovedEnt.of_promoted hP
  have hmark := hma'.mark hscr.1 hlimsb hsbdi hnode hin (w := 30#32) (by decide) hent
  have hkeep := hke'.trans (Moved.KeepFrom.mark hLE hin (w := 30#32) (r := BitVec.setWidth 32 s.regs.rax.toBitVec))
  have hl1 : img'.us.length = x.img.limit := hgr'.len.trans hll
  have hbN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hrbx]
  have hix : s.regs.rbx.toBitVec.toNat + 1 < (img'.us ++ sus').length := by rw [List.length_append, hl1, hbN]; exact hin
  have hWr : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.img.limit)) (4 * sus'.length) := by rw [h15, hsl]; exact hsacc
  have hcap32 : x.src.cap ≤ 2 ^ 32 := hscr.1.cap_le
  have hW0 : WrOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64) 4 := by
    refine hWr.within ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hbN]
    lia
  have hW4 : WrOK (s.regs.r15.toBitVec + s.regs.rbx.toBitVec * 4#64 + 4#64) 4 := by
    refine hWr.within ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hbN]
    lia
  rw [GoEntry.cells_join ({ x with sus := sus' } : GoArgs V) _ _ img' vi' _ hl1]
  simp only [GoEntry.StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
  xrun hk
  intro m hm
  show Runs _ _ _
  rw [hbN, Moved.markAt_join hl1 hLE] at hm
  refine ret_at hk ⟨hrsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hg⟩ hres ?_
  simp only [OutMem, GoDone]
  rw [← h14, ← h15]
  have hm2 := Satisfies.mono (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      (({ x with sus := Moved.markAt x.img.limit sus' t.regs.rdi.toBitVec.toNat 30#32 (BitVec.setWidth 32 s.regs.rax.toBitVec) } : GoArgs V).cells
        s.regs.r15.toBitVec s.regs.r14.toBitVec img' vi' (t.regs.rsp.toBitVec - 8#64) ∗ R)) (by
      rw [GoEntry.cells_join ({ x with sus := Moved.markAt x.img.limit sus' t.regs.rdi.toBitVec.toNat 30#32 (BitVec.setWidth 32 s.regs.rax.toBitVec) } : GoArgs V)
        _ _ img' vi' _ hl1]
      simp only [GoEntry.StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
      xent) hm
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm2
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right
    (Moved.markAt x.img.limit sus' t.regs.rdi.toBitVec.toNat 30#32 (BitVec.setWidth 32 s.regs.rax.toBitVec)) ?_)))
  exact Entails.pure_right ⟨hP, hok', hvok', hva', hgr', hlr', hsc', hsag', hdecl', hnw', hcz', hpz', hmark, hkeep⟩ (Entails.refl _)

end ConLecheX86.F2.Prove.Cap16.GoOut
