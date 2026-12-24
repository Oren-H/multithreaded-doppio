import ConLecheX86.F2.Prove.F5.HasLooseBVarGo2
import ConLecheX86.F2.Prove.F5.HasLooseBVarMemo2
import ConLecheX86.F2.Prove.F5.HasLooseBVarMiss2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.F2.Prove.F5.Read
open ConLecheX86.Prove (Store.fld)

namespace ConLecheX86.F2.Prove.F5.HLB

variable [XHost]

theorem meetsM_below {k : Nat} (hk : XInfixAt codeM k)
    (hgo : goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go")) :
    ∀ n, (goMBelow n).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meetsM_below hk hgo n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (mcuts (n + 1) x R ra t).runs_label
      (fun | .entry => m_entry hk n hrec hgo x R ra t | .miss => m_miss hk n hrec x R ra t) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, rfl, rfl, hargs, hacc, hstk⟩
      hmem

theorem goMC_meets_code {k : Nat} (hk : XInfixAt codeM k)
    (hgo : goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go")) :
    goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m") := by
  intro x R ra t hcall hargs hacc hstk
  exact meetsM_below hk hgo (t.regs.rdx.toBitVec.toNat + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

omit [XHost] in
/-- `movq %rdi, %rcx; orq %rsi, %rcx; shrq $32, %rcx` found zero: both below `2^32`. -/
theorem or_shr {a b : BitVec 64} (h : (a ||| b) >>> 32 = 0#64) : a.toNat < 2 ^ 32 ∧ b.toNat < 2 ^ 32 := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at h1
  have ha : a.toNat ≤ a.toNat ||| b.toNat := Nat.left_le_or
  have hb : b.toNat ≤ a.toNat ||| b.toNat := Nat.right_le_or
  lia

inductive ECut | entry

def ecuts {α : Type} (c : Contract α) (l : String) (x : α) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts ECut where
  lab
    | .entry => l
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx ∧ c.args x s ∧ c.acc x s ∧ StackAt 0 s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (c.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 2000000 in
theorem i_entry {k : Nat} (hk : XInfixAt codeI k) (hgo : goC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go"))
    (hgm : goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m"))
    (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ecuts hasLooseBVarInC "has_loose_bvar_in" x R ra t).Region (hasLooseBVarInC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hdx, ⟨hok, hlim, hlen, hbase, hliok, hlive⟩,
    ⟨hrB, hrS, hsa, hlacc⟩, hstk⟩ := hpre
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by
    have h := hstk.1
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  xrun hk
  ·
    xend
    refine lbv_exh (R := R) ?_ ?_ ?_ ?_ ?_
    · exact hsaved.2.2.2.2.1
    · exact hsaved.2.2.2.2.2
    · exact hdf
    · exact hkept
    · exact any_of (by xent) hm
  ·
    have hne : t.regs.rsi.toBitVec.toNat ≠ 0 := by
      intro h0
      have h := ‹(s.regs.rsi.toBitVec == 0#64) = false›
      rw [hsi, show t.regs.rsi.toBitVec = 0#64 from BitVec.eq_of_toNat_eq h0] at h
      exact absurd h (by decide)
    obtain ⟨hd32, hw32⟩ := or_shr ‹(s.regs.rdi.toBitVec ||| s.regs.rsi.toBitVec) >>> 32 = 0#64›
    have he32 := lt32 hok hlive
    have hsipos : 0 < s.regs.rsi.toBitVec.toNat := by
      rw [hsi]; exact Nat.pos_of_ne_zero hne
    obtain ⟨vg, hvg⟩ := view_of_decodeE hlive
    have hwsg := (live_facts2 hok hvg).2.2.2.1
    have hjg : s.regs.rdx.toBitVec.toNat < x.img.us.length := by have := Node.units_pos (Node.e vg); lia
    rw [show hasLooseBVarInC.pre x t.noMem
          = (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗
              (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
                memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗
            x.li.cells t.regs.r14.toBitVec) from rfl]
    rw [← hsaved.2.2.2.2.2]
    xstep 1
    xrun hk
    ·
      refine exitS_tail hgm (x := x) (R := R) (ra := ra) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_
      · simp only [hasLooseBVarInC, goMC, lbvReadC, LbvCells, RdCells, MachineData.noMem]
        rw [hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsp, memRegion_zero, SepProp.emp_sepConj]
        exact SepProp.entails_refl _
      · refine ⟨hok, hlim, hlen, hbase, hliok, ⟨hlive, ?_⟩, hsipos, ?_⟩
        · simp only [MachineData.noMem]; lia
        · simp only [MachineData.noMem]; lia
      · exact ⟨hrB, hrS, hsa, hlacc⟩
      · exact hstk
      · intro m st _ ho
        refine Or.inl (lbv_out ?_ ?_ ?_ ?_ ho)
        · exact hsp
        · exact hsaved
        · exact hkept
        intro b hb
        simp only [goModel] at hb ⊢
        simp only [hne, ↓reduceIte]
        rw [← hsi, ← hdi, ← hdx]
        exact hb
    refine exitS_tail hgo (x := x.toRdArgs) (R := x.li.cells t.regs.r14.toBitVec ∗ R) (ra := ra)
      (by decide) ?_ hal hdf ?_ ?_ ?_ ?_
    · simp only [hasLooseBVarInC, goC, lbvReadC, readC, LbvCells, RdCells, MachineData.noMem]
      rw [hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsp, memRegion_zero, SepProp.emp_sepConj,
        SepProp.sepConj_assoc]
      exact SepProp.entails_refl _
    · refine ⟨hok, hlim, hlive, ?_⟩
      simp only [MachineData.noMem]
      lia
    · exact ⟨hrB, hrS, hsa⟩
    · exact hstk
    · intro m st _ ho
      refine Or.inl (lbv_out_of_rd hlen hliok ?_ ?_ ?_ ?_ ho)
      · exact hsp
      · exact hsaved
      · exact hkept
      intro b hb
      simp only [goModel, MachineData.noMem] at hb ⊢
      simp only [hne, ↓reduceIte]
      rw [← hsi, ← hdi, ← hdx]
      exact hb
  ·
    have h0 : t.regs.rsi.toBitVec.toNat = 0 := by
      rw [← hsi, ‹s.regs.rsi.toBitVec = 0#64›]; rfl
    xend
    refine Or.inl ⟨rfl, ⟨?_, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, false, by simp only [hasLooseBVarInC, lbvReadC, MachineData.noMem, h0, ite_true], rfl⟩
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]; rfl
    · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - 0#64) 0 ∗
        (hasLooseBVarInC.post x t.noMem _ ∗ R)
      rw [memRegion_zero, SepProp.emp_sepConj, ← hsp]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
        (SepProp.sepConj_mono_left ?_)) hm
      exact lbv_post_intro hlen hliok

set_option maxHeartbeats 2000000 in
theorem h_entry {k : Nat} (hk : XInfixAt codeH k)
    (hin : hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (x : LbvArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ecuts hasLooseBVarC "has_loose_bvar" x R ra t).Region (hasLooseBVarC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hdx, ⟨hok, hlim, hlen, hbase, hliok, hlive⟩,
    ⟨hrB, hrS, hsa, hlacc⟩, hstk⟩ := hpre
  xrun hk
  refine exitS_tail hin (x := x) (R := R) (ra := ra) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_
  · simp only [hasLooseBVarC, hasLooseBVarInC, lbvReadC, LbvCells, RdCells, MachineData.noMem]
    rw [hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsp, memRegion_zero, SepProp.emp_sepConj]
    exact SepProp.entails_refl _
  · exact ⟨hok, hlim, hlen, hbase, hliok, hlive⟩
  · exact ⟨hrB, hrS, hsa, hlacc⟩
  · exact hstk
  · intro m st _ ho
    refine Or.inl (lbv_out ?_ ?_ ?_ ?_ ho)
    · exact hsp
    · exact hsaved
    · exact hkept
    intro b hb
    simp only [MachineData.noMem] at hb ⊢
    rw [lbb_eq_lbi, ← hsi, ← hdi]
    exact hb

/-! ## The three functions meet their contracts -/

theorem in_meets_code {k : Nat} (hk : XInfixAt code k)
    (hgm : goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m")) :
    hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") := by
  have hgo := goC_meets_code hk.append_left.append_right
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ecuts hasLooseBVarInC "has_loose_bvar_in" x R ra t).runs_label
    (fun | .entry => i_entry hk.append_left.append_left.append_right hgo hgm x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, rfl, rfl, hargs, hacc, hstk⟩ hmem

theorem b_meets_code {k : Nat} (hk : XInfixAt code k)
    (hgm : goMC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in_go_m")) :
    hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar") := by
  have hin := in_meets_code hk hgm
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ecuts hasLooseBVarC "has_loose_bvar" x R ra t).runs_label
    (fun | .entry => h_entry hk.append_left.append_left.append_left hin x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, rfl, rfl, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F5.HLB
