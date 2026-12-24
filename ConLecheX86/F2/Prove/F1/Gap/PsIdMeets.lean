import ConLecheX86.F2.Prove.F1.Gap.PsIdBytes

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Std Std.ExtHashMap
open Kraken.Stack (Owned Reserve)
open ConLecheX86.Prove.F1 (LineArgs LineInv line bytesU)
open ConLecheX86.Hand.Prove.F1.PsId (code Num Behind)

namespace ConLecheX86.F2.Prove.F1.Gap.PsId

variable [XHost]

omit [XHost] in
theorem numOf_eq {L : List (BitVec 8)} {v : Nat} {r : List UInt8} (h : ConLeche.Json.parseNumber (line L) = some ((v : Int), r)) : numOf L = v := by
  unfold numOf; rw [h]; rfl

/-- Every region, for a call whose frame holds the 40 bytes more. -/
theorem regions {k : Nat} (hk : XInfixAt code k) (hsw : mskOffC.Meets 32 (Kraken.Labels.label! "msk_off")) {y : IdA} {R : SepProp} {ra : Int64} {t : MachineData} (hlow : Low y R t)
    (hin : y.ids.xl ≠ 0 → InRun R ra t) : ∀ c, (cuts y R ra t).Region (psIdC.Outcome 40 y R ra t) c
  | .few n => r_few hk y R ra t n | .many n => r_many hk y R ra t n | .far lng n => r_far hk hsw y R ra t lng n hlow hin | .inn lng n F fs => r_inn hk y R ra t lng n F fs
  | .look n F fs d => r_look hk y R ra t n F fs d | .hash n F fs i => r_hash hk y R ra t n F fs i | .llook n F fs d => r_llook hk y R ra t n F fs d
  | .bytes n F fs d j => r_bytes hk y R ra t n F fs d j | .none lng n F fs d => r_none hk y R ra t lng n F fs d | .out n F fs p => r_out hk y R ra t n F fs p

/-- **A call of `ps_id`**, at 40 bytes of stack; the line's own number has 40 bytes more in its frame. -/
theorem run_code {k : Nat} (hk : XInfixAt code k) (hsw : mskOffC.Meets 32 (Kraken.Labels.label! "msk_off")) {y : IdA} {R : SepProp} {ra : Int64} {t : MachineData} (hlow : Low y R t)
    (hcall : Kraken.X64.SysV.Call 40 (Satisfies (psIdC.pre y t.noMem ∗ R)) ra t) (hargs : psIdC.args y t.noMem) (hacc : psIdC.acc y t.noMem) (hstk : StackOK 40 t) :
    Runs (Kraken.Labels.label! "ps_id") t (psIdC.Outcome 40 y R ra t) := by
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  have hbase : ∀ {n v : Nat} {s : MachineData} (m : DataMem), Num y.a t s n v → Base y t { s with dmem := m } n ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec ∧ Regs4 t s ∧ numOf y.a.L = v := by
    intro n v s m h
    obtain ⟨f1, f2, f3, f4, -, -, -, f5, f6, f7, f8, f9, f10⟩ := h.frame
    have hv := numOf_eq h.parse
    refine ⟨⟨hargs, hacc, hstk, f2, f3, f4, f5, f6, h.rdx, h.le, h.nolf, by rw [hv]; exact h.parse⟩, by rw [f1], ⟨f7, f8, f9, f10⟩, hv⟩
  have hin : InRun R ra t := fun y' h0 hl lng n s hp hm => (cuts y' R ra t).runs_label (regions hk hsw hl fun h => absurd h0 h) (.inn lng n y'.F y'.fs) rfl hp hm
  have hrun : ∀ (c : Cut) (s : MachineData), (cuts y R ra t).pre c s → (cuts y R ra t).mem c s s.dmem → Runs (Kraken.Labels.label! ((cuts y R ra t).lab c)) s (psIdC.Outcome 40 y R ra t) :=
    fun c s hpre hm => (cuts y R ra t).runs_label (regions hk hsw hlow fun _ => hin) c rfl hpre hm
  have hT : Behind y.a t (Rest y R ra t) (psIdC.Outcome 40 y R ra t) := by
    refine ⟨fun n v s m h hn hv hm => ?_, fun n s m h hn hd hm => ?_, fun a s ha h14 h15 hdf hk hm => ?_⟩
    · obtain ⟨B, hsp, h4, hnum⟩ := hbase m h
      exact hrun (.few n) { s with dmem := m } ⟨B, hsp, h4, by rw [hnum]; exact hv, by rw [hnum]; exact h.rax⟩ (by rw [mem_M1] at hm; exact hm)
    · obtain ⟨B, hsp, h4, hnum⟩ := hbase m h
      exact hrun (.many n) { s with dmem := m } ⟨B, hsp, h4, hn, hd, hnum⟩ (by rw [mem_M1] at hm; exact hm)
    · rw [mem_M1] at hm
      unfold M1 at hm
      exact gone ha h14 h15 hdf hk (A := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 40 ∗ Core y t.regs.r14.toBitVec y.g y.F)
        (Satisfies.mono (Entails.of_eq (by ac_rfl)) hm)
  refine ConLecheX86.Hand.Prove.F1.PsId.read hk y.a (Rest y R ra t) t _ hT hdf hargs.1 hargs.2.1 hacc.1 ?_
  rw [mem_M1]
  exact hmem

/-- **`ps_id` at an operand**, placed anywhere in any host program: 40 bytes of stack. -/
theorem ps_id_opr_code {k : Nat} (hk : XInfixAt code k) (hsw : mskOffC.Meets 32 (Kraken.Labels.label! "msk_off")) : psIdOprC.Meets 40 (Kraken.Labels.label! "ps_id") := by
  intro y R ra t hcall hargs hacc hstk
  exact run_code hk hsw (fun h => absurd (hargs.2.symm.trans h) (by decide)) hcall hargs.1 hacc hstk

theorem ps_id_meets_code {k : Nat} (hk : XInfixAt code k) (hsw : mskOffC.Meets 32 (Kraken.Labels.label! "msk_off")) : psIdC.Meets 80 (Kraken.Labels.label! "ps_id") := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  rw [reserve_split_low (d := 40) (by decide) (by decide)] at hm
  have hm' : t.dmem =⋆ Kraken.X64.Stack.RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 40 t.regs.rsp.toBitVec ⋆ Satisfies (psIdC.pre y t.noMem ∗ (memRegion (t.regs.rsp.toBitVec - 80#64) 40 ∗ R))) := by
    refine sep_mono (fun _ h => h) (fun m2 h2 => ?_) hm
    rw [sep_assoc, sep_comm_l] at h2
    refine sep_mono (fun _ h => h) (fun m3 h3 => ?_) h2
    have := sat_join_owned (by omega) h3
    rw [sepConj_left_comm] at this
    exact this
  refine runs_trans (run_code hk hsw (R := memRegion (t.regs.rsp.toBitVec - 80#64) 40 ∗ R) (fun _ => ⟨hal, hstk, R, rfl⟩) ⟨hal, hdf, hm'⟩ hargs hacc (StackAt.mono hstk (by decide) (by decide)))
    fun st ho => Runs.done ?_
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, ?_⟩, hk, hr⟩
    refine sep_mono (fun _ h => h) (fun m2 h2 => ?_) hmem
    rw [reserve_split_low (d := 40) (by decide) (by decide), sep_assoc]
    have h2' : (Reserve 40 t.regs.rsp.toBitVec ⋆ (Owned (80 - 40) (t.regs.rsp.toBitVec - BitVec.ofNat 64 80) ⋆ Satisfies (psIdC.post y t.noMem st.data.noMem ∗ R))) m2 := by
      refine sep_mono (fun _ h => h) (fun m3 h3 => ?_) h2
      rw [sepConj_left_comm] at h3
      exact sat_split_region (by omega) h3
    rw [sep_comm_l] at h2'
    exact h2'
  · refine Or.inr ⟨he, Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

end ConLecheX86.F2.Prove.F1.Gap.PsId
