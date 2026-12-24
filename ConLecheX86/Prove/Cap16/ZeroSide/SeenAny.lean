import ConLecheX86.Prove.Cap16.ZeroSide.Seen
import ConLecheX86.Prove.Cap16.ZeroSide.WordsAny

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.Cap16.ZeroSide.Seen

open ConLecheX86.Prove.Cap16.ZeroSide

variable [XHost]

def cutsAny (x : ZwArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut :=
  { cuts x R ra t with
    pre := fun
      | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ ArgsKept t s ∧ zwAnyC.args x s ∧ zwAnyC.acc x s ∧
          RdOK s.regs.rsp.toBitVec 8
      | .loop i => fun s => LoopRegs x t i s
      | .line i => fun s => LoopRegs x t i s ∧ s.regs.rcx.toBitVec = 0#64 }

theorem r_entryAny {k : Nat} (hk : XInfixAt code k) (x : ZwArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsAny x R ra t).Region (zwC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargk, ⟨⟨m, hm1, hlen⟩, hnw, hdi, hsi⟩, hacc, hrS⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨kdi, ksi, kdx, k8, k9, k10, k11⟩ := hargk
  have hm' : x.m = m := by rw [ZwArgs.m, hlen]; lia
  have hsi' : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.n := by rw [← hsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  xrun hk
  xcut (.loop 0)
  · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨ksi, kdx, k8, k9, k10, k11⟩, by rw [hlen, hm'], by rw [← kdi]; exact hdi, by show _ + _ = _; rw [hdi, hsi', BitVec.add_comm], hsi,
      by show _ - _ = _; rw [hsi'], by lia, hacc, hrS⟩
  · show m ⊨ (_ ∗ (x.p ↦₆₄* []) ∗ ((s.regs.rsi.toBitVec + s.regs.rdi.toBitVec + (0#64 - s.regs.rsi.toBitVec)) ↦₆₄* x.ws) ∗ R)
    rw [pointsToWords64_nil, emp_sepConj, show s.regs.rsi.toBitVec + s.regs.rdi.toBitVec + (0#64 - s.regs.rsi.toBitVec) = x.p by
      rw [hdi, BitVec.add_comm s.regs.rsi.toBitVec, BitVec.add_assoc, BitVec.add_comm s.regs.rsi.toBitVec, BitVec.sub_add_cancel, BitVec.add_zero]]
    exact hm
  · show 2 * (x.m - 0) + 1 < 2 * x.m + 2; lia

theorem r_loopAny {k : Nat} (hk : XInfixAt code k) (x : ZwArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cutsAny x R ra t).Region (zwC.Outcome 0 x R ra t) (.loop i) := fun _ hpre _ hmem =>
  Runs.mono ((cuts x R ra t).runs_at (fun | .entry => r_entry hk x R ra t | .loop i => r_loop hk x R ra t i | .line i => r_line hk x R ra t i) (.loop i) hpre hmem) (fun _ h => Or.inl h)

theorem r_lineAny {k : Nat} (hk : XInfixAt code k) (x : ZwArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cutsAny x R ra t).Region (zwC.Outcome 0 x R ra t) (.line i) := fun _ hpre _ hmem =>
  Runs.mono ((cuts x R ra t).runs_at (fun | .entry => r_entry hk x R ra t | .loop i => r_loop hk x R ra t i | .line i => r_line hk x R ra t i) (.line i) hpre hmem) (fun _ h => Or.inl h)

theorem zsAny_meets_code {k : Nat} (hk : XInfixAt code k) : zwAnyC.Meets 0 (Kraken.Labels.label! "cap_zero_seen") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cutsAny x R ra t).runs_label (fun | .entry => r_entryAny hk x R ra t | .loop i => r_loopAny hk x R ra t i | .line i => r_lineAny hk x R ra t i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.Prove.Cap16.ZeroSide.Seen
