import ConLecheX86.Prove.Cap16.ZeroSide.Seen

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.Prove.Cap16.ZeroSide.Seen

open ConLecheX86.Prove.Cap16.ZeroSide

variable [XHost]

/-- `zwC` without a condition on the address. -/
def zwAtC : Contract ZwArgs where
  pre x _ := x.p ↦₆₄* x.ws
  args x t := (∃ m : Nat, 1 ≤ m ∧ x.ws.length = 8 * m) ∧ t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.n
  acc x _ := WrOK x.p x.n
  post := zwC.post
  res := zwC.res

/-- The cuts of `zwC`'s proof, the entry without the conditions. -/
def cutsAt (x : ZwArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut :=
  { cuts x R ra t with
    pre := fun
      | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ ArgsKept t s ∧ zwAtC.args x s ∧ zwAtC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
      | .loop i => fun s => LoopRegs x t i s
      | .line i => fun s => LoopRegs x t i s ∧ s.regs.rcx.toBitVec = 0#64 }

theorem r_entryAt {k : Nat} (hk : XInfixAt code k) (x : ZwArgs) (R : SepProp) (ra : Int64) (t : MachineData) : (cutsAt x R ra t).Region (zwC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargk, ⟨⟨m, hm1, hlen⟩, hdi, hsi⟩, hacc, hrS⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨kdi, ksi, kdx, k8, k9, k10, k11⟩ := hargk
  have hm' : x.m = m := by rw [ZwArgs.m, hlen]; omega
  have hsi' : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.n := by rw [← hsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  xrun hk
  xcut (.loop 0)
  · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨ksi, kdx, k8, k9, k10, k11⟩, by rw [hlen, hm'], by rw [← kdi]; exact hdi, by show _ + _ = _; rw [hdi, hsi', BitVec.add_comm], hsi,
      by show _ - _ = _; rw [hsi'], by omega, hacc, hrS⟩
  · show m ⊨ (_ ∗ (x.p ↦₆₄* []) ∗ ((s.regs.rsi.toBitVec + s.regs.rdi.toBitVec + (0#64 - s.regs.rsi.toBitVec)) ↦₆₄* x.ws) ∗ R)
    rw [pointsToWords64_nil, emp_sepConj, show s.regs.rsi.toBitVec + s.regs.rdi.toBitVec + (0#64 - s.regs.rsi.toBitVec) = x.p by
      rw [hdi, BitVec.add_comm s.regs.rsi.toBitVec, BitVec.add_assoc, BitVec.add_comm s.regs.rsi.toBitVec, BitVec.sub_add_cancel, BitVec.add_zero]]
    exact hm
  · show 2 * (x.m - 0) + 1 < 2 * x.m + 2; omega

/-- **`cap_zero_seen` clears an area, wherever it lies.** -/
theorem zsAt_meets_code {k : Nat} (hk : XInfixAt code k) : zwAtC.Meets 0 (Kraken.Labels.label! "cap_zero_seen") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  have hreg : ∀ i, (cuts x R ra t).Region (zwC.Outcome 0 x R ra t) i := fun | .entry => r_entry hk x R ra t | .loop i => r_loop hk x R ra t i | .line i => r_line hk x R ra t i
  exact (cutsAt x R ra t).runs_label
    (fun
      | .entry => r_entryAt hk x R ra t
      | .loop i => fun _ hpre _ hmem => Runs.mono ((cuts x R ra t).runs_at hreg (.loop i) hpre hmem) fun _ h => Or.inl h
      | .line i => fun _ hpre _ hmem => Runs.mono ((cuts x R ra t).runs_at hreg (.line i) hpre hmem) fun _ h => Or.inl h)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.Prove.Cap16.ZeroSide.Seen
