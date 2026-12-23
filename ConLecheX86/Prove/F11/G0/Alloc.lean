import ConLecheX86.Prove.F11.G0.Code
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.Store.GenProbe
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)
open ConLecheX86.Prove.Store (and_m8_toNat)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc round8 AllocArgs ibAllocC)

namespace ConLecheX86.Prove.F11.G0.Alloc

open ConLecheX86.Prove.F11.G0.AllocCode (code b0)

variable [XHost]

inductive Cut | entry

def cuts (x : AllocArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_alloc"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ ibAllocC.args x s ∧ ibAllocC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (ibAllocC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- A return of `ib_alloc`: what the contract's outcome asks, from the result and the memory. -/
theorem alloc_ret {x : AllocArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hle : t.regs.rdi.toBitVec.toNat ≤ x.lim.toNat - x.top.toNat)
    (hax : st.regs.rax.toBitVec = x.top) (hdi : st.regs.rdi = t.regs.rdi)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((IbRoom t.regs.r14.toBitVec x.base (x.top + BitVec.ofNat 64 (round8 t.regs.rdi.toBitVec.toNat)) x.lim ∗
        memRegion x.top (round8 t.regs.rdi.toBitVec.toNat)) ∗ R)) :
    ibAllocC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hax, hdi⟩
  apply sysv_ret_mem (by omega)
  simp only [ibAllocC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact SepProp.pure_intro ⟨hle, hax⟩

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : AllocArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x R ra t).Region (ibAllocC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hok, ⟨hr936, hw944, hr952, hwtop⟩, hrS⟩ := hpre
  have hr944 := RdOK.of_wr hw944
  simp only [ibAllocC, IbRoom] at hmem ⊢
  rw [← h14]
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_mem hm⟩
  ·
    have hnot : BitVec.ult (x.lim - x.top) s.regs.rdi.toBitVec = false := by assumption
    obtain ⟨hle1, hle2, halt, hall⟩ := hok
    have hlim := x.lim.isLt
    have hsub : (x.lim - x.top).toNat = x.lim.toNat - x.top.toNat := by
      rw [BitVec.toNat_sub]; omega
    have hn : s.regs.rdi.toBitVec.toNat ≤ x.lim.toNat - x.top.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hsub] at hnot; omega
    have h7 : (s.regs.rdi.toBitVec + 7#64).toNat = s.regs.rdi.toBitVec.toNat + 7 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hr8 : (s.regs.rdi.toBitVec + 7#64 &&& 18446744073709551608#64) =
        BitVec.ofNat 64 (round8 s.regs.rdi.toBitVec.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [and_m8_toNat, h7, BitVec.toNat_ofNat]; unfold round8; omega
    have hr8le : round8 s.regs.rdi.toBitVec.toNat ≤ x.lim.toNat - x.top.toNat := by unfold round8; omega
    have htop8 : (x.top + BitVec.ofNat 64 (round8 s.regs.rdi.toBitVec.toNat)).toNat =
        x.top.toNat + round8 s.regs.rdi.toBitVec.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hreg : memRegion x.top (x.lim.toNat - x.top.toNat) =
        memRegion x.top (round8 s.regs.rdi.toBitVec.toNat) ∗
          memRegion (x.top + BitVec.ofNat 64 (round8 s.regs.rdi.toBitVec.toNat))
            (x.lim.toNat - (x.top + BitVec.ofNat 64 (round8 s.regs.rdi.toBitVec.toNat)).toNat) := by
      rw [htop8, ← memRegion_split _ _ _ (by omega)]
      congr 1; omega
    xend
    rw [hr8, hreg] at hm
    refine alloc_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩
      hkept (by rw [← hdi]; exact hn) rfl hdi ?_
    show m ⊨ _
    simp only [IbRoom]
    rw [hsp, h14, hdi] at hm
    xsep hm

/-- **`ib_alloc` meets `ibAllocC`** on every host that holds its code, at every placement `k`. -/
theorem ib_alloc_meets_code {k : Nat} (hk : XInfixAt code k) :
    ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

theorem ib_alloc_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F11G0_1.fn.ib_alloc k) :
    ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") :=
  ib_alloc_meets_code (ConLecheX86.Prove.F11.G0.AllocCode.code_eq_text ▸ hk)

end ConLecheX86.Prove.F11.G0.Alloc
