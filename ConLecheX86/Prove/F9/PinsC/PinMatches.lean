import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.PinsC.Iface
import ConLecheX86Text.F9PinsC1
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9.LpsEq (lpsEqC)

namespace ConLecheX86.Prove.F9.PinsC.PinMatches

/-! ## The code -/

def b0 : Program := ⸨prog|
pin_matches:
  cmpl 4(%rcx), %edi
  jne pin_matches__no
  cmpl 8(%rcx), %edx
  jne pin_matches__no
  leaq 4(%rsi), %rdi
  movl (%rsi), %esi
  leaq 16(%rcx), %rdx
  movl 12(%rcx), %ecx
  jmp lps_eq⸩

def b1 : Program := ⸨prog|
pin_matches__no:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1

/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F9PinsC1.fn.pin_matches := by rfl

/-! ## The cut table: one cut at the entry -/

inductive Cut | entry

variable [XHost]

def cuts (x : PMArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pin_matches"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pinMatchesC.args x s.noMem ∧ pinMatchesC.acc x s.noMem ∧
        StackOK 0 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pinMatchesC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-! ## The tail jump into `lps_eq` -/

def lpsArgs (x : PMArgs) : LpsEq.Args := ⟨x.L + 4#64, x.P + 16#64, x.as, x.ps⟩

/-- The frame of the jump: the cells of `pin_matches` that `lps_eq` does not take, and the caller's frame. -/
def lpsFrame (x : PMArgs) (R : SepProp) : SepProp :=
  (x.L ↦₃₂ᵣ BitVec.ofNat 32 x.as.length) ∗ ((x.P + 4#64) ↦₃₂ᵣ x.nm) ∗ ((x.P + 8#64) ↦₃₂ᵣ x.ty) ∗
    ((x.P + 12#64) ↦₃₂ᵣ BitVec.ofNat 32 x.ps.length) ∗ R

omit [XHost] in
/-- The six cells of `PMCells` with the frame, regrouped as `lps_eq`'s two lists and the rest. -/
theorem swap6 (A B C D E G R : SepProp) :
    (B ∗ G) ∗ (A ∗ C ∗ D ∗ E ∗ R) = (A ∗ B ∗ C ∗ D ∗ E ∗ G) ∗ R := by
  ac_rfl

omit [XHost] in
/-- A u32 count, zero-extended (`movl (%rsi), %esi`). -/
theorem zext_ofNat {n : Nat} (hn : n < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem call0_of_sat {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) (sat_split_retCell hm)
  have h0 : m' ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ P := by
    rw [memRegion_zero, emp_sepConj]; exact hm'
  exact sat_split_region (by decide) h0

/-- **The tail jump's outcomes**: an outcome of `lps_eq` entered at the jump state `s` (ghost `lpsArgs x`, frame
`lpsFrame x R`) is an outcome of `pin_matches` entered at `t`, when the name and the type matched and `s` keeps
`t`'s stack pointer, callee-saved registers and machine constants. -/
theorem tail_out {x : PMArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {st : MachineState}
    (h : lpsEqC.Outcome 0 (lpsArgs x) (lpsFrame x R) ra s st)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hn : x.n = x.nm) (ht : x.t = x.ty) : pinMatchesC.Outcome 0 x R ra t st := by
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, hres, -⟩ | ⟨he, -⟩
  · obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
    refine Or.inl ⟨hpc, ⟨by rw [hrsp, hsp], hdf,
      ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩, ?_⟩, ?_, ?_⟩
    · rw [← hsp]
      refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h' => h')
        (fun _ h' => SepProp.Satisfies.mono ?_ h') h) hm
      simp only [lpsEqC, lpsArgs, lpsFrame, pinMatchesC, PMCells]
      rw [swap6]
      exact entails_refl _
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
    · show st.data.regs.rax.toBitVec = if x.n = x.nm ∧ x.t = x.ty ∧ x.as = x.ps then 1#64 else 0#64
      rw [hres]
      by_cases hh : x.as = x.ps <;> simp [lpsArgs, hn, ht, hh]
  · exact he.elim

/-- A return of `pin_matches` with `rax` its answer. -/
theorem pm_ret {x : PMArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if x.n = x.nm ∧ x.t = x.ty ∧ x.as = x.ps then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (PMCells x ∗ R)) :
    pinMatchesC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  rw [memRegion_zero, emp_sepConj]
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hlps : lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (x : PMArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pinMatchesC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hdx, hcx, has, hps⟩, ⟨hrL, hrP, hrPs⟩, hstk⟩ := hpre
  have hsi' : s.regs.rsi.toBitVec = x.L := hsi
  have hcx' : s.regs.rcx.toBitVec = x.P := hcx
  have hdi' : BitVec.setWidth 32 s.regs.rdi.toBitVec = x.n := hdi
  have hdx' : BitVec.setWidth 32 s.regs.rdx.toBitVec = x.t := hdx
  have hrL0 := hrL
  have hrPs0 := hrPs
  rw [← hsi'] at hrL
  rw [← hcx'] at hrP hrPs
  have hrS : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  simp only [pinMatchesC, PMCells]
  rw [← hsi', ← hcx']
  xrun hk
  ·
    rename_i hnm hty
    have hn : x.n = x.nm := hdi'.symm.trans hnm
    have ht : x.t = x.ty := hdx'.symm.trans hty
    refine exit_runs (fun m hm => ?_)
    rw [hsi', hcx'] at hm
    rw [← swap6] at hm
    refine Contract.Meets.use hlps (x := lpsArgs x) (R := lpsFrame x R) (ra := ra) ?_ ?_ ?_ ?_ ?_
    · refine call0_of_sat hal hdf ?_
      simp only [lpsEqC, lpsArgs, lpsFrame]
      exact hm
    · simp only [lpsEqC, lpsArgs, MachineData.noMem]
      refine ⟨by rw [hsi'], zext_ofNat has, by rw [hcx'], zext_ofNat hps, by omega, by omega⟩
    · simp only [lpsEqC, lpsArgs]
      exact ⟨hrL0.sub 4 (4 * x.as.length) (by omega), hrPs0⟩
    · exact hstk
    · intro st hst
      exact Eventually.done _ (Or.inl (tail_out hst hsp hsaved hkept hn ht))
  ·
    rename_i hne _
    simp only [beq_eq_false_iff_ne, ne_eq] at hne
    xend
    rw [hsi', hcx', hsp] at hm
    refine pm_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    show (0#64 : BitVec 64) = _
    rw [ite_eq_right_iff.mpr]
    rintro ⟨h, -⟩
    exact absurd (hdi'.trans h) hne
  ·
    rename_i hnm hne _
    simp only [beq_eq_false_iff_ne, ne_eq] at hne
    xend
    rw [hsi', hcx', hsp] at hm
    refine pm_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    show (0#64 : BitVec 64) = _
    rw [ite_eq_right_iff.mpr]
    rintro ⟨-, h, -⟩
    exact absurd (hdx'.trans h) hne

/-- **`pin_matches` meets `pinMatchesC`** on every host that holds its code, at every placement `k`, RELATIVE to
`lps_eq`'s contract. -/
theorem pinMatches_meets_code {k : Nat} (hk : XInfixAt code k)
    (hlps : lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")) :
    pinMatchesC.Meets 0 (Kraken.Labels.label! "pin_matches") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hlps x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem pin_matches_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9PinsC1.fn.pin_matches k)
    (hlps : lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")) :
    pinMatchesC.Meets 0 (Kraken.Labels.label! "pin_matches") :=
  pinMatches_meets_code (code_eq_text ▸ hk) hlps

end ConLecheX86.Prove.F9.PinsC.PinMatches
