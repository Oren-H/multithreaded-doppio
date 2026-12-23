import ConLecheX86.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.ClassOfMotiveVar

open ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.ClassOfMotiveVar
open ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor (code code_eq_text)

variable [XHost]

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (comvC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hun, hsi, hdx, h60, hle, h11, hrA, hrS⟩, hi, hnot⟩ := hpre
  have hi1 : (s.regs.rax.toBitVec + 1#64).toNat = s.regs.rax.toBitVec.toNat + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdi : s.regs.rdi = t.regs.rdi := hun.1
  have hcx : s.regs.rcx = t.regs.rcx := hun.2.2.2.1
  xrun hk
  ·
    rename_i hne
    have hlt : s.regs.rax.toBitVec.toNat < x.ms.length := by
      have h1 := beq_eq_false_iff_ne.1 hne
      rw [hdx] at h1
      have h2 : s.regs.rax.toBitVec.toNat ≠ x.ms.length := fun h => h1 (BitVec.eq_of_toNat_eq (by
        simp only [BitVec.toNat_ofNat]; omega))
      omega
    rw [words32RO_splitB _ s.regs.rax.toBitVec x.ms hlt]
    xrun hk
    ·
      rename_i hne2
      have hne3 : (x.ms.getD s.regs.rax.toBitVec.toNat 0#32).toNat ≠
          t.regs.rcx.toBitVec.toNat - t.regs.rdi.toBitVec.toNat := by
        intro h; apply beq_eq_false_iff_ne.1 hne2
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h11, ← h]
        exact Nat.mod_eq_of_lt (by have := (x.ms.getD s.regs.rax.toBitVec.toNat 0#32).isLt; omega)
      xcut .loop
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hsi, hdx, h60, hle, h11, hrA, hrS⟩, by rw [hi1]; omega, ?_⟩
        rw [hi1]; intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
        · exact hnot j h
        · subst h; exact hne3
      · rw [words32RO_splitB _ s.regs.rax.toBitVec x.ms hlt]
        exact hm
      · rw [hi1]; omega
    ·
      rename_i heq
      have heq' : (x.ms.getD s.regs.rax.toBitVec.toNat 0#32).toNat =
          t.regs.rcx.toBitVec.toNat - t.regs.rdi.toBitVec.toNat := by
        rw [← h11, ← heq, BitVec.toNat_setWidth]
        exact (Nat.mod_eq_of_lt (by have := (x.ms.getD s.regs.rax.toBitVec.toNat 0#32).isLt; omega)).symm
      xend
      rw [← words32RO_splitB _ s.regs.rax.toBitVec x.ms hlt, hsi, hsp] at hm
      refine comv_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
      show s.regs.rax.toBitVec = _
      simp only [classOfMotiveVar, hle, ↓reduceIte]
      rw [findIdx_some (c := s.regs.rax.toBitVec.toNat) (by simpa using hlt)
        (by rw [posOf_getElem hlt]; exact heq')
        (fun j hj => by rw [posOf_getElem (by omega)]; exact hnot j hj)]
      simp only [optReg, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  ·
    rename_i heq
    have hn : s.regs.rax.toBitVec.toNat = x.ms.length := by
      rw [heq, hdx, BitVec.toNat_ofNat]; omega
    xend
    rw [hsi, hsp] at hm
    refine comv_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    simp only [classOfMotiveVar, hle, ↓reduceIte]
    rw [findIdx_none (fun j hj => by
      rw [posOf_getElem (by simpa using hj)]; exact hnot j (by simp at hj; omega))]
    rfl

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (comvC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, ⟨hsi, hdx, h60⟩, hra, hrS⟩ := hpre
  simp only [comvC] at hmem hra
  have hdi : s.regs.rdi = t.regs.rdi := hun.1
  have hcx : s.regs.rcx = t.regs.rcx := hun.2.2.2.1
  xrun hk
  ·
    have hge : s.regs.rcx.toBitVec.ult s.regs.rdi.toBitVec = false := by assumption
    have hle : s.regs.rdi.toBitVec.toNat ≤ s.regs.rcx.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hge; omega
    xcut .loop
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ?_, hsi, hdx, h60, ?_, ?_, ?_, hrS⟩, by simp, by simp⟩
      · exact hun
      · rw [← hdi, ← hcx]; exact hle
      · show (s.regs.rcx.toBitVec - s.regs.rdi.toBitVec).toNat = _
        rw [← hdi, ← hcx, BitVec.toNat_sub]; omega
      · rw [hsi]; exact hra
    · rw [hsi]; exact hm
    · show x.ms.length - 0 < 2 ^ 64; omega
  ·
    rename_i hlt
    have hlt' : s.regs.rcx.toBitVec.toNat < s.regs.rdi.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; exact hlt
    xend
    rw [hsp] at hm
    refine comv_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show 18446744073709551615#64 = _
    rw [← hdi, ← hcx]
    simp only [classOfMotiveVar, show ¬ s.regs.rdi.toBitVec.toNat ≤ s.regs.rcx.toBitVec.toNat by omega,
      ↓reduceIte]
    rfl

/-- **`ib_class_of_motive_var` meets its contract** on every host that holds the file's code, at every placement
`k`. -/
theorem comv_meets_code {k : Nat} (hk : XInfixAt code k) :
    comvC.Meets 0 (Kraken.Labels.label! "ib_class_of_motive_var") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hargs, hacc, hstk.ret (by decide)⟩
    hmem

theorem comv_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_read_minor k) :
    comvC.Meets 0 (Kraken.Labels.label! "ib_class_of_motive_var") :=
  comv_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
