import ConLecheX86.F2.Again.Unresolve.Cuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Again.Unresolve

variable [XHost]

/-- The entry: the walk starts at unit 2. -/
theorem r_entry {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hx, ⟨a1, a2, a3⟩, hrS⟩ := hpre
  have h14 : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have hP : x.P < 2 ^ 64 := by have := hx.top; have := hx.fits; have := hx.small; omega
  have hst := Inv.start hx (same01 hx)
  simp only [capUnresolveC, BvarCells, MachineData.noMem, -List.reduceReplicate]
  rw [← h14, ← h15]
  generalize List.replicate 65536 0#32 = bv at hst ⊢
  xrun hk
  xcut (.test x.us bv 2)
  · exact ⟨hx, hsp, hsaved, hdf, hkept, ⟨a1, a2, a3⟩, hrS, by first | rfl | decide | simp, by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hP, hst⟩
  · simp only [cells]
    xsep hm
  · omega

/-- The test at the loop's head. -/
theorem r_test {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a : Nat) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.test us bv a) := by
  xenter hk
  obtain ⟨hx, hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hi⟩ := hpre
  have hle := hi.le hx
  simp only [cells]
  xrun hk
  · rename_i hlt
    have hlt' : a < x.P := by
      have h1 : s.regs.rdi.toBitVec.toNat < s.regs.r8.toBitVec.toNat := by simpa [BitVec.ult] using hlt
      omega
    xcut (.node us bv a)
    · exact ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt'⟩, hi⟩
    · simp only [cells]
      xsep hm
    · omega
  · rename_i hult
    have hge : x.P ≤ a := by
      have h1 : ¬ (s.regs.rdi.toBitVec.toNat < s.regs.r8.toBitVec.toNat) := by simpa [BitVec.ult] using hult
      omega
    have hPa : a = x.P := Nat.le_antisymm hle hge
    subst hPa
    have h14 : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
    have h15 : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
    xend
    rw [hsp, h14, h15] at hm
    exact ur_ret (congrArg (fun r => r.toBitVec + 8#64) hsp) hdf hsaved hkept (hi.done hx) (by show m ⊨ _; xsep hm)

/-- The step to the next unit. -/
theorem r_next {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a u : Nat) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.next us bv a u) := by
  xenter hk
  obtain ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hsi, hu⟩ := hpre
  have hle := hi.le hx
  have hP : x.P < 2 ^ 64 := by have := hx.top; have := hx.fits; have := hx.small; omega
  xrun hk
  xcut (.test us bv (a + u))
  · refine ⟨hx, hsp, hsaved, hdf, hkept, hacc, hrS, ?_, h8, hi⟩
    show (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec).toNat = a + u
    rw [BitVec.toNat_add, hdi, hsi]; omega
  · exact hm
  · omega

/-- The header's byte is stored. -/
theorem r_put {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a u : Nat) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.put us bv a u) := by
  xenter hk
  obtain ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hsi, hb⟩ := hpre
  have ha : a < us.length := by rw [hi.len]; have := hx.top; have := hx.fits; omega
  have hdl : s.regs.rdi.toBitVec.toNat < us.length := by rw [hdi]; exact ha
  have hw : WrOK s.regs.r15.toBitVec (4 * us.length) := by rw [hi.len]; exact hacc.1
  have hle := ConLecheX86.F2.Flush.Rehash.Tiles2.le hi.tiles
  have hpos := hi.pos
  simp only [cells]
  xrun hk
  xcut (.next (us.set a (putU (us.getD a 0#32) 1 .W8 (s.regs.rax.toBitVec.setWidth 8))) bv a u)
  · exact ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi.put ha _ hb, hsi, hpos⟩
  · simp only [cells]
    rw [← hdi]
    xsep hm
  · omega

/-- The byte from two headers. -/
theorem r_two {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a u : Nat) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.two us bv a u) := by
  xenter hk
  obtain ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hsi, n, hn, h9, hb⟩ := hpre
  xrun hk
  xcut (.put us bv a u)
  · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hsi, ?_⟩
    exact (two_val _ _ _ h9 hn).trans hb.symm
  · exact hm
  · omega

end ConLecheX86.F2.Again.Unresolve
