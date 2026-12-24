import ConLecheX86.F2.Prove.Lvl.Nf.GoTail

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

variable [XHost]

section
variable {k : Nat} (hk : XInfixAt Go.code k) (x : GoA) (d : Nat) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
theorem r_keep (f : Fr) (σ : St) (r : Nat × Nat) : Goal x d lo R ra t (.keep f σ r) := by
  xenter hk
  obtain ⟨hE, hG, hr1, hr2, hF, hrun⟩ := hpre
  have hsum := hG.st.sum
  have hleft := hG.st.left
  have hFw := hE.fr.wr
  have hbp : x.F = s.regs.rbp.toBitVec := by rw [hG.rbp]; exact hE.rbp.symm
  simp only [cutMem]
  unfold BM FrM
  rw [hbp] at hFw ⊢
  xstep 3
  ·
    rename_i h0
    have h0' : σ.left = 0 := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h0; omega
    xcut (.fail { f with left := f.left - 1#32 })
    · exact ⟨hE, ⟨hG.sp, hG.rbp, hG.r15, hG.r14, hG.df⟩, ⟨hG.st.lens.bits, hG.st.lens.tab, hG.st.lens.W⟩, by rw [hrun, keep_none h0']⟩
    · simp only [cutMem]; unfold BM FrM; rw [hbp]; xsep hm
    · show cutMeas x _ < cutMeas x _; simp only [cutMeas]; omega
  rename_i h0
  obtain ⟨n, hn⟩ : ∃ n, σ.left = n + 1 := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h0
    exact ⟨σ.left - 1, by omega⟩
  have hl : f.left - 1#32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  xrun hk
  obtain ⟨w, hw⟩ : ∃ w, s.regs.rbx.toBitVec * 11400714819323198485#64 = w := ⟨_, rfl⟩
  rw [hw]
  xcut (.probe f σ r n 0)
  · refine ⟨hE, ⟨⟨hG.sp, hG.rbp, hG.r15, hG.r14, hG.df⟩, hG.rbx, hG.r12, hG.r13, hG.ble, hG.st, hG.ok, hG.new⟩, hr1, hr2, hF.congr rfl rfl, hn, by decide, ?_, fun j h => absurd h (Nat.not_lt_zero j), hrun⟩
    rw [Nat.add_zero, Nat.mod_eq_of_lt (home_lt _)]
    exact home_word hG.rbx hw
  · simp only [cutMem]; unfold BM FrM; rw [hbp, ← hl]; xsep hm
  · show cutMeas x _ < cutMeas x _; simp only [cutMeas]; omega

end

end ConLecheX86.F2.Prove.Lvl.Nf
