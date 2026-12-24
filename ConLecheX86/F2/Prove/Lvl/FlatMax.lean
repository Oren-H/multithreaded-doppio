import ConLecheX86.F2.Prove.Lvl.FlatNum
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Flat
open ConLecheX86.Prove.Lvl.Zeroness (tagNe)
open ConLecheX86.F2.Prove.Lvl.Zeroness (lnode kids_units)

namespace ConLecheX86.F2.Prove.Lvl.Flat

variable [XHost]

/-- The block of a max in the code. -/
theorem at_b4 {k : Nat} (hk : XInfixAt code k) : XInfixAt b4 (k + List.length b0 + List.length b1 + List.length b2 + List.length b3) := by
  unfold code at hk
  iterate 11 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by first | rfl | simp only [List.length_append, Nat.add_assoc])

section
variable {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hE : Env x t)
include hk hE

set_option maxHeartbeats 2000000 in
/-- A max: its right child on the stack, on with the left one. -/
theorem r_max (o : G) (S : List (Level × Nat)) (l1 l2 : Level) (n : Nat) : (cuts x R ra t).Region (flatC.Outcome 0 x R ra t) (.node o S (.max l1 l2) n) := by
  xenter hk
  obtain ⟨hG, hcN, hdh, hsi, hno, hrun⟩ := hpre
  have hwf := hE.wf
  have har := hE.ar
  have hW := hE.wr
  have hrB := hE.rd
  have hB : x.B = s.regs.r15.toBitVec := by rw [hG.r15]; exact hE.r15.symm
  have hcap := hwf.cap_le
  have hlenc := har.len
  have hsp := hG.sp
  have hbp := hG.rbp
  have hroom := hG.room
  rw [← hsp] at hW
  simp only [Mem]
  rw [← hsp]
  rw [hB] at hrB ⊢
  obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdh
  obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
  have hj : s.regs.rdi.toBitVec.toNat < x.us.length := by omega
  have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 18 := tagXu htag
  replace hfo : u64At x.us (s.regs.rdi.toBitVec.toNat + 2) = pack a b := hfo
  obtain ⟨hka, hkb⟩ := kids_units hfo (Nat.lt_trans ha (by omega)) (Nat.lt_trans hb (by omega))
  have hwsl := hG.wsl
  have hr9 := hG.r9
  by_cases hn0 : o.n = 0
  ·
    xstep 4
    all_goals bv_pruneK
    refine X86WP.Loop.exit_goto_at (at_b4 hk) (X86WP.Loop.label_head (at_b4 hk) rfl) rfl ?_
    xstep 3
    focus xrun hk
    rotate_left 1
    · obtain ⟨n', hn'⟩ := step_some hbp (by omega) ‹(BitVec.setWidth 32 s.regs.rbp.toBitVec).ult 1#32 = false›
      exact absurd (hn'.symm.trans hn0) (Nat.succ_ne_zero _)
    · xcut (.out o)
      · exact ⟨hsp, hG.r15, hG.r14, hG.df, hG.kept, code_none hrun (by rw [hn0, walk]), hG.tab.len, hG.eA.len, hG.eB.len, hG.wsl⟩
      · simp only [Mem]
        rw [← hsp, hB]
        xsep hm
      · show 1 < base o + _; unfold base; split <;> omega
  have hl2 : 2 * S.length + 1 < o.ws.length := by omega
  have a1 := push_words hr9
  obtain ⟨w1, w2⟩ := push_wr hr9 (by omega) hW
  rw [pair32 hl2 a1]
  have K := fun (_ : Unit) => And.intro a1 hr9
  clear a1 hr9
  xrun hk
  · obtain ⟨n', hn'⟩ := step_some hbp (by omega) ‹(BitVec.setWidth 32 s.regs.rbp.toBitVec).ult 1#32 = false›
    obtain ⟨a1, hr9⟩ := K ()
    have hs32 := low32 hsi (by omega)
    have hb32 : (x.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32).toNat = b := by
      rw [← hkb, BitVec.toNat_setWidth]; exact (Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))).symm
    xcut (.node { o with n := n', ws := (o.ws.set (2 * S.length) (x.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).set (2 * S.length + 1) (BitVec.setWidth 32 s.regs.rsi.toBitVec) }
      ((l2, n) :: S) l1 n)
    · have hof : ∀ q ∈ (l2, n) :: S, q.2 + n' ≤ 600 := fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · show n + n' ≤ 600; omega
        · have := hG.offs q hq; omega
      have e1 : ((o.ws.set (2 * S.length) (x.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).set (2 * S.length + 1) (BitVec.setWidth 32 s.regs.rsi.toBitVec)).getD (2 * S.length) 0#32 =
          x.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32 := by rw [getD_set_ne (by omega), getD_set_self (by omega)]
      have e2 : ((o.ws.set (2 * S.length) (x.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).set (2 * S.length + 1) (BitVec.setWidth 32 s.regs.rsi.toBitVec)).getD (2 * S.length + 1) 0#32 =
          BitVec.setWidth 32 s.regs.rsi.toBitVec := getD_set_self (by rw [List.length_set]; exact hl2)
      have hstk := (hG.stk.set (v := x.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32) (Nat.le_refl _)).set (v := BitVec.setWidth 32 s.regs.rsi.toBitVec) (Nat.le_succ (2 * S.length))
      refine ⟨{ hG with r9 := push_at hr9, rbp := step_word hbp (by omega) hn', room := by show n' + (S.length + 1) ≤ 600; omega, offs := hof,
                        stk := ⟨by rw [e1, hb32]; exact hdb, by rw [e2]; exact hs32, hstk⟩, wsl := by rw [List.length_set, List.length_set]; exact hwsl },
        hcN, ?_, hsi, by show n + n' ≤ 600; omega, ?_⟩
      · show x.st.decodeL (BitVec.setWidth 64 _).toNat = some l1
        rw [hka]; exact hda
      · rw [hn', walk] at hrun; exact hrun
    · simp only [Mem]
      rw [← hsp, hB, pair32_set hl2 a1]
      xsep hm
    · show base o + 100 * (4 * n' + 2 * (S.length + 1) + 1) < base o + 100 * (4 * o.n + 2 * S.length + 1); omega
  · exact absurd (step_none hbp (by omega) ‹(BitVec.setWidth 32 s.regs.rbp.toBitVec).ult 1#32 = true›) hn0

end

end ConLecheX86.F2.Prove.Lvl.Flat
