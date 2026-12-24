import ConLecheX86.F2.Prove.Lvl.FlatNum

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Flat

namespace ConLecheX86.F2.Prove.Lvl.Flat

variable [XHost]

section
variable {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hE : Env x t)
include hk hE

set_option maxHeartbeats 2000000 in
/-- An entry is left: it is the next node. -/
theorem r_pop_cons (o : G) (a : Level) (n : Nat) (S : List (Level × Nat)) : (cuts x R ra t).Region (flatC.Outcome 0 x R ra t) (.pop o ((a, n) :: S)) := by
  xenter hk
  obtain ⟨hG, hcN, hrun⟩ := hpre
  have hW := hE.wr
  have hsp := hG.sp
  have hr9 := hG.r9
  have hroom := hG.room
  have hwsl := hG.wsl
  obtain ⟨hst1, hst2, hst3⟩ := hG.stk
  simp only [List.length_cons] at hr9 hroom
  rw [← hsp] at hW
  simp only [Mem]
  rw [← hsp]
  have hne := pop_ne hr9 hG.r12 (by lia)
  have hr9' := pop_at hr9
  have hl2 : 2 * S.length + 1 < o.ws.length := by lia
  have a1 := push_words hr9'
  obtain ⟨w1, w2⟩ := push_wr hr9' (by lia) hW
  have w3 := RdOK.of_wr w1
  have w4 := RdOK.of_wr w2
  rw [pair32 hl2 a1]
  have K := fun (_ : Unit) => And.intro a1 (And.intro hr9' hr9)
  clear a1 hr9 hr9'
  xrun hk
  obtain ⟨a1, hr9', hr9⟩ := K ()
  xcut (.node o S a n)
  · refine ⟨{ hG with r9 := hr9', stk := hst3, room := by lia, offs := fun q hq => hG.offs q (List.mem_cons_of_mem _ hq) }, hcN, ?_, ?_, hG.offs _ List.mem_cons_self, hrun⟩
    · show x.st.decodeL (BitVec.setWidth 64 _).toNat = some a
      rw [wide32]; exact hst1
    · show (BitVec.setWidth 64 _).toNat = n
      rw [wide32]; exact hst2
  · simp only [Mem]
    rw [← hsp, pair32 hl2 a1, show s.regs.r9.toBitVec - 8#64 + 4#64 = s.regs.r9.toBitVec - 4#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm
  · show base o + 100 * (4 * o.n + 2 * S.length + 1) < base o + 100 * (4 * o.n + 2 * (S.length + 1)); lia

set_option maxHeartbeats 2000000 in
/-- Nothing is left of the first side: the second one begins. -/
theorem r_pop_l (o : G) (hrt : o.rt = false) : (cuts x R ra t).Region (flatC.Outcome 0 x R ra t) (.pop o []) := by
  xenter hk
  obtain ⟨hG, hcN, hrun⟩ := hpre
  have hW := hE.wr
  have hsp := hG.sp
  have hr11 : s.regs.r11.toBitVec = s.regs.rsp.toBitVec + 264#64 := by rw [hG.r11, hrt]; rfl
  have he : s.regs.r9.toBitVec = s.regs.r12.toBitVec := by rw [hG.r9, hG.r12]; simp
  have hne : s.regs.r11.toBitVec ≠ s.regs.rsp.toBitVec + 328#64 := by rw [hr11]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hv32 : x.v < 2 ^ 32 := by
    obtain ⟨ent, hent⟩ := ConLecheX86.Prove.Lvl.Zww.view_of_decodeL hE.dm
    have := (ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hE.wf hE.ar hent).1
    have := hE.wf.cap_le; have := hE.ar.len; lia
  rw [← hsp] at hW
  simp only [Mem]
  rw [← hsp]
  clear hr11
  xrun hk
  have hr13 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = x.v := by
    have := hG.r13; simp only [BitVec.toNat_setWidth, this]; lia
  xcut (.node { o with rt := true, Nl := o.N, Pl := o.P, N := [], n := 600, c := 0, cl := BitVec.setWidth 32 s.regs.rbx.toBitVec } [] x.m 0)
  · have eA := hG.eA; have eB := hG.eB
    rw [hrt] at eA eB
    refine ⟨{ hG with r11 := rfl, r9 := by show s.regs.r12.toBitVec = _; rw [hG.r12]; simp, rbp := rfl, rbx := rfl, stk := trivial, eA := eA, eB := eB, room := Nat.le_refl 600, offs := fun q hq => (by cases hq), cb := Nat.zero_le _,
                      cL := fun _ => by show COK (BitVec.setWidth 32 s.regs.rbx.toBitVec).toNat o.N; rw [low32 hG.rbx hG.cb]; exact hcN }, COK.empty, ?_, by first | trivial | rfl, by decide, ?_⟩
    · show x.st.decodeL (BitVec.setWidth 64 _).toNat = some x.m
      rw [hr13]; exact hE.dm
    · unfold Run at hrun
      rw [hrt, walk] at hrun
      exact ⟨hrun, rfl⟩
  · simp only [Mem]
    rw [← hsp]
    xsep hm
  · show base _ + _ < base o + _
    unfold base; rw [hrt]
    show 1000 + 100 * (4 * 600 + 2 * 0 + 1) < 1001000 + _
    lia

set_option maxHeartbeats 2000000 in
/-- Nothing is left of the second side: the end's loop. -/
theorem r_pop_r (o : G) (hrt : o.rt = true) : (cuts x R ra t).Region (flatC.Outcome 0 x R ra t) (.pop o []) := by
  xenter hk
  obtain ⟨hG, hcN, hrun⟩ := hpre
  have hW := hE.wr
  have hsp := hG.sp
  have hr11 : s.regs.r11.toBitVec = s.regs.rsp.toBitVec + 328#64 := by rw [hG.r11, hrt]; rfl
  have he : s.regs.r9.toBitVec = s.regs.r12.toBitVec := by rw [hG.r9, hG.r12]; simp
  rw [← hsp] at hW
  simp only [Mem]
  rw [← hsp]
  xrun hk
  have eA := hG.eA; have eB := hG.eB; have cL := hG.cL hrt
  rw [hrt] at eA eB
  unfold Run at hrun
  rw [hrt, walk] at hrun
  have lo : ∀ {N : List (Option Name × Nat)} {c : Nat}, Low N → COK c N → c ≤ max o.cl.toNat o.c → ∀ y s, (some y, s) ∈ N → s < min 7 (max o.cl.toNat o.c) + 1 := fun hl hc hle y s hm => by
    have h1 := hl y s hm
    have h2 := hc.1 _ hm
    simp only at h2; lia
  have z : min 7 (max o.cl.toNat o.c) + 1 - (min 7 (max o.cl.toNat o.c) + 1) = 0 := Nat.sub_self _
  xcut (.k o (min 7 (max o.cl.toNat o.c) + 1) (min 7 (max o.cl.toNat o.c)))
  · exact { sp := hsp, r15 := hG.r15, r14 := hG.r14, df := hG.df, kept := hG.kept, rcx := wide32 _, rbx := hG.rbx, cb := hG.cb, rsi := top_word hG.rbx hG.cb, km := Nat.lt_succ_self _, m8 := by lia,
            r9 := by rw [z]; rfl, r10 := by rw [z]; rfl, r11 := by rw [z]; rfl, r12 := by rw [z]; rfl, tab := hG.tab, eA := eA, eB := eB, cL := cL, cN := hcN, wsl := hG.wsl,
            loL := lo eA.low cL (Nat.le_max_left _ _), loN := lo eB.low hcN (Nat.le_max_right _ _), runL := hrun.1, runR := hrun.2 }
  · simp only [Mem]
    rw [← hsp]
    xsep hm
  · show 100 + _ < base o + _
    unfold base; rw [hrt]
    show _ < 1000 + _
    lia
end

end ConLecheX86.F2.Prove.Lvl.Flat
