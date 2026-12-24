import ConLecheX86.F2.Prove.F7.LeafGuardBPut
import ConLecheX86.F2.Prove.F7.LeafGoBEntry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafB.Guard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

open_if_ns ConLecheX86.F2.Prove.F7.IotaB.LeafB
open ConLecheX86.F2.Prove.F7.IotaB.LeafGoProofB (slotJ_lt slotJ16 slot_cells_at slot_join_at off_eq' sw_hdr)
open ConLecheX86.F2.Prove.F7.IotaB.LeafB (fv_clear)

variable [XHost]

set_option maxHeartbeats 2000000 in
theorem r_put {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k) (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32)) (e q i n : Nat) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.put gen ws F e q i n) := by
  xenter hk
  obtain ⟨hL, hnext, hr8, hG⟩ := hpre
  obtain ⟨hcom, hbp, hF, ⟨hwlen, hstw, hdew⟩, hmarks, hr10, hr11, hr9, hsi, hdx, hin, hn16, hq⟩ := id hL
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩ := id hcom
  obtain ⟨hwf0, hvfab, hvbase, hmwslen, hmwstamps, hwb, holim⟩ := id hargs
  obtain ⟨hB, -, -, -, hW, -⟩ := id hacc
  rw [← h15] at hB
  obtain ⟨he32, he3⟩ := hG.at hwf0
  have hr8B : s.regs.r8.toBitVec = BitVec.ofNat 64 e := reg_eq hr8
  have h4 : (s.regs.r8.toBitVec * 4#64).toNat = 4 * e := by
    rw [BitVec.toNat_mul, hr8]; simp only [BitVec.toNat_ofNat]; lia
  have hidx : (s.regs.r8.toBitVec * 4#64).toNat / 4 = e := by lia
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hG.1
  obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Kept.Fresh.nodes_of_viewE hv
  have hfc := fv_clear hwf0.arena hent
  rw [sw_hdr] at hfc
  simp only [GMem, WalkCells, BlkCells]
  rw [← h15]
  xstep 3
  ·
    xcut (.second gen ws F q i n)
    · exact ⟨hL.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hnext⟩
    · simp only [GMem, WalkCells, BlkCells]
      rw [h15] at hm
      xsep hm
    · lia
  rename_i hfv
  have hfvT : x.st.hasFV e = true := by
    have h1 : ¬ (x.img.us.getD e 0#32 &&& 256#32 = 0#32) := by
      first
        | (rw [hidx] at hfv; exact beq_eq_false_iff_ne.mp hfv)
        | (rw [hr8] at hfv; exact beq_eq_false_iff_ne.mp hfv)
    simpa using (not_congr hfc).mp h1
  have hj := slotJ_lt e
  have hJ16 := slotJ16 e
  obtain ⟨J, hJ⟩ : ∃ J : BitVec 64, J = BitVec.ofNat 64 (16 * slotOf (BitVec.ofNat 64 e)) := ⟨_, rfl⟩
  have hrcx : (11400714819323198485#64 * s.regs.r8.toBitVec) >>> 44 &&& 18446744073709551600#64 = J := by
    rw [ConLecheX86.Prove.F11.slot_off, hr8B, hJ]
  have hA : s.regs.r10.toBitVec + J + 12582912#64 = x.wbase + BitVec.ofNat 64 (16 * slotJ e) := by
    rw [hr10, hJ]; exact slotA _ e
  have hAr : RdOK (s.regs.r10.toBitVec + J + 12582912#64) 16 := by
    rw [hA]
    exact RdOK.of_wr (hW.within (by rw [off_eq' _ (by simp only [aWords, kWords] at hJ16; lia)]; lia))
  have hAr8 : RdOK (s.regs.r10.toBitVec + J + 12582920#64) 4 :=
    RdOK.within hAr (by
      rw [show s.regs.r10.toBitVec + J + 12582920#64 - (s.regs.r10.toBitVec + J + 12582912#64) = 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have hj2 : 2 * slotJ e + 1 < ws.length := by lia
  xstep 4
  rw [hr9, hrcx]
  clear hrcx hr9
  rw [slot_cells_at x.wbase (s.regs.r10.toBitVec + J) ws (slotJ e) hA hj2]
  xrun hk
  ·
    xcut (.new gen ws F e q i n)
    · exact ⟨hL.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hnext, hr8, hG, hfvT, hJ⟩
    · rw [← slot_cells_at x.wbase _ ws (slotJ e) hA hj2] at hm
      simp only [GMem, WalkCells, BlkCells]
      rw [h15] at hm
      xsep hm
    · lia
  ·
    xcut (.second gen ws F q i n)
    · exact ⟨hL.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hnext⟩
    · rw [← slot_cells_at x.wbase _ ws (slotJ e) hA hj2] at hm
      simp only [GMem, WalkCells, BlkCells]
      rw [h15] at hm
      xsep hm
    · lia
  ·
    xcut (.new gen ws F e q i n)
    · exact ⟨hL.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hnext, hr8, hG, hfvT, hJ⟩
    · rw [← slot_cells_at x.wbase _ ws (slotJ e) hA hj2] at hm
      simp only [GMem, WalkCells, BlkCells]
      rw [h15] at hm
      xsep hm
    · lia

omit [XHost] in
/-- The waiting nodes with one more. -/
theorem wait_push {st : Store} {base e n : Nat} {F : List (BitVec 32)} (hF : F.length = 1024) (hn : n < 16) (he : e < 2 ^ 32)
    (hG : Good st base e) (hf : st.hasFV e = true)
    (hq : ∀ j, j < n → Good st base (F.getD j 0#32).toNat ∧ st.hasFV (F.getD j 0#32).toNat = true) :
    ∀ j, j < n + 1 → Good st base ((F.set n (BitVec.ofNat 32 e)).getD j 0#32).toNat ∧
      st.hasFV ((F.set n (BitVec.ofNat 32 e)).getD j 0#32).toNat = true := by
  intro j hj
  by_cases h : j = n
  · subst h
    rw [ConLecheX86.Prove.Walk.getD_set_same _ _ _ (by lia), BitVec.toNat_ofNat, Nat.mod_eq_of_lt he]
    exact ⟨hG, hf⟩
  · rw [ConLecheX86.Prove.Walk.getD_set_ne _ _ _ (Ne.symm h)]
    exact hq j (by lia)

set_option maxHeartbeats 2000000 in
theorem r_new {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k) (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32)) (e q i n : Nat) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.new gen ws F e q i n) := by
  xenter hk
  obtain ⟨hL, hnext, hr8, hG, hfv, hrcx⟩ := hpre
  obtain ⟨hcom, hbp, hF, ⟨hwlen, hstw, hdew⟩, hmarks, hr10, hr11, hr9, hsi, hdx, hin, hn16, hq⟩ := id hL
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩ := id hcom
  have hrl := t.regs.rsp.toBitVec.isLt
  have hsbn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 4152 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hwlo := harea.2.2
  have hlole := harea.1
  obtain ⟨hwf0, hvfab, hvbase, hmwslen, hmwstamps, hwb, holim⟩ := id hargs
  obtain ⟨-, -, -, -, hW, -⟩ := id hacc
  obtain ⟨he32, -⟩ := hG.at hwf0
  have hr8B : s.regs.r8.toBitVec = BitVec.ofNat 64 e := reg_eq hr8
  have hj := slotJ_lt e
  have hJ16 := slotJ16 e
  have hA : s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582912#64 = x.wbase + BitVec.ofNat 64 (16 * slotJ e) := by
    rw [hr10, hrcx]; exact slotA _ e
  have hAw16 : WrOK (s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582912#64) 16 := by
    rw [hA]
    exact hW.within (by rw [off_eq' _ (by simp only [aWords, kWords] at hJ16; lia)]; lia)
  have hAw : WrOK (s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582912#64) 8 :=
    WrOK.within hAw16 (by rw [BitVec.sub_self]; decide)
  have hAw8 : WrOK (s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582920#64) 4 :=
    WrOK.within hAw16 (by
      rw [show s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582920#64 -
        (s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582912#64) = 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  clear hAw16
  have hn4 : (s.regs.rdx.toBitVec * 4#64).toNat = 4 * n := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]; lia
  have hn4' : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = n := by lia
  have hn1 : (s.regs.rdx.toBitVec + 1#64).toNat = n + 1 := by
    rw [BitVec.toNat_add, hdx]; simp only [BitVec.toNat_ofNat]; lia
  have hr8W : BitVec.setWidth 32 s.regs.r8.toBitVec = BitVec.ofNat 32 e := by
    rw [hr8B]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hj' : 2 * slotJ e + 1 < ws.length := by lia
  have hAr : Ar gen (wPut ws (slotJ e) (BitVec.ofNat 64 e) gen (wRes ws (slotJ e))) :=
    ⟨by rw [length_wPut, hwlen], stamps_put hstw _ hj' _ _, deadExcept_put hdew (slotOf_lt _) _ _⟩
  have hM : Marks x.st t.regs.rsi.toBitVec.toNat gen (wPut ws (slotJ e) (BitVec.ofNat 64 e) gen (wRes ws (slotJ e))) :=
    hmarks.put hwlen hG.2 (by lia) (slotOf_lt _) _
  have hF' : (F.set n (BitVec.ofNat 32 e)).length = 1024 := by rw [List.length_set, hF]
  have hq' := wait_push hF hn16 he32 hG hfv hq
  simp only [GMem, WalkCells, BlkCells]
  rw [slot_cells_at x.wbase (s.regs.r10.toBitVec + s.regs.rcx.toBitVec) ws (slotJ e) hA hj']
  xrun hk
  ·
    xcut (.walk1 gen (wPut ws (slotJ e) (BitVec.ofNat 64 e) gen (wRes ws (slotJ e))) (F.set n (BitVec.ofNat 32 e)))
    · exact ⟨hcom.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hbp, hF, hAr, hM, hr10, hr11⟩
    · simp only [GMem, WalkCells, BlkCells]
      rw [← slot_join_at x.wbase (s.regs.r10.toBitVec + s.regs.rcx.toBitVec) ws (slotJ e) hA hj']
      rw [hn4', hr8W, hr8B, hr11] at hm
      xsep hm
    · lia
  ·
    rename_i hc
    have hn15 : n + 1 < 16 := by
      simp only [BitVec.ult, decide_eq_true_eq, hn1, BitVec.toNat_ofNat] at hc
      lia
    xcut (.second gen (wPut ws (slotJ e) (BitVec.ofNat 64 e) gen (wRes ws (slotJ e))) (F.set n (BitVec.ofNat 32 e)) q i (n + 1))
    · exact ⟨⟨hcom.regs rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hbp, hF', hAr, hM, hr10, hr11, hr9, hsi, hn1, by lia, hn15, hq'⟩, hnext⟩
    · simp only [GMem, WalkCells, BlkCells]
      rw [← slot_join_at x.wbase (s.regs.r10.toBitVec + s.regs.rcx.toBitVec) ws (slotJ e) hA hj']
      rw [hn4', hr8W, hr8B, hr11] at hm
      xsep hm
    · lia

end ConLecheX86.F2.Prove.F7.IotaB.LeafB.Guard
