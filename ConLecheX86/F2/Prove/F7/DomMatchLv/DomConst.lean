import ConLecheX86.F2.Prove.F7.DomMatchLv.DomCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of ULoc)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC goNeed goModel any_of bin_b_of_z bin_b_of_nz bin_split32)
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

open Code

variable [XHost]

omit [XHost] in
/-- An address in the arena: unit `la`, four bytes a unit. -/
theorem addr_unit {r B : BitVec 64} {h la len : Nat} (hr : r.toNat = h) (hla : la = h + 4) (hl : la ≤ len) (hlen : len ≤ 2 ^ 32) :
    B + r * 4#64 + 16#64 = B + BitVec.ofNat 64 (4 * la) := by
  have hr' : r = BitVec.ofNat 64 h := by rw [← hr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  subst hla
  rw [hr']; clear hr hr'
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
/-- A constant: the name, the two lengths. -/
theorem rd_const {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) (c l c' l' : Nat) :
    (dcuts n x R ra t).Region ((dmBelow n).Outcome 0 x R ra t) (.const c l c' l') := by
  obtain ⟨O, hO⟩ : ∃ O, O = (dmBelow n).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hAt, ⟨hg, hlp⟩, hv, hvt⟩ := hpre
  have hAt0 := hAt
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩, hneed, hn, hmod, hft⟩ := hAt
  obtain ⟨A, hA, hne, hLA, hwA, h33, hlA, hc32, hl32⟩ := const_list hok hneed.2.2.2.1 hv
  obtain ⟨B, hB, -, hLB, hwB, h33', hlB, hc32', hl32'⟩ := const_list hok hneed.2.2.2.2.1 hvt
  have hua := u64At_pack ((hdrE hok hv).2.2.2.2 : u64At _ _ = pack c l) hc32 hl32
  have hub := u64At_pack ((hdrE hok hvt).2.2.2.2 : u64At _ _ = pack c' l') hc32' hl32'
  have hu1 := (live_facts2 hok hv).2.2.2.1
  have hu2 := (live_facts2 hok hvt).2.2.2.1
  have h4 : ∀ c l : Handle, 4 ≤ (Node.e (.const c l)).units := fun _ _ => by simp [Node.units, Node.small, Node.words]
  have hj3 : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := Nat.le_trans (Nat.add_le_add_left (h4 c l) _) hu1
  have hk3 : s.regs.rsi.toBitVec.toNat + 3 < x.img.us.length := Nat.le_trans (Nat.add_le_add_left (h4 c' l') _) hu2
  have hj2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := Nat.lt_of_succ_lt hj3
  have hk2 : s.regs.rsi.toBitVec.toNat + 2 < x.img.us.length := Nat.lt_of_succ_lt hk3
  have el : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = l := unit_val hua.2 hl32
  have el' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 3) 0#32)).toNat = l' := unit_val hub.2 hl32'
  have ec : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 c := hua.1
  have ec' : x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 c' := hub.1
  have hmdl : dmModel x s = (c == c' && lvlsMatch x.st x.L.ksL x.L.vsL A B) := dl_const hlp hv hvt hA hB
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  rw [← h14, ← h15]
  have hret : ∀ {st : MachineData}, st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false → Kraken.X64.SysV.SavedRegs t st →
      st.regs.r10 = t.regs.r10 → st.regs.r11 = t.regs.r11 → st.regs.rax.toBitVec.toNat = (dmModel x s).toNat → st.dmem ⊨ DCells x R ra t s → O ⟨st, ra⟩ := by
    intro st a b c e f g i
    rw [hO]
    exact dm_ret a b c Kept.intro e f (by rw [hmod]; exact g) (dm_mem_ret hsp h14 h15 i)
  have e2 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat + 2 = l + 2 := by rw [el]
  have hb1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat + 3 < x.img.us.length := by rw [el]; exact hlA
  have hb2 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rsi.toBitVec.toNat + 3) 0#32)).toNat + 3 < x.img.us.length := by rw [el']; exact hlB
  have F := fun (_ : Unit) => (⟨hwA, hwB, ec, ec'⟩ : _ ∧ _ ∧ _ ∧ _)
  clear hu1 hu2 hlim hal hsa hrA hrS hLs hLa hstk hneed hwA hwB ec ec' hua hub
  xstep 3
  xstep 1
  ·
    have hcc : (c == c') = false := by
      have h := ‹(x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 == x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = false›
      rw [(F ()).2.2.1, (F ()).2.2.2] at h
      rw [beq_eq_false_iff_ne] at h ⊢
      exact fun e => h (by rw [e])
    xrun hk
    xend
    exact hret (by rw [hsp]) hdf hsv h10 h11 (by rw [hmdl, hcc]; rfl) hm
  ·
    have hcc : c = c' := by
      have h := ‹x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32 = x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32›
      rw [(F ()).2.2.1, (F ()).2.2.2] at h
      have h := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32, Nat.mod_eq_of_lt hc32'] at h
      exact h.symm
    subst hcc
    rw [beq_self_eq_true, Bool.true_and] at hmdl
    xstep 4
    rw [el, el', (F ()).1, (F ()).2.1]
    xstep 1
    ·
      have h := ‹(BitVec.ofNat 64 A.length == BitVec.ofNat 64 B.length) = false›
      have hln : A.length ≠ B.length := fun e => (beq_eq_false_iff_ne.1 h) (by rw [e])
      have hf : lvlsMatch x.st x.L.ksL x.L.vsL A B = false := by
        cases h' : lvlsMatch x.st x.L.ksL x.L.vsL A B
        · rfl
        · exact absurd (lvlsMatch_len A B h') hln
      clear h
      xrun hk
      xend
      exact hret (by rw [hsp]) hdf hsv h10 h11 (by rw [hmdl, hf]; rfl) hm
    ·
      have h := congrArg BitVec.toNat ‹BitVec.ofNat 64 A.length = BitVec.ofNat 64 B.length›
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h33 (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans h33' (by decide))] at h
      obtain ⟨u, A, rfl⟩ : ∃ u A', A = u :: A' := by
        cases A with
        | nil => exact absurd rfl (hne hlp)
        | cons u A => exact ⟨u, A, rfl⟩
      obtain ⟨v, B, rfl⟩ : ∃ v B', B = v :: B' := by
        cases B with
        | nil => simp at h
        | cons v B => exact ⟨v, B, rfl⟩
      have a1 := addr_unit (B := s.regs.r15.toBitVec) el (la := l + 4) rfl hlA hcap
      have a2 := addr_unit (B := s.regs.r15.toBitVec) el' (la := l' + 4) rfl hlB hcap
      have h9 : (BitVec.ofNat 64 (u :: A).length).toNat = (u :: A).length := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans h33 (by decide))
      have Z := fun (_ : Unit) => (⟨a1, a2⟩ : _ ∧ _)
      clear a1 a2
      xrun hk
      xcut (.lvl u v A B)
      · refine ⟨⟨DFr.same hAt0.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hg, h, h33, h9, l + 4, l' + 4, ?_, ?_, hLA, hLB⟩, hmod.trans hmdl⟩
        · exact (Z ()).1
        · exact (Z ()).2
      · exact dm_mem h14 h15 hm
      · show (A.length + 1) * 2 ^ 40 < (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 9
        simp only [List.length_cons] at h33
        omega

end ConLecheX86.F2.Prove.F7.DomMatchLv
