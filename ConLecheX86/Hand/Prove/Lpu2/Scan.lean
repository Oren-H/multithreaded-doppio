import ConLecheX86.Hand.Prove.Lpu2.Out

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Hand.Prove.Lpu (RCells)

namespace ConLecheX86.Hand.Prove.Lpu2

open ConLecheX86.Hand.Prove.Lpu2.Code

/-- The word `1 << j` that `movl $1, ..; shlq %cl, ..` makes with `rcx = j < 63`. -/
private theorem bit_toNat (r : BitVec 64) (hr : r.toNat < 63) :
    (1#64 <<< ((BitVec.extractLsb' 0 8 r).toNat &&& 63)).toNat = 2 ^ r.toNat := by
  have e1 : (BitVec.extractLsb' 0 8 r).toNat = r.toNat := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    lia
  have e2 : r.toNat &&& 63 = r.toNat := by
    rw [show (63 : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    lia
  have hp : 2 ^ r.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by lia)
  rw [e1, e2, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show 1 % 2 ^ 64 = 1 by decide, Nat.one_mul, Nat.mod_eq_of_lt hp]

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **The region of `lpu2_go__scan`** (with `lpu2_go__b1`, `lpu2_go__d2`, `lpu2_go__pc2` and `lpu2_go__keep`). -/
theorem r_scan {k : Nat} (hk : XInfixAt codeGo k) (x : U2Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (nm j : Nat) :
    (u2cuts x R ra t).Region (lpu2C.Outcome 0 x R ra t) (.scan nm j) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hnm, hr11, hdx, hr8, hcx, hjD, hall⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, -, hlp, hspec, hinvU, hdict, hwsl, hinv2, hdict2, hws2l, hlo, hRb⟩,
    ⟨hrB, hrL, hrR, hrT, hwD2, hwS, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hsaved.1]; exact hbx
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have hDl : x.D.length ≤ 63 := hinvU.length_le
  have hD2l : x.D2.length ≤ 63 := hinv2.length_le
  have hdwl : x.dw.length = 64 := hdict.1
  have hcxN : s.regs.rcx.toBitVec.toNat = j := by rw [hcx, BitVec.toNat_ofNat]; lia
  have hr8N : s.regs.r8.toBitVec.toNat = x.D.length := by rw [hr8, BitVec.toNat_ofNat]; lia
  have hdx32 : BitVec.setWidth 32 s.regs.rdx.toBitVec = BitVec.ofNat 32 nm := by
    rw [hdx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hU : x.U x.h = some [nm] := by rw [hspec.step hv trivial hlp]; rfl
  have hnode : x.st.nodes[s.regs.rdi.toBitVec.toNat]? ≠ none := by
    rw [hdis]
    intro hn
    simp [Store.node?, hn] at hv
  have hWC : WrOK (s.regs.rbx.toBitVec + 768#64) 4 := by
    rw [hbxs]; refine hwD2.within ?_
    have e : x.R + 768#64 - (x.R + d2Off) = 256#64 := by
      first | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | (unfold d2Off; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | (simp only [d2Off]; bv_omega)
    rw [e]; decide
  have hRC : RdOK (s.regs.rbx.toBitVec + 768#64) 4 := RdOK.of_wr hWC
  generalize hhh : t.regs.rdi.toBitVec = hh at hr11
  have hu := sslot_words hh
  have hsl := sslot_lt hh
  have hk1 : s.regs.rbx.toBitVec + s.regs.r11.toBitVec * 8#64 + sOff =
      (x.R + sOff) + BitVec.ofNat 64 (32 * sslot hh) := by
    rw [hr11, hbxs]; exact sslot_key x.R hh
  have hk2 : s.regs.rbx.toBitVec + s.regs.r11.toBitVec * 8#64 + sOff8 =
      (x.R + sOff) + BitVec.ofNat 64 (32 * sslot hh) + 8#64 := by
    rw [hr11, hbxs]; exact sslot_m1 x.R hh
  have hk3 : s.regs.rbx.toBitVec + s.regs.r11.toBitVec * 8#64 + sOff16 =
      (x.R + sOff) + BitVec.ofNat 64 (32 * sslot hh) + 8#64 + 8#64 := by
    rw [hr11, hbxs]; exact sslot_m2 x.R hh
  have hAw1 : WrOK (s.regs.rbx.toBitVec + s.regs.r11.toBitVec * 8#64 + sOff) 8 := by
    rw [hk1]; refine hwS.within ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia
  have hAw2 : WrOK (s.regs.rbx.toBitVec + s.regs.r11.toBitVec * 8#64 + sOff8) 8 := by
    rw [hk2]; refine hwS.within ?_
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hAw3 : WrOK (s.regs.rbx.toBitVec + s.regs.r11.toBitVec * 8#64 + sOff16) 8 := by
    rw [hk3]; refine hwS.within ?_
    rw [BitVec.add_assoc, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hJ32 : (32 * sslot hh) % 32 = 0 := by lia
  have hJl : 32 * sslot hh / 8 + 2 < x.ws2.length := by rw [hws2l]; lia
  have hJ8 : 32 * sslot hh / 8 = 4 * sslot hh := by lia
  have hEq : Mem0 x R ra t = Mem0 x R ra t := rfl
  conv at hEq =>
    rhs
    simp only [Mem0, U2Cells, RCells, R2Cells]
    rw [slot_split3 (x.R + sOff) x.ws2 hJ32 hJl, ← hk3, ← hk2, ← hk1, ← h14s, ← h15s, ← hbxs, ← hsp,
      memRegion_zero, emp_sepConj]
  rw [hEq]
  rw [← h14s] at hrL
  rw [← h15s] at hrB
  rw [← hbxs] at hrR
  xrun hk
  all_goals try (
    have hlt : j < x.D.length := by
      have h1 := (show (s.regs.rcx.toBitVec == s.regs.r8.toBitVec) = false by with_reducible assumption)
      have h2 : s.regs.rcx.toBitVec ≠ s.regs.r8.toBitVec := by simpa using h1
      have h3 : s.regs.rcx.toBitVec.toNat ≠ s.regs.r8.toBitVec.toNat := fun e => h2 (BitVec.eq_of_toNat_eq e)
      lia
    have hne : x.D[j] ≠ nm := by
      have h1 := (show (x.dw.getD s.regs.rcx.toBitVec.toNat 0#32 == BitVec.setWidth 32 s.regs.rdx.toBitVec) = false by with_reducible assumption)
      have h2 : x.dw.getD j 0#32 ≠ BitVec.ofNat 32 nm := by
        rw [← hcxN, ← hdx32]; simpa using h1
      intro he
      apply h2
      apply BitVec.eq_of_toNat_eq
      rw [hdict.get hlt, he, BitVec.toNat_ofNat]
      lia
    xcut (.scan nm (j + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hnm, ?_, hdx, hr8, ?_, by lia, ?_⟩
      · rw [← hhh] at hr11; exact hr11
      · rw [hcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · intro i hi hi'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact hall i h hi'
        · subst h; exact hne
    · rw [hEq]; xsep hm
    · lia
    done)
  all_goals try (
    exfalso
    have h : (63#32).ult (BitVec.ofNat 32 x.D2.length) = true := by assumption
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
    lia)
  all_goals try (
    have hjE : j = x.D.length := by
      have := congrArg BitVec.toNat (show s.regs.rcx.toBitVec = s.regs.r8.toBitVec by with_reducible assumption)
      lia
    xcut (.scan2 nm 0)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hnm, ?_, hdx, ?_, by trivial, Nat.zero_le _,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · rw [← hhh] at hr11; exact hr11
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        lia
    · rw [hEq]; xsep hm
    · lia
    done)
  all_goals (
    have hlt : j < x.D.length := by
      have h1 := (show (s.regs.rcx.toBitVec == s.regs.r8.toBitVec) = false by with_reducible assumption)
      have h2 : s.regs.rcx.toBitVec ≠ s.regs.r8.toBitVec := by simpa using h1
      have h3 : s.regs.rcx.toBitVec.toNat ≠ s.regs.r8.toBitVec.toNat := fun e => h2 (BitVec.eq_of_toNat_eq e)
      lia
    have heq : x.D[j] = nm := by
      have h1 := (show x.dw.getD s.regs.rcx.toBitVec.toNat 0#32 = BitVec.setWidth 32 s.regs.rdx.toBitVec by with_reducible assumption)
      rw [hcxN, hdx32] at h1
      rw [← hdict.get hlt, h1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hnm
    xrun hk
    xend
    generalize hW : (1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63)) = W at hm ⊢
    have hWn : W.toNat = 2 ^ j := by rw [← hW, bit_toNat _ (by lia), hcxN]
    have hcl : Claim2 x.D x.D2 (x.U x.h) W 0#64 := by
      rw [hU]; exact Claim2.single1 hinvU.nodup hlt heq hWn
    refine u2_ret0 (D2 := x.D2) (dw2 := x.dw2)
      (ws2 := ((x.ws2.set (4 * sslot hh) s.regs.rdi.toBitVec).set (4 * sslot hh + 1) W).set (4 * sslot hh + 2) 0#64)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨List.prefix_refl _, hdict2, by simp only [List.length_set]; exact hws2l,
        hinv2.write (sslot hh) hnode (by rw [hdis]; exact hcl), hcl⟩ ?_
    simp only [U2Cells, RCells, R2Cells]
    rw [← hJ8, ← slot_join3 (x.R + sOff) x.ws2 hJ32 hJl, ← hk3, ← hk2, ← hk1, ← h14s, ← h15s, ← hbxs, ← hsp,
      memRegion_zero]
    xsep hm)

set_option maxHeartbeats 1000000 in
/-- **The region of `lpu2_go__scan2`** (with `lpu2_go__new2`, `lpu2_go__b2`, `lpu2_go__keep` and
`lpu2_go__other2`). -/
theorem r_scan2 {k : Nat} (hk : XInfixAt codeGo k) (x : U2Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (nm j : Nat) :
    (u2cuts x R ra t).Region (lpu2C.Outcome 0 x R ra t) (.scan2 nm j) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hnm, hr11, hdx, hr8, hcx, hjD, hall⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, -, hlp, hspec, hinvU, hdict, hwsl, hinv2, hdict2, hws2l, hlo, hRb⟩,
    ⟨hrB, hrL, hrR, hrT, hwD2, hwS, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hsaved.1]; exact hbx
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have hD2l : x.D2.length ≤ 63 := hinv2.length_le
  have hdw2l : x.dw2.length = 64 := hdict2.1
  have hj64 : j < x.dw2.length := by rw [hdw2l]; lia
  have hcxN : s.regs.rcx.toBitVec.toNat = j := by rw [hcx, BitVec.toNat_ofNat]; lia
  have hr8N : s.regs.r8.toBitVec.toNat = x.D2.length := by rw [hr8, BitVec.toNat_ofNat]; lia
  have hdx32 : BitVec.setWidth 32 s.regs.rdx.toBitVec = BitVec.ofNat 32 nm := by
    rw [hdx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hU : x.U x.h = some [nm] := by rw [hspec.step hv trivial hlp]; rfl
  have hnode : x.st.nodes[s.regs.rdi.toBitVec.toNat]? ≠ none := by
    rw [hdis]
    intro hn
    simp [Store.node?, hn] at hv
  have hA : s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64 + 512#64 =
      x.R + d2Off + BitVec.ofNat 64 (4 * j) := by
    rw [hbxs, hcx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, d2Off]
    omega
  have hA4 : s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64 + 512#64 + 4#64 =
      s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64 + 516#64 := by
    first | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | (rw [BitVec.add_assoc]; rfl)
  have hWA : WrOK (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64 + 512#64) 4 := by
    rw [hA]; refine hwD2.within ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia
  have hRA : RdOK (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64 + 512#64) 4 := RdOK.of_wr hWA
  have hWC : WrOK (s.regs.rbx.toBitVec + 768#64) 4 := by
    rw [hbxs]; refine hwD2.within ?_
    have e : x.R + 768#64 - (x.R + d2Off) = 256#64 := by
      first | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | (unfold d2Off; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | (simp only [d2Off]; bv_omega)
    rw [e]; decide
  have hRC : RdOK (s.regs.rbx.toBitVec + 768#64) 4 := RdOK.of_wr hWC
  generalize hhh : t.regs.rdi.toBitVec = hh at hr11
  have hu := sslot_words hh
  have hsl := sslot_lt hh
  have hk1 : s.regs.rbx.toBitVec + s.regs.r11.toBitVec * 8#64 + sOff =
      (x.R + sOff) + BitVec.ofNat 64 (32 * sslot hh) := by
    rw [hr11, hbxs]; exact sslot_key x.R hh
  have hk2 : s.regs.rbx.toBitVec + s.regs.r11.toBitVec * 8#64 + sOff8 =
      (x.R + sOff) + BitVec.ofNat 64 (32 * sslot hh) + 8#64 := by
    rw [hr11, hbxs]; exact sslot_m1 x.R hh
  have hk3 : s.regs.rbx.toBitVec + s.regs.r11.toBitVec * 8#64 + sOff16 =
      (x.R + sOff) + BitVec.ofNat 64 (32 * sslot hh) + 8#64 + 8#64 := by
    rw [hr11, hbxs]; exact sslot_m2 x.R hh
  have hAw1 : WrOK (s.regs.rbx.toBitVec + s.regs.r11.toBitVec * 8#64 + sOff) 8 := by
    rw [hk1]; refine hwS.within ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia
  have hAw2 : WrOK (s.regs.rbx.toBitVec + s.regs.r11.toBitVec * 8#64 + sOff8) 8 := by
    rw [hk2]; refine hwS.within ?_
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hAw3 : WrOK (s.regs.rbx.toBitVec + s.regs.r11.toBitVec * 8#64 + sOff16) 8 := by
    rw [hk3]; refine hwS.within ?_
    rw [BitVec.add_assoc, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hJ32 : (32 * sslot hh) % 32 = 0 := by lia
  have hJl : 32 * sslot hh / 8 + 2 < x.ws2.length := by rw [hws2l]; lia
  have hJ8 : 32 * sslot hh / 8 = 4 * sslot hh := by lia
  have hEq : Mem0 x R ra t = Mem0 x R ra t := rfl
  conv at hEq =>
    rhs
    simp only [Mem0, U2Cells, RCells, R2Cells]
    rw [WordList.words32_cell (x.R + d2Off) x.dw2 j hj64, ← hA, hA4, slot_split3 (x.R + sOff) x.ws2 hJ32 hJl, ← hk3,
      ← hk2, ← hk1, ← h14s, ← h15s, ← hbxs, ← hsp, memRegion_zero, emp_sepConj]
  rw [hEq]
  rw [← h14s] at hrL
  rw [← h15s] at hrB
  rw [← hbxs] at hrR
  xrun hk
  all_goals try (
    have hlt : j < x.D2.length := by
      have h1 := (show (s.regs.rcx.toBitVec == s.regs.r8.toBitVec) = false by with_reducible assumption)
      have h2 : s.regs.rcx.toBitVec ≠ s.regs.r8.toBitVec := by simpa using h1
      have h3 : s.regs.rcx.toBitVec.toNat ≠ s.regs.r8.toBitVec.toNat := fun e => h2 (BitVec.eq_of_toNat_eq e)
      lia
    have hne : x.D2[j] ≠ nm := by
      have h1 := (show (x.dw2.getD j 0#32 == BitVec.setWidth 32 s.regs.rdx.toBitVec) = false by with_reducible assumption)
      have h2 : x.dw2.getD j 0#32 ≠ BitVec.ofNat 32 nm := by
        rw [← hdx32]; simpa using h1
      intro he
      apply h2
      apply BitVec.eq_of_toNat_eq
      rw [hdict2.get hlt, he, BitVec.toNat_ofNat]
      lia
    xcut (.scan2 nm (j + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hnm, ?_, hdx, hr8, ?_, by lia, ?_⟩
      · rw [← hhh] at hr11; exact hr11
      · rw [hcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · intro i hi hi'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact hall i h hi'
        · subst h; exact hne
    · rw [hEq]; xsep hm
    · lia
    done)
  all_goals try (
    xend
    refine u2_ret0 (D2 := x.D2) (dw2 := x.dw2) (ws2 := x.ws2)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨List.prefix_refl _, hdict2, hws2l, hinv2, Claim2.of_msb
        (by first | rfl | exact (show (9223372036854775808#64 : BitVec 64).getMsbD 0 = true by decide))⟩ ?_
    show m ⊨ Mem0 x R ra t
    rw [hEq]; xsep hm
    done)
  all_goals try (
    have hlt : j < x.D2.length := by
      have h1 := (show (s.regs.rcx.toBitVec == s.regs.r8.toBitVec) = false by with_reducible assumption)
      have h2 : s.regs.rcx.toBitVec ≠ s.regs.r8.toBitVec := by simpa using h1
      have h3 : s.regs.rcx.toBitVec.toNat ≠ s.regs.r8.toBitVec.toNat := fun e => h2 (BitVec.eq_of_toNat_eq e)
      lia
    have heq : x.D2[j] = nm := by
      have h1 := (show x.dw2.getD j 0#32 = BitVec.setWidth 32 s.regs.rdx.toBitVec by with_reducible assumption)
      rw [hdx32] at h1
      rw [← hdict2.get hlt, h1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hnm
    xrun hk
    xend
    generalize hW : (1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63)) = W at hm ⊢
    have hWn : W.toNat = 2 ^ j := by rw [← hW, bit_toNat _ (by lia), hcxN]
    have hcl : Claim2 x.D x.D2 (x.U x.h) 0#64 W := by
      rw [hU]; exact Claim2.single2 hinv2.nodup hlt heq hWn
    refine u2_ret0 (D2 := x.D2) (dw2 := x.dw2)
      (ws2 := ((x.ws2.set (4 * sslot hh) s.regs.rdi.toBitVec).set (4 * sslot hh + 1) 0#64).set (4 * sslot hh + 2) W)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨List.prefix_refl _, hdict2, by simp only [List.length_set]; exact hws2l,
        hinv2.write (sslot hh) hnode (by rw [hdis]; exact hcl), hcl⟩ ?_
    simp only [U2Cells, RCells, R2Cells]
    rw [WordList.words32_cell (x.R + d2Off) x.dw2 j hj64, ← hA, hA4, ← hJ8, ← slot_join3 (x.R + sOff) x.ws2 hJ32 hJl,
      ← hk3, ← hk2, ← hk1, ← h14s, ← h15s, ← hbxs, ← hsp, memRegion_zero]
    xsep hm
    done)
  all_goals (
    have hjE : j = x.D2.length := by
      have := congrArg BitVec.toNat (show s.regs.rcx.toBitVec = s.regs.r8.toBitVec by with_reducible assumption)
      lia
    subst hjE
    have hj63 : x.D2.length < 63 := by
      have h1 := (show (BitVec.setWidth 32 s.regs.rcx.toBitVec).ult 63#32 = true by with_reducible assumption)
      unfold BitVec.ult at h1
      simp only [decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
      lia
    have hn : nm ∉ x.D2 := fun hmem => by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
      exact hall i hi hi he
    have hinv2' := hinv2.add hn hj63
    have hcnt : BitVec.setWidth 32 (s.regs.rcx.toBitVec + 1#64) = BitVec.ofNat 32 (x.D2 ++ [nm]).length := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append,
        List.length_cons, List.length_nil, hcxN]
      lia
    have hlt' : x.D2.length < (x.D2 ++ [nm]).length := by simp
    have heq' : (x.D2 ++ [nm])[x.D2.length] = nm := by simp
    xrun hk
    xend
    generalize hW : (1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63)) = W at hm ⊢
    have hWn : W.toNat = 2 ^ x.D2.length := by rw [← hW, bit_toNat _ (by lia), hcxN]
    have hcl : Claim2 x.D (x.D2 ++ [nm]) (x.U x.h) 0#64 W := by
      rw [hU]; exact Claim2.single2 hinv2'.nodup hlt' heq' hWn
    rw [hcnt, hdx32] at hm
    refine u2_ret0 (D2 := x.D2 ++ [nm]) (dw2 := x.dw2.set x.D2.length (BitVec.ofNat 32 nm))
      (ws2 := ((x.ws2.set (4 * sslot hh) s.regs.rdi.toBitVec).set (4 * sslot hh + 1) 0#64).set (4 * sslot hh + 2) W)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨List.prefix_append _ _, hdict2.add hnm (by lia), by simp only [List.length_set]; exact hws2l,
        hinv2'.write (sslot hh) hnode (by rw [hdis]; exact hcl), hcl⟩ ?_
    simp only [U2Cells, RCells, R2Cells]
    rw [← WordList.words32_cell_set (x.R + d2Off) x.dw2 x.D2.length hj64 (BitVec.ofNat 32 nm), ← hA, hA4, ← hJ8,
      ← slot_join3 (x.R + sOff) x.ws2 hJ32 hJl, ← hk3, ← hk2, ← hk1, ← h14s, ← h15s, ← hbxs, ← hsp, memRegion_zero]
    xsep hm)

end ConLecheX86.Hand.Prove.Lpu2
