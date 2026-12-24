import ConLecheX86.F2.Prove.F10.HoistKRR15bAC16
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem x15b_root_C2K {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG)
    (hsel : im.fw.getD 24 0 = 2 ∧ im.fw.getD 27 0 ≠ 0) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.root g im og w) := by
  xenter hk
  obtain ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2, hwk, hws, hweq⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, hargs, hacc, hm6, hmn, hn28, ht30⟩ := id hcom
  have hfl79 : im.fw.length = 79 := hfix.1.1
  obtain ⟨hop, hgi, htg, hkM, hik, htgk, hds0, hdg, hstk, h21, h22, h17, hr12, hr13, hvis, h23, hvc, hrs,
    hrbx, hrbp, hcs⟩ := id hwk
  have hds := hargs.2.1
  have hdl := hds.dlen
  have hnc := hds.nle
  have hbl := hds.blen
  have htb := hds.tle
  have hb32 := hds.bcap32
  have hc58 := hds.cap58
  have hdsz := hds.size
  have hok := hargs.1
  have hDw : WrOK x.d.db (8 * x.d.dw.length) := hacc.2.1.2.1
  have hKw : WrOK x.d.bb (8 * x.d.bw.length) := hacc.2.1.2.2
  have hR0 := x15b_R0_leK x g
  have hsklen : im.sk.length = R0Of x g := hstk.len
  have hroom := hstk.room
  have hzero : (hiOf x).area = List.replicate (hxOf x) 0 := hargs.2.2.1.zero
  have hHw : WrOK (hiOf x).hb (hxOf x) := by
    have := hacc.2.2.2.1; rw [hzero, List.length_replicate] at this; exact this
  have hcall : (x.o.cells.getD w.k 0).toNat < x.all.size := hargs.2.2.2.2 w.k hkM
  rw [hws] at hr13 h22 h17 hroom
  simp only [List.length_nil, Nat.sub_zero, Nat.add_zero] at hr13 h22 h17 hroom
  have e17' : im.fw.getD 17 0#64 = BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length) := h17
  have e22' : im.fw.getD 22 0#64 = 0#64 := h22
  simp only [fr, bodyC, areaC, DeclCells, OrderCells]
  rcases hrs with ⟨h24, hrest⟩ | ⟨h24, hl2, j, hj, hrest, h25, h26, hu⟩ |
    ⟨h24, q, ms, hq, h25, h29, hms, h26, ⟨h27, hrest⟩ | ⟨j, cv, mj, pr, isK, rules, ms', hms', hj1, hjn, hroom',
      h27, h28, hrest⟩⟩
  · exact absurd (h24.symm.trans hsel.1) (by decide)
  · exact absurd (h24.symm.trans hsel.1) (by decide)
  · exact absurd h27 hsel.2
  ·
    have n1 : im.fw.getD 24 0#64 ≠ 1#64 := by rw [show im.fw.getD 24 0#64 = 2#64 from h24]; decide
    have hjl : j < 2 ^ 30 := by omega
    have e27 : im.fw.getD 27 0#64 = BitVec.ofNat 64 j := h27
    have n27 : im.fw.getD 27 0#64 ≠ 0#64 := by
      rw [e27]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    have e25 : im.fw.getD 25 0#64 = x.d.bb + BitVec.ofNat 64 (8 * q) := h25
    have ercx : (BitVec.ofNat 64 j - 1#64) <<< 4 = BitVec.ofNat 64 (16 * (j - 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
      omega
    have aR : (x.d.bb + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 (16 * (j - 1)) + 40#64 - x.d.bb).toNat =
        8 * q + 16 * (j - 1) + 40 := x15b_off5K _ _ _ _ (by omega)
    have E0 := fun (_ : Unit) => (⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
        h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hbl, htb, hb32, hc58, hdsz, hR0, hsklen, hroom,
        hzero, hcall, e17', e22', hq, h25, h29, h26, hms', hj1, hjn, hroom', h27, h28, hrest, hjl, e27, e25, ercx, aR⟩ :
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx hrbp
      hcs hdl hnc hbl htb hb32 hc58 hdsz hR0 hsklen hroom hzero hcall e17' e22' hq h25 h29 h26 hms' hj1 hjn hroom' h27
      h28 hrest hjl e27 e25 ercx aR
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* im.fw)) (by xent) (fun F0 hF0 => ?_)
    xrun hk
    all_goals subst hF0
    all_goals refine match E0 () with
      | ⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
                h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hbl, htb, hb32, hc58, hdsz, hR0,
                hsklen, hroom, hzero, hcall, e17', e22', hq, h25, h29, h26, hms', hj1, hjn, hroom', h27, h28, hrest,
                hjl, e27, e25, ercx, aR⟩ => ?_
    rw [e25, e27, ercx]
    by_cases hR1 : 1 ≤ R0Of x g - (dsCur x og w).length
    · obtain ⟨a13, w13⟩ := x15b_stk_storeK hgeo hHw (by omega) hr13
      subst hms'
      have hmA := hms.1
      have hmB := hms.2
      have hi : j - 1 < rules.length := by omega
      have hml : ms'.length + 1 + q ≤ x.d.bw.length := by
        rcases x15b_mems_lenK hms with h | h
        · simpa using h
        · exact absurd h (List.cons_ne_nil _ _)
      have aR' : (x.d.bb + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 (16 * (j - 1)) + 40#64 - x.d.bb).toNat =
          8 * (q + 4 + 2 * (j - 1) + 1) := by rw [aR]; omega
      have e28' : im.fw.getD 28 0#64 = BitVec.ofNat 64 rules.length := h28
      have e29' : im.fw.getD 29 0#64 = BitVec.ofNat 64 (x.d.top - q) := h29
      have e26' : im.fw.getD 26 0#64 = BitVec.ofNat 64 (ms'.length + 1) := h26
      have E1 := fun (_ : Unit) => (⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
          h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hc58, hdsz, hroom, hzero, hcall, e17', e22',
          h24, h25, h29, h27, h28, hrest, n1, e27, n27, e25, ercx, h26, hml, e28', e29', e26'⟩ :
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx hrbp
        hcs hdl hnc hc58 hdsz hroom hzero hcall e17' e22' h24 h25 h29 h27 h28 hrest n1 e27 n27 e25 ercx h26 hml e28'
        e29' e26'
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_frame
        (A := (s.regs.rsp.toBitVec ↦₆₄* im.fw) ∗ (x.d.db ↦₆₄* x.d.dw) ∗ (x.d.bb ↦₆₄* x.d.bw) ∗
          (ConLecheX86.Prove.Store.pointsToWords32 (aS x g) im.sk))
        (by xent) (fun F0 hF0 => ?_)
      xrun hk
      all_goals subst hF0
      all_goals refine match E1 () with
        | ⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
                  h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hc58, hdsz, hroom, hzero, hcall,
                  e17', e22', h24, h25, h29, h27, h28, hrest, n1, e27, n27, e25, ercx, h26, hml, e28', e29', e26'⟩ => ?_
      all_goals first
        | (xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm))
        | skip
      ·
        have hjb : ((im.fw.set 27 (BitVec.ofNat 64 j + 1#64)).getD 28 0#64).ult (BitVec.ofNat 64 j + 1#64) = false := by
          assumption
        simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
          true_and, and_true, ↓reduceIte] at hjb
        rw [e28'] at hjb
        have hjn' : j + 1 ≤ rules.length := x15b_ult_jnK (by omega) (by omega) hjb
        have hr : w.rest = (rules[j - 1]'hi).rhs :: ((rules.drop (j + 1 - 1)).map (·.rhs) ++ ms'.flatMap rootsCI) := by
          rw [hrest, List.drop_eq_getElem_cons hi, show j - 1 + 1 = j + 1 - 1 by omega]
          try rfl
        xcut (.wl g { im with
            fw := ((im.fw.set 27 (BitVec.ofNat 64 j + 1#64)).set 17 (im.fw.getD 17 0#64 - 1#64)).set 22
              (im.fw.getD 22 0#64 + 1#64),
            sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 (rules[j - 1]'hi).rhs) } og
          { w with ws := [(rules[j - 1]'hi).rhs], rest := (rules.drop (j + 1 - 1)).map (·.rhs) ++ ms'.flatMap rootsCI })
        · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
            (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
            (by omega) (x15b_v32K hok hweq hr)
            (x15b_rs_ruleK (j := j + 1) (by omega)
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> exact h24)
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> exact h25)
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> exact h29) hms
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> exact h26) (by omega) hjn' hroom'
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> exact x15b_succ64K j (by omega))
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> exact h28))
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> rw [e22', x15b_inc0K])
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
            rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
            rfl rfl
        · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
          simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
            true_and, and_true, ↓reduceIte] at hm
          rw [x15b_set_congrK im.sk (i' := R0Of x g - 1) (v' := BitVec.ofNat 32 (rules[j - 1]'hi).rhs)
            ?skI4 ?skV4] at hm
          case skI4 => rw [a13]; omega
          case skV4 => rw [x15b_rdlo32K aR', x15b_rule_rhsK hi hmA.2.2.2.2.2]
          xsep hm
        · exact x15b_wl_measK _ _ hws hr
      ·
        have hjb : ((im.fw.set 27 (BitVec.ofNat 64 j + 1#64)).getD 28 0#64).ult (BitVec.ofNat 64 j + 1#64) = true := by
          assumption
        simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
          true_and, and_true, ↓reduceIte] at hjb
        rw [e28'] at hjb
        have hjt : rules.length < j + 1 := x15b_ult_jtK (by omega) (by omega) hjb
        have hr : w.rest = (rules[j - 1]'hi).rhs :: ms'.flatMap rootsCI := by
          rw [hrest, List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (show rules.length ≤ j - 1 + 1 by omega)]
          try rfl
        xcut (.wl g { im with
            fw := ((((((im.fw.set 27 (BitVec.ofNat 64 j + 1#64)).set 29
              (im.fw.getD 29 0#64 - (im.fw.getD 28 0#64 * 2#64 + 4#64))).set 25
              (x.d.bb + BitVec.ofNat 64 (8 * q) + (im.fw.getD 28 0#64 * 2#64 + 4#64) * 8#64)).set 26
              (im.fw.getD 26 0#64 - 1#64)).set 27 0#64).set 17 (im.fw.getD 17 0#64 - 1#64)).set 22
              (im.fw.getD 22 0#64 + 1#64),
            sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 (rules[j - 1]'hi).rhs) } og
          { w with ws := [(rules[j - 1]'hi).rhs], rest := ms'.flatMap rootsCI })
        · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
            (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
            (by omega) (x15b_v32K hok hweq hr)
            (x15b_rs_nextK (q' := q + 4 + 2 * rules.length) (ms' := ms') (by omega)
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> exact h24)
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> (rw [e28']; exact x15b_advK _ _ _ (by omega)))
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> (rw [e29', e28']; exact x15b_sub_roomK _ _ _ (by omega) (by omega)))
              (x15b_mems_shiftK hmB (by simp only [ciWords]; omega))
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> (rw [e26']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> rfl))
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> rw [e22', x15b_inc0K])
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
            rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
            rfl rfl
        · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
          simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
            true_and, and_true, ↓reduceIte] at hm
          rw [x15b_set_congrK im.sk (i' := R0Of x g - 1) (v' := BitVec.ofNat 32 (rules[j - 1]'hi).rhs)
            ?skI5 ?skV5] at hm
          case skI5 => rw [a13]; omega
          case skV5 => rw [x15b_rdlo32K aR', x15b_rule_rhsK hi hmA.2.2.2.2.2]
          xsep hm
        · exact x15b_wl_measK _ _ hws hr
    · have E2 := fun (_ : Unit) => (⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
          h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hc58, hdsz, hR0, hsklen, hroom, hzero, hcall,
          e17', e22', h24, h25, h29, h26, hms', h27, h28, hrest, n1, e27, n27, e25, ercx, hR1⟩ :
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx hrbp
        hcs hdl hnc hc58 hdsz hR0 hsklen hroom hzero hcall e17' e22' h24 h25 h29 h26 hms' h27 h28 hrest n1 e27 n27 e25
        ercx hR1
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_frame
        (A := (s.regs.rsp.toBitVec ↦₆₄* im.fw) ∗ (x.d.db ↦₆₄* x.d.dw) ∗ (x.d.bb ↦₆₄* x.d.bw) ∗
          (ConLecheX86.Prove.Store.pointsToWords32 (aS x g) im.sk))
        (by xent) (fun F0 hF0 => ?_)
      xrun hk
      all_goals subst hF0
      all_goals refine match E2 () with
        | ⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
                  h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hc58, hdsz, hR0, hsklen, hroom,
                  hzero, hcall, e17', e22', h24, h25, h29, h26, hms', h27, h28, hrest, n1, e27, n27, e25, ercx, hR1⟩ => ?_
      all_goals first
        | (xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm))
        |
          rename_i hne
          exfalso
          simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
            true_and, and_true, ↓reduceIte] at hne
          rw [e17', show R0Of x g - (dsCur x og w).length = 0 by omega] at hne
          exact absurd hne (by decide)

end ConLecheX86.F2.Prove.F10.HoistC16
