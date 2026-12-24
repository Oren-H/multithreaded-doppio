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
/-- The region `root` on IND, the next member (RTJ 0), with room on the walk stack. -/
theorem x15b_root_C1K {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG)
    (hsel : im.fw.getD 24 0 = 2 ∧ im.fw.getD 27 0 = 0)
    (hR1 : 1 ≤ R0Of x g - (dsCur x og w).length) :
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
  ·
    have n1 : im.fw.getD 24 0#64 ≠ 1#64 := by rw [show im.fw.getD 24 0#64 = 2#64 from h24]; decide
    have e25 : im.fw.getD 25 0#64 = x.d.bb + BitVec.ofNat 64 (8 * q) := h25
    have E0 := fun (_ : Unit) => (⟨hR1, hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik,
        htgk, h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hbl, htb, hb32, hc58, hdsz, hR0, hsklen,
        hroom, hzero, hcall, e17', e22', hq, h25, h29, h26, hrest, e25⟩ :
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hR1 hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx
      hrbp hcs hdl hnc hbl htb hb32 hc58 hdsz hR0 hsklen hroom hzero hcall e17' e22' hq h25 h29 h26 hrest e25
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* im.fw)) (by xent) (fun F0 hF0 => ?_)
    xrun hk
    all_goals subst hF0
    all_goals refine match E0 () with
      | ⟨hR1, hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik,
                htgk, h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hbl, htb, hb32, hc58, hdsz,
                hR0, hsklen, hroom, hzero, hcall, e17', e22', hq, h25, h29, h26, hrest, e25⟩ => ?_
    ·
      rename_i hz
      have hml := x15b_mems_lenK hms
      have hm0 : ms = [] := by
        rcases hml with hml | hml
        · have := congrArg BitVec.toNat (h26.symm.trans hz)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          exact List.eq_nil_of_length_eq_zero (by simpa using this)
        · exact hml
      have hweq0 : WalkEq x w.k w.seen w.acc [] := by
        rw [hrest, hm0, List.flatMap_nil] at hweq; exact hweq
      xcut (.dfs g im { og with tg := og.tg.insert w.k (opI x og.o) } (dsCur x og w))
      · exact x15b_dfs_preK ⟨hcom, hfix, hgeo, hlen⟩ hh2 hwk hws hweq0 rfl rfl
      · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
        xsep hm
      · exact x15b_dfs_measK hkM htgk
    · xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
    · rename_i hnz h4 _
      have hq4 : q + 4 ≤ x.d.top := by
        rw [show im.fw.getD 29 0#64 = BitVec.ofNat 64 (x.d.top - q) from h29] at h4
        simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h4
        omega
      have a0 : (x.d.bb + BitVec.ofNat 64 (8 * q) - x.d.bb).toNat = 8 * q := x15b_offK _ _ (by omega)
      have a16 : (x.d.bb + BitVec.ofNat 64 (8 * q) + 16#64 - x.d.bb).toNat = 8 * q + 16 :=
        x15b_off2K _ _ _ (by omega)
      have a20 : (x.d.bb + BitVec.ofNat 64 (8 * q) + 20#64 - x.d.bb).toNat = 8 * q + 20 :=
        x15b_off2K _ _ _ (by omega)
      have a0' : (BitVec.ofNat 64 (8 * q)).toNat = 8 * q := by rw [BitVec.toNat_ofNat]; omega
      have a16' : (BitVec.ofNat 64 (8 * q) + 16#64).toNat = 8 * (q + 2) := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have a20' : (BitVec.ofNat 64 (8 * q) + 20#64).toNat = 8 * (q + 2) + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have e29' : im.fw.getD 29 0#64 = BitVec.ofNat 64 (x.d.top - q) := h29
      rw [e25]
      obtain ⟨a13, w13⟩ := x15b_stk_storeK hgeo hHw (by omega) hr13
      rcases ms with _ | ⟨mb, ms''⟩
      · exfalso
        have e0 : im.fw.getD 26 0#64 = 0#64 := h26
        rw [e0] at hnz
        exact absurd hnz (by decide)
      have hml : (mb :: ms'').length + q ≤ x.d.bw.length := by
        rcases x15b_mems_lenK hms with h | h
        · exact h
        · exact absurd h (List.cons_ne_nil _ _)
      have e26' : im.fw.getD 26 0#64 = BitVec.ofNat 64 (mb :: ms'').length := h26
      have hmA := hms.1
      have hmB := hms.2
      have E1 := fun (_ : Unit) => (⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
          h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hc58, hdsz, hroom, hzero, hcall, e17', e22',
          h24, hq, h25, h29, h27, n1, e25, hnz, h4, e29', h26, hrest, hml, e26'⟩ :
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx hrbp
        hcs hdl hnc hc58 hdsz hroom hzero hcall e17' e22' h24 hq h25 h29 h27 n1 e25 hnz h4 e29' h26 hrest hml e26'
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
                  e17', e22', h24, hq, h25, h29, h27, n1, e25, hnz, h4, e29', h26, hrest, hml, e26'⟩ => ?_
      all_goals first
        | (xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm))
        | skip
      ·
        have hk3 : (BitVec.setWidth 8 (x.d.bw.getD ((BitVec.ofNat 64 (8 * q)).toNat / 8) 0#64) == 3#8) = false := by
          assumption
        obtain ⟨hrc, hcw⟩ := x15b_nrK hmA (x15b_k8fK a0' hk3)
        have hr : w.rest = mb.cv.type :: ms''.flatMap rootsCI := by
          rw [hrest, List.flatMap_cons, hrc]; rfl
        xcut (.wl g { im with
            fw := (((((im.fw.set 28 0#64).set 29 (im.fw.getD 29 0#64 - 4#64)).set 25
              (x.d.bb + BitVec.ofNat 64 (8 * q) + 32#64)).set 26 (im.fw.getD 26 0#64 - 1#64)).set 17
              (im.fw.getD 17 0#64 - 1#64)).set 22 (im.fw.getD 22 0#64 + 1#64),
            sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 mb.cv.type) } og
          { w with ws := [mb.cv.type], rest := ms''.flatMap rootsCI })
        · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
            (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
            (by omega) (x15b_v32K hok hweq hr)
            (x15b_rs_nextK (q' := q + 4) (ms' := ms'') (by omega)
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> exact h24)
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> exact x15b_addN'K _ _ _ _ (by omega) (by omega))
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> (rw [e29']; exact x15b_subN'K _ _ _ (by omega) (by omega) (by omega)))
              (x15b_mems_shiftK hmB (by rw [hcw]))
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> (rw [e26']; exact x15b_pred64'K _ _ (by simp) (by simp at hml ⊢; omega) (by simp)))
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> exact h27))
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> rw [e22', x15b_inc0K])
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
            rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
            rfl rfl
        · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
          simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
            true_and, and_true, ↓reduceIte] at hm
          rw [x15b_set_congrK im.sk (i' := R0Of x g - 1) (v' := BitVec.ofNat 32 mb.cv.type) ?skI1 ?skV1] at hm
          case skI1 => rw [a13]; omega
          case skV1 => rw [x15b_rdlo32K a16']; exact x15b_mem_typeK hmA
          xsep hm
        · exact x15b_wl_measK _ _ hws hr
      ·
        have hk3 : BitVec.setWidth 8 (x.d.bw.getD ((BitVec.ofNat 64 (8 * q)).toNat / 8) 0#64) = 3#8 := by
          assumption
        obtain ⟨cv, mj, pr, isK, rules, rfl⟩ := (x15b_kindK hmA).1 ((x15b_k8K a0').1 hk3)
        have hN := x15b_rdhiK a20' hmA.2.2.1
        have hnl : rules.length < 2 ^ 32 := by
          have h1 := hmA.2.2.1
          have h2 := (x.d.bw.getD (q + 2) 0#64).isLt
          rw [← h1]
          exact Nat.div_lt_of_lt_mul (by omega)
        have hnz' : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD ((BitVec.ofNat 64 (8 * q) + 20#64).toNat / 8) 0#64 >>> (8 * ((BitVec.ofNat 64 (8 * q) + 20#64).toNat % 8)))) ==
            0#64) = false := by assumption
        have hrb : (im.fw.getD 29 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD
            ((BitVec.ofNat 64 (8 * q) + 20#64).toNat / 8) 0#64 >>>
            (8 * ((BitVec.ofNat 64 (8 * q) + 20#64).toNat % 8)))) * 2#64 + 4#64) = false := by
          assumption
        rw [hN] at hnz' hrb
        rw [e29'] at hrb
        have hroom : 4 + 2 * rules.length ≤ x.d.top - q := x15b_ult_roomK (by omega) hnl hrb
        have hn0 : 1 ≤ rules.length := by
          rcases Nat.eq_zero_or_pos rules.length with h | h
          · rw [h] at hnz'; exact absurd hnz' (by decide)
          · exact h
        have hr : w.rest = cv.type :: ((rules.drop (1 - 1)).map (·.rhs) ++ ms''.flatMap rootsCI) := by
          rw [hrest]; exact rfl
        xcut (.wl g { im with
            fw := (((im.fw.set 28 (BitVec.ofNat 64 rules.length)).set 27 1#64).set 17
              (im.fw.getD 17 0#64 - 1#64)).set 22 (im.fw.getD 22 0#64 + 1#64),
            sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 cv.type) } og
          { w with ws := [cv.type], rest := (rules.drop (1 - 1)).map (·.rhs) ++ ms''.flatMap rootsCI })
        · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
            (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
            (by omega) (x15b_v32K hok hweq hr)
            (x15b_rs_ruleK (j := 1) (by omega)
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> exact h24)
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> exact h25)
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> exact h29) hms
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> exact h26) (Nat.le_refl 1) hn0 (by omega)
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> rfl)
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
          rw [hN] at hm
          rw [x15b_set_congrK im.sk (i' := R0Of x g - 1) (v' := BitVec.ofNat 32 cv.type) ?skI2 ?skV2] at hm
          case skI2 => rw [a13]; omega
          case skV2 => rw [x15b_rdlo32K a16']; exact x15b_mem_typeK hmA
          xsep hm
        · exact x15b_wl_measK _ _ hws hr
      ·
        (try subst hv)
        have hk3 : BitVec.setWidth 8 (x.d.bw.getD ((BitVec.ofNat 64 (8 * q)).toNat / 8) 0#64) = 3#8 := by
          assumption
        obtain ⟨cv, mj, pr, isK, rules, rfl⟩ := (x15b_kindK hmA).1 ((x15b_k8K a0').1 hk3)
        have hN := x15b_rdhiK a20' hmA.2.2.1
        have hnl : rules.length < 2 ^ 32 := by
          have h1 := hmA.2.2.1
          have h2 := (x.d.bw.getD (q + 2) 0#64).isLt
          rw [← h1]
          exact Nat.div_lt_of_lt_mul (by omega)
        have hz' : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD ((BitVec.ofNat 64 (8 * q) + 20#64).toNat / 8) 0#64 >>> (8 * ((BitVec.ofNat 64 (8 * q) + 20#64).toNat % 8)))) =
            0#64 := by assumption
        have hrb : (im.fw.getD 29 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD
            ((BitVec.ofNat 64 (8 * q) + 20#64).toNat / 8) 0#64 >>>
            (8 * ((BitVec.ofNat 64 (8 * q) + 20#64).toNat % 8)))) * 2#64 + 4#64) = false := by
          assumption
        rw [hN] at hz' hrb
        rw [e29'] at hrb
        have hroom : 4 + 2 * rules.length ≤ x.d.top - q := x15b_ult_roomK (by omega) hnl hrb
        have hl0 : rules.length = 0 := by
          have := congrArg BitVec.toNat hz'
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          simpa using this
        have hr0 : rules = [] := List.eq_nil_of_length_eq_zero hl0
        have hr : w.rest = cv.type :: ms''.flatMap rootsCI := by
          rw [hrest, hr0]; exact rfl
        xcut (.wl g { im with
            fw := (((((im.fw.set 28 (BitVec.ofNat 64 rules.length)).set 29
              (im.fw.getD 29 0#64 - (BitVec.ofNat 64 rules.length * 2#64 + 4#64))).set 25
              (x.d.bb + BitVec.ofNat 64 (8 * q) + (BitVec.ofNat 64 rules.length * 2#64 + 4#64) * 8#64)).set 26
              (im.fw.getD 26 0#64 - 1#64)).set 17 (im.fw.getD 17 0#64 - 1#64)).set 22 (im.fw.getD 22 0#64 + 1#64),
            sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 cv.type) } og
          { w with ws := [cv.type], rest := ms''.flatMap rootsCI })
        · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
            (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
            (by omega) (x15b_v32K hok hweq hr)
            (x15b_rs_nextK (q' := q + 4 + 2 * rules.length) (ms' := ms'') (by omega)
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> exact h24)
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> exact x15b_advK _ _ _ (by omega))
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> (rw [e29']; exact x15b_sub_roomK _ _ _ (by omega) (by omega)))
              (x15b_mems_shiftK hmB (by simp only [ciWords]; omega))
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> (rw [e26']; exact x15b_pred64'K _ _ (by simp) (by simp at hml ⊢; omega) (by simp)))
              (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                  true_and, and_true, ↓reduceIte] <;> exact h27))
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> rw [e22', x15b_inc0K])
            (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
            rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
            rfl rfl
        · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
          simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
            true_and, and_true, ↓reduceIte] at hm
          rw [hN] at hm
          rw [x15b_set_congrK im.sk (i' := R0Of x g - 1) (v' := BitVec.ofNat 32 cv.type) ?skI3 ?skV3] at hm
          case skI3 => rw [a13]; omega
          case skV3 => rw [x15b_rdlo32K a16']; exact x15b_mem_typeK hmA
          xsep hm
        · exact x15b_wl_measK _ _ hws hr
  · exfalso
    have z : im.fw.getD 27 0#64 = 0#64 := hsel.2
    have e : im.fw.getD 27 0#64 = BitVec.ofNat 64 j := h27
    rw [e] at z
    have := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega

end ConLecheX86.F2.Prove.F10.HoistC16
