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
/-- The region `root` on QUOT and the flat roots (RTK 0 or 1). -/
theorem x15b_root_ABK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG)
    (hsel : im.fw.getD 24 0 ≠ 2) :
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
  ·
    have e24 : im.fw.getD 24 0#64 = 0#64 := h24
    have n1 : im.fw.getD 24 0#64 ≠ 1#64 := by rw [e24]; decide
    have n2 : im.fw.getD 24 0#64 ≠ 2#64 := by rw [e24]; decide
    have hweq0 : WalkEq x w.k w.seen w.acc [] := hrest ▸ hweq
    have E0 := fun (_ : Unit) => (⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
        h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hbl, htb, hb32, hc58, hdsz, hR0, hsklen, hroom,
        hzero, hcall, e17', e22', h24, hrest, hweq0⟩ :
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx hrbp
      hcs hdl hnc hbl htb hb32 hc58 hdsz hR0 hsklen hroom hzero hcall e17' e22' h24 hrest hweq0
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* im.fw)) (by xent) (fun F0 hF0 => ?_)
    xrun hk
    all_goals subst hF0
    all_goals refine match E0 () with
      | ⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
                h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hbl, htb, hb32, hc58, hdsz, hR0,
                hsklen, hroom, hzero, hcall, e17', e22', h24, hrest, hweq0⟩ => ?_
    xcut (.dfs g im { og with tg := og.tg.insert w.k (opI x og.o) } (dsCur x og w))
    · exact x15b_dfs_preK ⟨hcom, hfix, hgeo, hlen⟩ hh2 hwk hws hweq0 rfl rfl
    · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
      xsep hm
    · exact x15b_dfs_measK hkM htgk
  ·
    generalize hcdef : (x.o.cells.getD w.k 0).toNat = c at h25 hu hcall
    have hcc : c < x.d.cap := by omega
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · have e25 : im.fw.getD 25 0#64 = x.d.db + BitVec.ofNat 64 (32 * c + 16) := h25.trans (by congr 2; omega)
      have aD : (x.d.db + BitVec.ofNat 64 (32 * c + 16) - x.d.db).toNat = 32 * c + 16 := x15b_offK _ _ (by omega)
      have E1 := fun (_ : Unit) => (⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
          h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hbl, htb, hb32, hc58, hdsz, hR0, hsklen, hroom,
          hzero, e17', e22', hl2, hcdef, hcall, hcc, hj, hrest, h26, h25, e25, aD⟩ :
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx hrbp
        hcs hdl hnc hbl htb hb32 hc58 hdsz hR0 hsklen hroom hzero e17' e22' hl2 hcdef hcall hcc hj hrest h26 h25 e25 aD
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* im.fw)) (by xent) (fun F0 hF0 => ?_)
      xrun hk
      all_goals subst hF0
      all_goals refine match E1 () with
        | ⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
                  h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hbl, htb, hb32, hc58, hdsz, hR0,
                  hsklen, hroom, hzero, e17', e22', hl2, hcdef, hcall, hcc, hj, hrest, h26, h25, e25, aD⟩ => ?_
      ·
        rename_i hz
        have hlz : (rootsH (xsOf x)[w.k]!).length = 0 := by
          have := congrArg BitVec.toNat (h26.symm.trans hz)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          simpa using this
        have hweq0 : WalkEq x w.k w.seen w.acc [] := by
          rw [hrest, List.drop_zero, List.eq_nil_of_length_eq_zero hlz] at hweq; exact hweq
        xcut (.dfs g im { og with tg := og.tg.insert w.k (opI x og.o) } (dsCur x og w))
        · exact x15b_dfs_preK ⟨hcom, hfix, hgeo, hlen⟩ hh2 hwk hws hweq0 rfl rfl
        · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
          xsep hm
        · exact x15b_dfs_measK hkM htgk
      ·
        rename_i hnz
        rw [e25]
        have e26' : im.fw.getD 26 0#64 = BitVec.ofNat 64 ((rootsH (xsOf x)[w.k]!).length - 0) := h26
        have hL0 : 0 < (rootsH (xsOf x)[w.k]!).length := by
          rw [e26'] at hnz
          have := x15b_ne0K (by omega) hnz
          omega
        have hA0 : (BitVec.ofNat 64 (32 * c + 16)).toNat = 8 * (4 * c + 2) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hr : w.rest = (rootsH (xsOf x)[w.k]!).getD 0 0 :: (rootsH (xsOf x)[w.k]!).drop (0 + 1) :=
          hrest.trans (x15b_drop_consK _ 0 0 hL0)
        by_cases hR1 : 1 ≤ R0Of x g - (dsCur x og w).length
        · obtain ⟨a13, w13⟩ := x15b_stk_storeK hgeo hHw (by omega) hr13
          have E2 := fun (_ : Unit) => (⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik,
              htgk, h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hnc, hbl, htb, hb32, hdsz, hroom, hzero, e17',
              e22', h24, hl2, hcdef, hcall, hj, hrest, h26, h25, e25, hnz, e26', hL0, hA0, hr⟩ :
              _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
              _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
          clear hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx
            hrbp hcs hnc hbl htb hb32 hdsz hroom hzero e17' e22' h24 hl2 hcdef hcall hj hrest h26 h25 e25 hnz e26' hL0
            hA0 hr
          xnorm
          refine ConLecheX86.F2.Store.Given.wpS_frame
            (A := (s.regs.rsp.toBitVec ↦₆₄* im.fw) ∗ (x.d.db ↦₆₄* x.d.dw) ∗ (x.d.bb ↦₆₄* x.d.bw) ∗
              (ConLecheX86.Prove.Store.pointsToWords32 (aS x g) im.sk))
            (by xent) (fun F0 hF0 => ?_)
          xrun hk
          all_goals subst hF0
          all_goals refine match E2 () with
            | ⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik,
                      htgk, h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hnc, hbl, htb, hb32, hdsz, hroom,
                      hzero, e17', e22', h24, hl2, hcdef, hcall, hj, hrest, h26, h25, e25, hnz, e26', hL0, hA0, hr⟩ => ?_
          · xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
          · xcut (.wl g { im with
                fw := (((im.fw.set 25 (x.d.db + BitVec.ofNat 64 (32 * c + 16) + 4#64)).set 26
                  (im.fw.getD 26 0#64 - 1#64)).set 17 (im.fw.getD 17 0#64 - 1#64)).set 22
                  (im.fw.getD 22 0#64 + 1#64),
                sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 ((rootsH (xsOf x)[w.k]!).getD 0 0)) } og
              { w with ws := [(rootsH (xsOf x)[w.k]!).getD 0 0], rest := (rootsH (xsOf x)[w.k]!).drop (0 + 1) })
            · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
                (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
                (by omega) (x15b_v32K hok hweq hr)
                (x15b_rs_flatK (j := 0) hl2 (by omega)
                (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                    true_and, and_true, ↓reduceIte] <;> exact h24)
                  (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                      true_and, and_true, ↓reduceIte] <;> (rw [hcdef]; exact x15b_addN'K _ _ _ _ (by omega) (by omega)))
                  (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                      true_and, and_true, ↓reduceIte] <;> (rw [e26']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
                  (by rw [hcdef]; exact hu))
                (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                    true_and, and_true, ↓reduceIte] <;> rw [e22', x15b_inc0K])
                (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                    true_and, and_true, ↓reduceIte] <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
                rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
                rfl rfl
            · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
              simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] at hm
              rw [x15b_set_congrK im.sk (i' := R0Of x g - 1)
                (v' := BitVec.ofNat 32 ((rootsH (xsOf x)[w.k]!).getD 0 0)) ?skI ?skV] at hm
              case skI => rw [a13]; omega
              case skV => rw [x15b_rdlo32K hA0]; exact x15b_lo_u32K (hu 0 hL0)
              xsep hm
            · exact x15b_wl_measK _ _ hws hr
        · have E3 := fun (_ : Unit) => (⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik,
              htgk, h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hnc, hbl, htb, hb32, hdsz, hR0, hsklen, hroom,
              hzero, e17', e22', h24, hl2, hcdef, hcall, hj, hrest, h26, h25, e25, hnz, e26', hL0, hA0, hr, hR1⟩ :
              _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
              _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
          clear hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx
            hrbp hcs hnc hbl htb hb32 hdsz hR0 hsklen hroom hzero e17' e22' h24 hl2 hcdef hcall hj hrest h26 h25 e25
            hnz e26' hL0 hA0 hr hR1
          xnorm
          refine ConLecheX86.F2.Store.Given.wpS_frame
            (A := (s.regs.rsp.toBitVec ↦₆₄* im.fw) ∗ (x.d.db ↦₆₄* x.d.dw) ∗ (x.d.bb ↦₆₄* x.d.bw) ∗
              (ConLecheX86.Prove.Store.pointsToWords32 (aS x g) im.sk))
            (by xent) (fun F0 hF0 => ?_)
          xrun hk
          all_goals subst hF0
          all_goals refine match E3 () with
            | ⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik,
                      htgk, h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hnc, hbl, htb, hb32, hdsz, hR0,
                      hsklen, hroom, hzero, e17', e22', h24, hl2, hcdef, hcall, hj, hrest, h26, h25, e25, hnz, e26',
                      hL0, hA0, hr, hR1⟩ => ?_
          all_goals first
            | (xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm))
            |
              rename_i hne
              exfalso
              simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] at hne
              rw [e17', show R0Of x g - (dsCur x og w).length = 0 by omega] at hne
              exact absurd hne (by decide)
    · have e25 : im.fw.getD 25 0#64 = x.d.db + BitVec.ofNat 64 (32 * c + 20) := h25.trans (by congr 2; omega)
      have aD : (x.d.db + BitVec.ofNat 64 (32 * c + 20) - x.d.db).toNat = 32 * c + 20 := x15b_offK _ _ (by omega)
      have E4 := fun (_ : Unit) => (⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
          h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hbl, htb, hb32, hc58, hdsz, hR0, hsklen, hroom,
          hzero, e17', e22', hl2, hcdef, hcall, hcc, hj, hrest, h26, h25, e25, aD⟩ :
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx hrbp
        hcs hdl hnc hbl htb hb32 hc58 hdsz hR0 hsklen hroom hzero e17' e22' hl2 hcdef hcall hcc hj hrest h26 h25 e25 aD
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* im.fw)) (by xent) (fun F0 hF0 => ?_)
      xrun hk
      all_goals subst hF0
      all_goals refine match E4 () with
        | ⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
                  h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hbl, htb, hb32, hc58, hdsz, hR0,
                  hsklen, hroom, hzero, e17', e22', hl2, hcdef, hcall, hcc, hj, hrest, h26, h25, e25, aD⟩ => ?_
      · rename_i hz
        have hlz : (rootsH (xsOf x)[w.k]!).length - 1 = 0 := by
          have := congrArg BitVec.toNat (h26.symm.trans hz)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          simpa using this
        have hweq0 : WalkEq x w.k w.seen w.acc [] := by
          rw [hrest, List.drop_eq_nil_of_le (by omega)] at hweq; exact hweq
        xcut (.dfs g im { og with tg := og.tg.insert w.k (opI x og.o) } (dsCur x og w))
        · exact x15b_dfs_preK ⟨hcom, hfix, hgeo, hlen⟩ hh2 hwk hws hweq0 rfl rfl
        · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
          xsep hm
        · exact x15b_dfs_measK hkM htgk
      ·
        rename_i hnz
        rw [e25]
        have e26' : im.fw.getD 26 0#64 = BitVec.ofNat 64 ((rootsH (xsOf x)[w.k]!).length - 1) := h26
        have hL1 : 1 < (rootsH (xsOf x)[w.k]!).length := by
          rw [e26'] at hnz
          have := x15b_ne0K (by omega) hnz
          omega
        have hA1 : (BitVec.ofNat 64 (32 * c + 20)).toNat = 8 * (4 * c + 2) + 4 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hr : w.rest = (rootsH (xsOf x)[w.k]!).getD 1 0 :: (rootsH (xsOf x)[w.k]!).drop (1 + 1) :=
          hrest.trans (x15b_drop_consK _ 0 1 hL1)
        by_cases hR1 : 1 ≤ R0Of x g - (dsCur x og w).length
        · obtain ⟨a13, w13⟩ := x15b_stk_storeK hgeo hHw (by omega) hr13
          have E5 := fun (_ : Unit) => (⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik,
              htgk, h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hnc, hbl, htb, hb32, hdsz, hroom, hzero, e17',
              e22', h24, hl2, hcdef, hcall, hj, hrest, h26, h25, e25, hnz, e26', hL1, hA1, hr⟩ :
              _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
              _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
          clear hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx
            hrbp hcs hnc hbl htb hb32 hdsz hroom hzero e17' e22' h24 hl2 hcdef hcall hj hrest h26 h25 e25 hnz e26' hL1
            hA1 hr
          xnorm
          refine ConLecheX86.F2.Store.Given.wpS_frame
            (A := (s.regs.rsp.toBitVec ↦₆₄* im.fw) ∗ (x.d.db ↦₆₄* x.d.dw) ∗ (x.d.bb ↦₆₄* x.d.bw) ∗
              (ConLecheX86.Prove.Store.pointsToWords32 (aS x g) im.sk))
            (by xent) (fun F0 hF0 => ?_)
          xrun hk
          all_goals subst hF0
          all_goals refine match E5 () with
            | ⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik,
                      htgk, h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hnc, hbl, htb, hb32, hdsz, hroom,
                      hzero, e17', e22', h24, hl2, hcdef, hcall, hj, hrest, h26, h25, e25, hnz, e26', hL1, hA1, hr⟩ => ?_
          · xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
          · xcut (.wl g { im with
                fw := (((im.fw.set 25 (x.d.db + BitVec.ofNat 64 (32 * c + 20) + 4#64)).set 26
                  (im.fw.getD 26 0#64 - 1#64)).set 17 (im.fw.getD 17 0#64 - 1#64)).set 22
                  (im.fw.getD 22 0#64 + 1#64),
                sk := im.sk.set (R0Of x g - 1) (BitVec.ofNat 32 ((rootsH (xsOf x)[w.k]!).getD 1 0)) } og
              { w with ws := [(rootsH (xsOf x)[w.k]!).getD 1 0], rest := (rootsH (xsOf x)[w.k]!).drop (1 + 1) })
            · exact x15b_wl_preK hcom hfix hgeo hlen hh2 hwk hws hweq hr
                (by repeat (first | exact x15b_Ag_reflK _ | refine x15b_Ag_setK ?_ _ (by omega)))
                (by omega) (x15b_v32K hok hweq hr)
                (x15b_rs_flatK (j := 1) hl2 (by omega)
                (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                    true_and, and_true, ↓reduceIte] <;> exact h24)
                  (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                      true_and, and_true, ↓reduceIte] <;> (rw [hcdef]; exact x15b_addN'K _ _ _ _ (by omega) (by omega)))
                  (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                      true_and, and_true, ↓reduceIte] <;> (rw [e26']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
                  (by rw [hcdef]; exact hu))
                (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                    true_and, and_true, ↓reduceIte] <;> rw [e22', x15b_inc0K])
                (by simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                    true_and, and_true, ↓reduceIte] <;> (rw [e17']; exact x15b_pred64'K _ _ (by omega) (by omega) (by omega)))
                rfl (by show s.regs.r13.toBitVec - 4#64 = _; rw [hr13]; exact x15b_sub4K _ _ (by omega) (by omega))
                rfl rfl
            · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
              simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] at hm
              rw [x15b_set_congrK im.sk (i' := R0Of x g - 1)
                (v' := BitVec.ofNat 32 ((rootsH (xsOf x)[w.k]!).getD 1 0)) ?skI ?skV] at hm
              case skI => rw [a13]; omega
              case skV => rw [x15b_rdhi32K hA1]; exact x15b_hi_u32K (hu 1 hL1)
              xsep hm
            · exact x15b_wl_measK _ _ hws hr
        · have E6 := fun (_ : Unit) => (⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik,
              htgk, h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hnc, hbl, htb, hb32, hdsz, hR0, hsklen, hroom,
              hzero, e17', e22', h24, hl2, hcdef, hcall, hj, hrest, h26, h25, e25, hnz, e26', hL1, hA1, hr, hR1⟩ :
              _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
              _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
          clear hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx
            hrbp hcs hnc hbl htb hb32 hdsz hR0 hsklen hroom hzero e17' e22' h24 hl2 hcdef hcall hj hrest h26 h25 e25
            hnz e26' hL1 hA1 hr hR1
          xnorm
          refine ConLecheX86.F2.Store.Given.wpS_frame
            (A := (s.regs.rsp.toBitVec ↦₆₄* im.fw) ∗ (x.d.db ↦₆₄* x.d.dw) ∗ (x.d.bb ↦₆₄* x.d.bw) ∗
              (ConLecheX86.Prove.Store.pointsToWords32 (aS x g) im.sk))
            (by xent) (fun F0 hF0 => ?_)
          xrun hk
          all_goals subst hF0
          all_goals refine match E6 () with
            | ⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik,
                      htgk, h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hnc, hbl, htb, hb32, hdsz, hR0,
                      hsklen, hroom, hzero, e17', e22', h24, hl2, hcdef, hcall, hj, hrest, h26, h25, e25, hnz, e26',
                      hL1, hA1, hr, hR1⟩ => ?_
          all_goals first
            | (xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm))
            |
              rename_i hne
              exfalso
              simp only [x15b_gsK, List.length_set, hfl79, Nat.reduceEqDiff, Nat.reduceLT, false_and, and_false,
                true_and, and_true, ↓reduceIte] at hne
              rw [e17', show R0Of x g - (dsCur x og w).length = 0 by omega] at hne
              exact absurd hne (by decide)
    · have z26 : im.fw.getD 26 0#64 = 0#64 := h26.trans (by congr 1; omega)
      have hweq0 : WalkEq x w.k w.seen w.acc [] := by
        rw [hrest, List.drop_eq_nil_of_le (by omega)] at hweq; exact hweq
      have E7 := fun (_ : Unit) => (⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
          h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hbl, htb, hb32, hc58, hdsz, hR0, hsklen, hroom,
          hzero, e17', e22', hl2, hcdef, hcall, hcc, hj, hrest, h26, h25, hweq0⟩ :
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hsel hws hweq hsp h14 h15 hdf hm6 hmn hn28 ht30 hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx hrbp
        hcs hdl hnc hbl htb hb32 hc58 hdsz hR0 hsklen hroom hzero e17' e22' hl2 hcdef hcall hcc hj hrest h26 h25 hweq0
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* im.fw)) (by xent) (fun F0 hF0 => ?_)
      xrun hk
      all_goals subst hF0
      all_goals refine match E7 () with
        | ⟨hsel, hws, hweq, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hgi, hkM, hik, htgk,
                  h21, h22, h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hdl, hnc, hbl, htb, hb32, hc58, hdsz, hR0,
                  hsklen, hroom, hzero, e17', e22', hl2, hcdef, hcall, hcc, hj, hrest, h26, h25, hweq0⟩ => ?_
      xcut (.dfs g im { og with tg := og.tg.insert w.k (opI x og.o) } (dsCur x og w))
      · exact x15b_dfs_preK ⟨hcom, hfix, hgeo, hlen⟩ hh2 hwk hws hweq0 rfl rfl
      · simp only [fr, bodyC, areaC, DeclCells, OrderCells]
        xsep hm
      · exact x15b_dfs_measK hkM htgk
  · exact absurd h24 hsel
  · exact absurd h24 hsel

end ConLecheX86.F2.Prove.F10.HoistC16
