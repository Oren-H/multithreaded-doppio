import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.DefeqTie
import ConLecheX86.F2.Prove.F7.DefeqMiss
import ConLecheX86.F2.Prove.F7.DefeqAfter

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Defeq
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.Defeq.code k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b =
      memoB fe e (fun d a b => bodyF e (K fe f e) fe d a b) d a b)
    (P : PairKView V)
    (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩ := id hargs
  obtain ⟨hacc, -, harea⟩ := id hacc0
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  rw [← h14]
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (by xanyR hm)
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (by xanyR hm)
  ·
    have hf : (BitVec.ofNat 64 x.φ).ult 1#64 = false := by assumption
    have hne : (BitVec.setWidth 32 s.regs.rdi.toBitVec == BitVec.setWidth 32 s.regs.rsi.toBitVec) = false := by
      assumption
    have hg : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have htop' : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
    have hφ1 := fuel_pos hf htop'
    have hab : x.a.a ≠ x.a.b := ne32 hdi hsi hne
    obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
    have hok := P.ok hrep
    have hlg := hok.lg_le
    have hlen := hok.len
    have hwrap := hok.wrap
    have hset := ConLecheX86.Prove.Kept.PmGet.set_lt (P.pi x.x.kept) x.a.a x.a.b hlg
    have hj : 4 * (P.pi x.x.kept).set x.a.a x.a.b + 3 < (P.pi x.x.kept).ws.length := by
      rw [hlen]; unfold ConLecheX86.Prove.Kept.PairImg.n; omega
    have hB : RdOK (P.pi x.x.kept).base (8 * (P.pi x.x.kept).ws.length) := P.acc hacc
    have hget := P.get hrep x.e x.a.a x.a.b hla hlb
    have hsi' : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.a.b := by rw [hsi]; exact Nat.mod_eq_of_lt hb32
    rw [fuel_sub1 hφ1 htop', kcells_pair V P]
    simp only [ConLecheX86.Prove.Kept.PairCells]
    xrun hk
    rw [ConLecheX86.Prove.Kept.PmGet.key_eq hdi ha32 hsi', ConLecheX86.Prove.Kept.PmGet.cnt_eq hlg,
      ConLecheX86.Prove.Kept.PmGet.towerQ]
    generalize hR : (P.pi x.x.kept).base + ((11400714819323198485#64 * ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) >>>
      (59 - (P.pi x.x.kept).lg) &&& 18446744073709551584#64) = r
    have hr : r.toNat = (P.pi x.x.kept).base.toNat + 32 * (P.pi x.x.kept).set x.a.a x.a.b := by
      rw [← hR, BitVec.toNat_add, ConLecheX86.Prove.Kept.PmGet.off_eq hlg]
      show ((P.pi x.x.kept).base.toNat + 32 * ((ConLecheX86.Prove.Store.HC *
        ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b).toNat / 2 ^ (64 - (P.pi x.x.kept).lg))) % 2 ^ 64 = _
      unfold ConLecheX86.Prove.Kept.PairImg.set
      rw [Nat.mod_eq_of_lt (by unfold ConLecheX86.Prove.Kept.PairImg.set at hj; omega)]
    have hw32 : (P.pi x.x.kept).base.toNat + 32 * (P.pi x.x.kept).set x.a.a x.a.b + 32 < 2 ^ 64 := by omega
    have i0 : (r - (P.pi x.x.kept).base).toNat / 8 = 4 * (P.pi x.x.kept).set x.a.a x.a.b := by
      rw [ConLecheX86.Prove.Kept.PmGet.idx0 hr hw32]; omega
    have i8 : (r + 8#64 - (P.pi x.x.kept).base).toNat / 8 = 4 * (P.pi x.x.kept).set x.a.a x.a.b + 1 := by
      rw [ConLecheX86.Prove.Kept.PmGet.idxc 8 (by decide) hr hw32]; omega
    have i9d : (r + 9#64 - (P.pi x.x.kept).base).toNat / 8 = 4 * (P.pi x.x.kept).set x.a.a x.a.b + 1 := by
      rw [ConLecheX86.Prove.Kept.PmGet.idxc 9 (by decide) hr hw32]; omega
    have i9m : (r + 9#64 - (P.pi x.x.kept).base).toNat % 8 = 1 := by
      rw [ConLecheX86.Prove.Kept.PmGet.idxc 9 (by decide) hr hw32]; omega
    have i16 : (r + 16#64 - (P.pi x.x.kept).base).toNat / 8 = 4 * (P.pi x.x.kept).set x.a.a x.a.b + 2 := by
      rw [ConLecheX86.Prove.Kept.PmGet.idxc 16 (by decide) hr hw32]; omega
    have i24 : (r + 24#64 - (P.pi x.x.kept).base).toNat / 8 = 4 * (P.pi x.x.kept).set x.a.a x.a.b + 2 + 1 := by
      rw [ConLecheX86.Prove.Kept.PmGet.idxc 24 (by decide) hr hw32]; omega
    have i25d : (r + 25#64 - (P.pi x.x.kept).base).toNat / 8 = 4 * (P.pi x.x.kept).set x.a.a x.a.b + 2 + 1 := by
      rw [ConLecheX86.Prove.Kept.PmGet.idxc 25 (by decide) hr hw32]; omega
    have i25m : (r + 25#64 - (P.pi x.x.kept).base).toNat % 8 = 1 := by
      rw [ConLecheX86.Prove.Kept.PmGet.idxc 25 (by decide) hr hw32]; omega
    xrun hk
    any_goals (show RdOK s.regs.rsp.toBitVec 8; simpa using (harea.guard (slack := 0) (by have := harea.1; omega)).1)
    ·
      have hk0 : (P.pi x.x.kept).ws.getD ((r - (P.pi x.x.kept).base).toNat / 8) 0#64 = ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b := by
        assumption
      have ht0 : BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>>
          (8 * ((r + 9#64 - (P.pi x.x.kept).base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by
        assumption
      have hc : (BitVec.setWidth 32 (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 8#64 - (P.pi x.x.kept).base).toNat / 8) 0#64))).ult 1#32 = false := by
        assumption
      rw [i0] at hk0
      rw [i9d, i9m] at ht0
      have hv : X86WP.Heap.fld ((P.pi x.x.kept).ws.getD ((r + 8#64 - (P.pi x.x.kept).base).toNat / 8) 0#64).toNat 0 8 =
          pgCode (x.σ.getB x.e (x.a.a, x.a.b)) := by
        rw [i8, ← ConLecheX86.Prove.Kept.PmGet.get_w0 (ConLecheX86.Prove.Kept.PmGet.way_hit hk0 ((ConLecheX86.Prove.Kept.PmGet.tb_eq _ _).mp ht0))]; exact hget
      obtain ⟨rr, hsome, hrr⟩ := vbyte_hit hv hc
      xend
      refine ConLecheX86.F2.Prove.F7.rmC.out_ret V rr x.σ x.x (x.φ - 1) (by rw [hsp]) (by first | rfl | exact hdf)
        hsaved hkept ⟨by show (K x.fe (f + 1) x.e).defeq x.a.d x.a.a x.a.b x.σ = _; rw [hKd]
                         exact memo_hit hab (by rw [probe_run, probeV_last hsome]),
          hrr, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl x.x, Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ ?_
      rw [h14] at hm
      rw [← hsp]
      show m ⊨ _
      simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
      rw [kcells_pair V P]; simp only [ConLecheX86.Prove.Kept.PairCells]
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) hm
      xsep hm'
    ·
      have hk0 : ((P.pi x.x.kept).ws.getD ((r - (P.pi x.x.kept).base).toNat / 8) 0#64 == ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) = false := by
        assumption
      rw [i0] at hk0
      have h0 := ConLecheX86.Prove.Kept.PmGet.way_missK (ConLecheX86.Prove.Kept.PmGet.ne_of_beq hk0) (p := (P.pi x.x.kept)) (e := x.e)
      have hk1 : ((P.pi x.x.kept).ws.getD ((r + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 == ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) = false := by
        assumption
      rw [i16] at hk1
      have h1 := ConLecheX86.Prove.Kept.PmGet.way_missK (ConLecheX86.Prove.Kept.PmGet.ne_of_beq hk1) (p := (P.pi x.x.kept)) (e := x.e)
      have hnone : x.σ.getB x.e (x.a.a, x.a.b) = none := pg_zero (hget.symm.trans (ConLecheX86.Prove.Kept.PmGet.get_miss h0 h1))
      xcut .miss
      · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hge, hab, hnone, rfl,
          by first | exact hR.symm | rfl | (rw [ConLecheX86.Prove.Kept.PmGet.cnt_eq hlg]; done)⟩
      · rw [kcells_pair V P, ← h14]; simp only [ConLecheX86.Prove.Kept.PairCells]; xsep hm
      all_goals first | omega | decide
    ·
      have hk0 : ((P.pi x.x.kept).ws.getD ((r - (P.pi x.x.kept).base).toNat / 8) 0#64 == ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) = false := by
        assumption
      rw [i0] at hk0
      have h0 := ConLecheX86.Prove.Kept.PmGet.way_missK (ConLecheX86.Prove.Kept.PmGet.ne_of_beq hk0) (p := (P.pi x.x.kept)) (e := x.e)
      have ht1 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 25#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>>
          (8 * ((r + 25#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by
        assumption
      rw [i25d, i25m] at ht1
      have h1 := ConLecheX86.Prove.Kept.PmGet.way_missT (ConLecheX86.Prove.Kept.PmGet.tb_ne ht1) (p := (P.pi x.x.kept)) (a := x.a.a) (b := x.a.b)
      have hnone : x.σ.getB x.e (x.a.a, x.a.b) = none := pg_zero (hget.symm.trans (ConLecheX86.Prove.Kept.PmGet.get_miss h0 h1))
      xcut .miss
      · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hge, hab, hnone, rfl,
          by first | exact hR.symm | rfl | (rw [ConLecheX86.Prove.Kept.PmGet.cnt_eq hlg]; done)⟩
      · rw [kcells_pair V P, ← h14]; simp only [ConLecheX86.Prove.Kept.PairCells]; xsep hm
      all_goals first | omega | decide
    ·
      have hk0 : ((P.pi x.x.kept).ws.getD ((r - (P.pi x.x.kept).base).toNat / 8) 0#64 == ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) = false := by
        assumption
      rw [i0] at hk0
      have h0 := ConLecheX86.Prove.Kept.PmGet.way_missK (ConLecheX86.Prove.Kept.PmGet.ne_of_beq hk0) (p := (P.pi x.x.kept)) (e := x.e)
      have hk1 : (P.pi x.x.kept).ws.getD ((r + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b := by
        assumption
      have ht1 : BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 25#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>>
          (8 * ((r + 25#64 - (P.pi x.x.kept).base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by
        assumption
      have hc : (BitVec.setWidth 32 (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 24#64 - (P.pi x.x.kept).base).toNat / 8) 0#64))).ult 1#32 = false := by
        assumption
      rw [i16] at hk1
      rw [i25d, i25m] at ht1
      have hv : X86WP.Heap.fld ((P.pi x.x.kept).ws.getD ((r + 24#64 - (P.pi x.x.kept).base).toNat / 8) 0#64).toNat 0 8 =
          pgCode (x.σ.getB x.e (x.a.a, x.a.b)) := by
        rw [i24, ← ConLecheX86.Prove.Kept.PmGet.get_w1 h0 (ConLecheX86.Prove.Kept.PmGet.way_hit hk1 ((ConLecheX86.Prove.Kept.PmGet.tb_eq _ _).mp ht1))]; exact hget
      obtain ⟨rr, hsome, hrr⟩ := vbyte_hit hv hc
      xend
      refine ConLecheX86.F2.Prove.F7.rmC.out_ret V rr x.σ x.x (x.φ - 1) (by rw [hsp]) (by first | rfl | exact hdf)
        hsaved hkept ⟨by show (K x.fe (f + 1) x.e).defeq x.a.d x.a.a x.a.b x.σ = _; rw [hKd]
                         exact memo_hit hab (by rw [probe_run, probeV_last hsome]),
          hrr, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl x.x, Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ ?_
      rw [h14] at hm
      rw [← hsp]
      show m ⊨ _
      simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
      rw [kcells_pair V P]; simp only [ConLecheX86.Prove.Kept.PairCells]
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) hm
      xsep hm'
    ·
      have hk0 : ((P.pi x.x.kept).ws.getD ((r - (P.pi x.x.kept).base).toNat / 8) 0#64 == ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) = false := by
        assumption
      rw [i0] at hk0
      have h0 := ConLecheX86.Prove.Kept.PmGet.way_missK (ConLecheX86.Prove.Kept.PmGet.ne_of_beq hk0) (p := (P.pi x.x.kept)) (e := x.e)
      have hk1 : (P.pi x.x.kept).ws.getD ((r + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b := by
        assumption
      have ht1 : BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 25#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>>
          (8 * ((r + 25#64 - (P.pi x.x.kept).base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by
        assumption
      have hc : (BitVec.setWidth 32 (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 24#64 - (P.pi x.x.kept).base).toNat / 8) 0#64))).ult 1#32 = true := by
        assumption
      rw [i16] at hk1
      rw [i25d, i25m] at ht1
      have hv : X86WP.Heap.fld ((P.pi x.x.kept).ws.getD ((r + 24#64 - (P.pi x.x.kept).base).toNat / 8) 0#64).toNat 0 8 =
          pgCode (x.σ.getB x.e (x.a.a, x.a.b)) := by
        rw [i24, ← ConLecheX86.Prove.Kept.PmGet.get_w1 h0 (ConLecheX86.Prove.Kept.PmGet.way_hit hk1 ((ConLecheX86.Prove.Kept.PmGet.tb_eq _ _).mp ht1))]; exact hget
      have hnone := vbyte_miss hv hc
      xcut .miss
      · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hge, hab, hnone, rfl,
          by first | exact hR.symm | rfl | (rw [ConLecheX86.Prove.Kept.PmGet.cnt_eq hlg]; done)⟩
      · rw [kcells_pair V P, ← h14]; simp only [ConLecheX86.Prove.Kept.PairCells]; xsep hm
      all_goals first | omega | decide
    ·
      have ht0 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>>
          (8 * ((r + 9#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by
        assumption
      rw [i9d, i9m] at ht0
      have h0 := ConLecheX86.Prove.Kept.PmGet.way_missT (ConLecheX86.Prove.Kept.PmGet.tb_ne ht0) (p := (P.pi x.x.kept)) (a := x.a.a) (b := x.a.b)
      have hk1 : ((P.pi x.x.kept).ws.getD ((r + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 == ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) = false := by
        assumption
      rw [i16] at hk1
      have h1 := ConLecheX86.Prove.Kept.PmGet.way_missK (ConLecheX86.Prove.Kept.PmGet.ne_of_beq hk1) (p := (P.pi x.x.kept)) (e := x.e)
      have hnone : x.σ.getB x.e (x.a.a, x.a.b) = none := pg_zero (hget.symm.trans (ConLecheX86.Prove.Kept.PmGet.get_miss h0 h1))
      xcut .miss
      · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hge, hab, hnone, rfl,
          by first | exact hR.symm | rfl | (rw [ConLecheX86.Prove.Kept.PmGet.cnt_eq hlg]; done)⟩
      · rw [kcells_pair V P, ← h14]; simp only [ConLecheX86.Prove.Kept.PairCells]; xsep hm
      all_goals first | omega | decide
    ·
      have ht0 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>>
          (8 * ((r + 9#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by
        assumption
      rw [i9d, i9m] at ht0
      have h0 := ConLecheX86.Prove.Kept.PmGet.way_missT (ConLecheX86.Prove.Kept.PmGet.tb_ne ht0) (p := (P.pi x.x.kept)) (a := x.a.a) (b := x.a.b)
      have ht1 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 25#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>>
          (8 * ((r + 25#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by
        assumption
      rw [i25d, i25m] at ht1
      have h1 := ConLecheX86.Prove.Kept.PmGet.way_missT (ConLecheX86.Prove.Kept.PmGet.tb_ne ht1) (p := (P.pi x.x.kept)) (a := x.a.a) (b := x.a.b)
      have hnone : x.σ.getB x.e (x.a.a, x.a.b) = none := pg_zero (hget.symm.trans (ConLecheX86.Prove.Kept.PmGet.get_miss h0 h1))
      xcut .miss
      · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hge, hab, hnone, rfl,
          by first | exact hR.symm | rfl | (rw [ConLecheX86.Prove.Kept.PmGet.cnt_eq hlg]; done)⟩
      · rw [kcells_pair V P, ← h14]; simp only [ConLecheX86.Prove.Kept.PairCells]; xsep hm
      all_goals first | omega | decide
    ·
      have ht0 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>>
          (8 * ((r + 9#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by
        assumption
      rw [i9d, i9m] at ht0
      have h0 := ConLecheX86.Prove.Kept.PmGet.way_missT (ConLecheX86.Prove.Kept.PmGet.tb_ne ht0) (p := (P.pi x.x.kept)) (a := x.a.a) (b := x.a.b)
      have hk1 : (P.pi x.x.kept).ws.getD ((r + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b := by
        assumption
      have ht1 : BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 25#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>>
          (8 * ((r + 25#64 - (P.pi x.x.kept).base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by
        assumption
      have hc : (BitVec.setWidth 32 (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 24#64 - (P.pi x.x.kept).base).toNat / 8) 0#64))).ult 1#32 = false := by
        assumption
      rw [i16] at hk1
      rw [i25d, i25m] at ht1
      have hv : X86WP.Heap.fld ((P.pi x.x.kept).ws.getD ((r + 24#64 - (P.pi x.x.kept).base).toNat / 8) 0#64).toNat 0 8 =
          pgCode (x.σ.getB x.e (x.a.a, x.a.b)) := by
        rw [i24, ← ConLecheX86.Prove.Kept.PmGet.get_w1 h0 (ConLecheX86.Prove.Kept.PmGet.way_hit hk1 ((ConLecheX86.Prove.Kept.PmGet.tb_eq _ _).mp ht1))]; exact hget
      obtain ⟨rr, hsome, hrr⟩ := vbyte_hit hv hc
      xend
      refine ConLecheX86.F2.Prove.F7.rmC.out_ret V rr x.σ x.x (x.φ - 1) (by rw [hsp]) (by first | rfl | exact hdf)
        hsaved hkept ⟨by show (K x.fe (f + 1) x.e).defeq x.a.d x.a.a x.a.b x.σ = _; rw [hKd]
                         exact memo_hit hab (by rw [probe_run, probeV_last hsome]),
          hrr, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl x.x, Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ ?_
      rw [h14] at hm
      rw [← hsp]
      show m ⊨ _
      simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
      rw [kcells_pair V P]; simp only [ConLecheX86.Prove.Kept.PairCells]
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) hm
      xsep hm'
    ·
      have ht0 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>>
          (8 * ((r + 9#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by
        assumption
      rw [i9d, i9m] at ht0
      have h0 := ConLecheX86.Prove.Kept.PmGet.way_missT (ConLecheX86.Prove.Kept.PmGet.tb_ne ht0) (p := (P.pi x.x.kept)) (a := x.a.a) (b := x.a.b)
      have hk1 : (P.pi x.x.kept).ws.getD ((r + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b := by
        assumption
      have ht1 : BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 25#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>>
          (8 * ((r + 25#64 - (P.pi x.x.kept).base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by
        assumption
      have hc : (BitVec.setWidth 32 (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 24#64 - (P.pi x.x.kept).base).toNat / 8) 0#64))).ult 1#32 = true := by
        assumption
      rw [i16] at hk1
      rw [i25d, i25m] at ht1
      have hv : X86WP.Heap.fld ((P.pi x.x.kept).ws.getD ((r + 24#64 - (P.pi x.x.kept).base).toNat / 8) 0#64).toNat 0 8 =
          pgCode (x.σ.getB x.e (x.a.a, x.a.b)) := by
        rw [i24, ← ConLecheX86.Prove.Kept.PmGet.get_w1 h0 (ConLecheX86.Prove.Kept.PmGet.way_hit hk1 ((ConLecheX86.Prove.Kept.PmGet.tb_eq _ _).mp ht1))]; exact hget
      have hnone := vbyte_miss hv hc
      xcut .miss
      · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hge, hab, hnone, rfl,
          by first | exact hR.symm | rfl | (rw [ConLecheX86.Prove.Kept.PmGet.cnt_eq hlg]; done)⟩
      · rw [kcells_pair V P, ← h14]; simp only [ConLecheX86.Prove.Kept.PairCells]; xsep hm
      all_goals first | omega | decide
    ·
      have hk0 : (P.pi x.x.kept).ws.getD ((r - (P.pi x.x.kept).base).toNat / 8) 0#64 = ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b := by
        assumption
      have ht0 : BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>>
          (8 * ((r + 9#64 - (P.pi x.x.kept).base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by
        assumption
      have hc : (BitVec.setWidth 32 (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((r + 8#64 - (P.pi x.x.kept).base).toNat / 8) 0#64))).ult 1#32 = true := by
        assumption
      rw [i0] at hk0
      rw [i9d, i9m] at ht0
      have hv : X86WP.Heap.fld ((P.pi x.x.kept).ws.getD ((r + 8#64 - (P.pi x.x.kept).base).toNat / 8) 0#64).toNat 0 8 =
          pgCode (x.σ.getB x.e (x.a.a, x.a.b)) := by
        rw [i8, ← ConLecheX86.Prove.Kept.PmGet.get_w0 (ConLecheX86.Prove.Kept.PmGet.way_hit hk0 ((ConLecheX86.Prove.Kept.PmGet.tb_eq _ _).mp ht0))]; exact hget
      have hnone := vbyte_miss hv hc
      xcut .miss
      · exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hge, hab, hnone, rfl,
          by first | exact hR.symm | rfl | (rw [ConLecheX86.Prove.Kept.PmGet.cnt_eq hlg]; done)⟩
      · rw [kcells_pair V P, ← h14]; simp only [ConLecheX86.Prove.Kept.PairCells]; xsep hm
      all_goals first | omega | decide
  ·
    rename_i hf heq
    have htop' : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
    have hφ1 := fuel_pos hf htop'
    obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
    have hab : x.a.a = x.a.b := eq32 hdi hsi ha32 hb32 heq
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V true x.σ x.x (x.φ - 1) (by rw [hsp]) (by first | rfl | exact hdf) hsaved hkept
      ⟨by show (K x.fe (f + 1) x.e).defeq x.a.d x.a.a x.a.b x.σ = _; rw [hKd]; exact memo_refl hab,
        rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl x.x, Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ ?_
    rw [fuel_sub1 hφ1 htop', h14] at hm
    rw [← hsp]
    show m ⊨ _
    simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
    have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) hm
    xsep hm'
  · show RdOK s.regs.rsp.toBitVec 8; simpa using (harea.guard (slack := 0) (by have := harea.1; omega)).1

theorem defeq_meets_code {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.Defeq.code k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b =
      memoB fe e (fun d a b => bodyF e (K fe f e) fe d a b) d a b)
    (P : PairKView V) (PW : PairPutI V P) {np : Nat} (hnp : np + 512 ≤ cStackSlack)
    (hpp : (pmPutK V np).Meets 0 (Kraken.Labels.label! "pm_put"))
    {ng : Nat} (hng : ng + 512 ≤ cStackSlack) (hpg : (pmGetLK V ng).Meets 0 (Kraken.Labels.label! "pm_get_l"))
    (hbody : ∀ f, KnotBelow V K (f + 1) →
      (armC V K bodyF f).Meets 0 (Kraken.Labels.label! "defeq_body"))
    (n : Nat) (hbelow : KnotBelow V K n) :
    (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [defeqC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.ofNat_eq_ofNat, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K P n x R ra t).runs_label
    (fun
      | .entry => r_entry V K hk hKd P n x R ra t
      | .miss => r_miss V K hk P n x R ra t
      | .ask => r_ask V K hk hKd P hng hpg n x R ra t
      | .body x1 φ1 => r_body V K hk hKd P PW hnp hpp hbody n hbelow x R ra t x1 φ1) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`defeq` meets `defeqC V K n`.** The code the reader reads from the pinned text (`defeq.s`), placed anywhere in
any host program, meets the knot's defeq contract at rank `n` (the form `rmC`, over any knot `K` whose defeq slot at
level `f + 1` is M3k's memo wrapper `memoB` over a body `bodyF` at level `f`, and any view `V` whose kept tables hold
the PAIR (`P : PairKView V`: its cells, its geometry, its reading as the model's probe); the proof never looks into
the body), whenever `defeq_body` meets its arm contract at every rank whose family below holds, `pm_put` meets its
contract in the knot form at `fuelTop` with a stack need of at most `C_STACK_SLACK - 512`, `pm_get_l` meets its
own, and the family below `n`
holds: for every model state the bytes stand for (`KRep`), every pair of live expression handles `a`, `b` in `rdi`,
`rsi` and depth `d` in `rdx`, the call returns `rax` = the value of the slot `(K fe n eager).defeq d a b` with the new
state's image in memory, or ends at a give-up (the stack guard, `S_FUEL` exhausted, or a callee's). The PAIR is
probed in place, with `pm_get`'s instructions. -/
theorem defeq_meets {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b =
      memoB fe e (fun d a b => bodyF e (K fe f e) fe d a b) d a b)
    (P : PairKView V) (PW : PairPutI V P) {np : Nat} (hnp : np + 512 ≤ cStackSlack)
    (hpp : (pmPutK V np).Meets 0 (Kraken.Labels.label! "pm_put"))
    {ng : Nat} (hng : ng + 512 ≤ cStackSlack) (hpg : (pmGetLK V ng).Meets 0 (Kraken.Labels.label! "pm_get_l"))
    (hbody : ∀ f, KnotBelow V K (f + 1) →
      (armC V K bodyF f).Meets 0 (Kraken.Labels.label! "defeq_body"))
    (n : Nat) (hbelow : KnotBelow V K n) :
    (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq") :=
  defeq_meets_code V K (ConLecheX86.F2.Prove.F7.DefeqTie.at_defeq hk) hKd P PW hnp hpp hng hpg hbody n hbelow

end ConLecheX86.F2.Prove.F7.Defeq
