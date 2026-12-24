import ConLecheX86.F2.Prove.F7.DqLastCuts
import ConLecheX86.F2.Prove.F7.DefeqEntry

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairImgs PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.Kept.PairTwo ConLecheX86.F2.Prove.Kept.PairFar ConLecheX86.F2.Prove.Kept.PairHome
open ConLecheX86.Prove.Kept (PairImg PairCells PairOK)
open ConLecheX86.Prove.Kept.PmGet (tb_eq tb_ne ne_of_beq way_hit way_missK way_missT get_w0 get_w1 get_miss)
open ConLecheX86.F2.Prove.F7.Defeq (setAddr KRestP kcells_pair SetAt call_area wpS_ent any_drop defeq_mv probe_run probeV_last probeV_res memo_hit pg_zero pg_none pg_some vbyte_hit
  key_mark fuel_sub1 fuel_two slack_big)

namespace ConLecheX86.F2.Prove.F7.DqLast
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem got_kept {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool}
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    {n : Nat} {x : KArgs V LQ} {t s : MachineData} (hst : St V n x t) (hφ2 : 2 ≤ x.φ) (hs : InL t s) {r : Bool} (hr : last x.σ x.e x.a.a x.a.b = some r)
    (hax : s.regs.rax.toBitVec.toNat = r.toNat) : Got V K n x t r x.σ x.x (x.φ - 1) s := by
  obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, hab⟩, hrep, hφn, -⟩ := id hst
  refine ⟨hax, hs, hst, hrep, KGeom.refl _, Store.Ext.refl _, fun _ _ _ => rfl, Nat.sub_le _ _, ?_⟩
  exact (congrFun (defeq_mv V K hKd n (asH V x) (by show 1 ≤ n; lia)) x.σ).trans (memo_hit hab (by rw [probe_run, probeV_last hr]))

set_option maxHeartbeats 8000000 in
/-- **The entry.** -/
theorem r_entry {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt code k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    (P : PairKView V) (sv : SwView V) (n : Nat) (x : KArgs V LQ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K P n x R ra t).Region ((lastC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hreg, hdf, hkept, hal, hargs, hacc0, hargt⟩ := hpre
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hreg]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by rw [Kraken.X64.SysV.SavedRegs, hreg]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h14, h15, hq, hrep, hφn, hφt, hlim, -⟩ := id hargs
  obtain ⟨hdi, hsi, hdx, hr8, hla, hlb, hlu, hlv, hab⟩ := id hq
  obtain ⟨hacc, -, harea⟩ := id hacc0
  have hsl := slack_big
  have hsl' : cStackSlack = 331776 := rfl
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  obtain ⟨-, -, -, halt, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hrep.1 hla
  obtain ⟨-, -, -, hblt, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hrep.1 hlb
  rw [← h14]
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (by xanyR hm)
  have hg : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hstat : St V n x t := by
    refine ⟨by rw [← hsp]; exact hal, by rw [← hreg]; exact h14, by rw [← hreg]; exact h15, hargt.2.2.1, hrep, hφn, hφt, hlim, hacc, by rw [← hsp]; exact harea, by rw [← hsp]; exact hge⟩
  rw [frame24 h24]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
  have hw := sv.rep hrep
  have hs24 : InL t { s with regs := { s.regs with rsp := { toBitVec := s.regs.rsp.toBitVec - 24#64 } } } :=
    ⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp], hsaved, hdf, hkept⟩
  rw [sv.cells]
  simp only [ConLecheX86.Hand.Kept.HmW.cells]
  xrun hk
  case ht =>
    xcut .call
    case pre => exact ⟨hs24, hstat, hdi, hsi, hdx⟩
    case mem =>
      simp only [LMem, Top, M0]
      rw [← hreg, sv.cells, ← h14]
      simp only [ConLecheX86.Hand.Kept.HmW.cells]
      xsep hm
  rename_i hp
  have hcl : x.σ.hm.w.mqPlace = -1 := by rw [hw]; exact hp
  refine wpS_ent (P' := LMem V x x.x x.φ t (Top t (M0 t) R ra)) ?_ ?_
  · simp only [LMem, Top, M0]
    rw [← hreg, sv.cells, ← h14]
    simp only [ConLecheX86.Hand.Kept.HmW.cells]
    xent
  simp only [LMem, KCells, StoreCells2]
  rw [← h14, ← h15]
  xrun hk
  ·
    xcut .call
    case pre => exact ⟨hs24, hstat, hdi, hsi, hdx⟩
    case mem =>
      simp only [LMem, KCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
  ·
    xcut .call
    case pre => exact ⟨hs24, hstat, hdi, hsi, hdx⟩
    case mem =>
      simp only [LMem, KCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
  ·
    xend
    simp only [Top] at hm
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (by xanyR hm)
  have hga : x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
  have hgb : x.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
  have hf : (1#64).ult (BitVec.ofNat 64 x.φ) = true := by assumption
  rw [hdi] at hga
  rw [hsi] at hgb
  have hna := ConLecheX86.F2.Prove.Kept.guard_eq x.x.img.us x.a.a
  have hnb := ConLecheX86.F2.Prove.Kept.guard_eq x.x.img.us x.a.b
  rw [hga, ConLecheX86.F2.Prove.Kept.nres_eq_resV hrep.1 hla] at hna
  rw [hgb, ConLecheX86.F2.Prove.Kept.nres_eq_resV hrep.1 hlb] at hnb
  have hra : x.σ.store.resBit x.a.a = true := by simpa using hna
  have hrb : x.σ.store.resBit x.a.b = true := by simpa using hnb
  have htop' : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; lia
  have hφ1 := fuel_two hf htop'
  have hok := P.ok hrep
  have hA : SetAt (P.pi x.x.kept) x.a.a x.a.b (setAddr (P.pi x.x.kept) x.a.a x.a.b) := SetAt.of_ok hok.pair x.a.a x.a.b
  have hj := hA.room
  have hw32 := hA.w32
  have hBp : RdOK (P.pi x.x.kept).base (8 * (P.pi x.x.kept).ws.length) := RdOK.of_wr (P.acc hacc).2
  have hget := P.get hrep x.e x.a.a x.a.b hla hlb
  have hsi' : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.a.b := by rw [hsi]; exact Nat.mod_eq_of_lt hb32
  refine wpS_ent (P' := LMem V x x.x (x.φ - 1) t (Top t (M0 t) R ra)) ?_ ?_
  · rw [fuel_sub1 (Nat.le_of_succ_le hφ1) htop']
    simp only [LMem, KCells, StoreCells2]
    rw [← h14, ← h15]
    xent
  simp only [LMem]
  rw [kcells_pair V P, ← h14]
  simp only [PairCells, HCells]
  xrun hk
  rw [ConLecheX86.Prove.Kept.PmGet.key_eq hdi ha32 hsi']
  have hR : (P.pi x.x.kept).base + ((PairImg.key x.a.a x.a.b * 18446744072069020081#64) >>> 27 &&& BitVec.ofNat 64 ((2 ^ (P.pi x.x.kept).lg - 1) * 32)) = setAddr (P.pi x.x.kept) x.a.a x.a.b := by
    unfold setAddr; rw [BitVec.mul_comm 18446744072069020081#64]
  rw [hR]; clear hR
  have had := hA.adr
  obtain ⟨sa, hsa⟩ : ∃ sa, setAddr (P.pi x.x.kept) x.a.a x.a.b = sa := ⟨_, rfl⟩
  rw [hsa] at hA had ⊢
  xrun hk
  ·
    have hk0 : ((P.pi x.x.kept).ws.getD ((sa - (P.pi x.x.kept).base).toNat / 8) 0#64 == PairImg.key x.a.a x.a.b) = false := by assumption
    rw [hA.i0] at hk0
    xcut .way1
    case pre => exact ⟨⟨⟨hs24.1, hsaved, hdf, hkept⟩, hstat, ⟨hdi, hsi, hdx⟩, rfl, hsa.symm, hφ1, hra, hrb, hcl⟩, way_missK (ne_of_beq hk0), by first | rfl | exact low8 _⟩
    case mem =>
      simp only [LMem]
      rw [kcells_pair V P, ← h14]; simp only [PairCells, HCells]; xsep hm
  ·
    have ht0 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((sa + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 9#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by assumption
    rw [hA.i9, hA.i9m] at ht0
    xcut .way1
    case pre => exact ⟨⟨⟨hs24.1, hsaved, hdf, hkept⟩, hstat, ⟨hdi, hsi, hdx⟩, rfl, hsa.symm, hφ1, hra, hrb, hcl⟩, way_missT (tb_ne ht0), by first | rfl | exact low8 _⟩
    case mem =>
      simp only [LMem]
      rw [kcells_pair V P, ← h14]; simp only [PairCells, HCells]; xsep hm
  ·
    have hk0 : (P.pi x.x.kept).ws.getD ((sa - (P.pi x.x.kept).base).toNat / 8) 0#64 = PairImg.key x.a.a x.a.b := by assumption
    have ht0 : BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((sa + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 9#64 - (P.pi x.x.kept).base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by assumption
    rw [hA.i0] at hk0
    rw [hA.i9, hA.i9m] at ht0
    have hv : X86WP.Heap.fld ((P.pi x.x.kept).ws.getD ((sa + 8#64 - (P.pi x.x.kept).base).toNat / 8) 0#64).toNat 0 8 + 1 = pgCode (last x.σ x.e x.a.a x.a.b) := by
      rw [hA.i8, ← hget]
      exact (ConLecheX86.F2.Prove.Kept.PairGet.get_sets (x := P.tab x.x.kept x.σ) (get_w0 (way_hit hk0 ((tb_eq _ _).mp ht0))) (Nat.succ_ne_zero _)).symm
    obtain ⟨r, hsome, hrr⟩ := vbyte_hit hv
    xcut (.got r x.σ x.x (x.φ - 1))
    case pre => exact got_kept V K hKd hstat hφ1 (by exact ⟨hs24.1, hsaved, hdf, hkept⟩) hsome hrr
    case mem =>
      simp only [LMem]
      rw [kcells_pair V P, ← h14]; simp only [PairCells, HCells]; xsep hm

set_option maxHeartbeats 8000000 in
theorem r_way1 {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt code k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    (P : PairKView V) (n : Nat) (x : KArgs V LQ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K P n x R ra t).Region ((lastC V K n).Outcome 0 x R ra t) .way1 := by
  xenter hk
  obtain ⟨⟨hs, hst, ⟨hdi, hsi, hdx⟩, hr8, hrax, hφ1, hra, hrb, hcl⟩, h0, hcx⟩ := hpre
  obtain ⟨-, h14, h15, ⟨-, -, -, -, hla, hlb, -, -, hab⟩, hrep, hφn, hφt, hlim, hacc, harea, hge⟩ := id hst
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hs.2.1.2.2.2.2.1]; exact h14
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hok := P.ok hrep
  have hA : SetAt (P.pi x.x.kept) x.a.a x.a.b (setAddr (P.pi x.x.kept) x.a.a x.a.b) := SetAt.of_ok hok.pair x.a.a x.a.b
  rw [← hrax] at hA
  have hj := hA.room
  have hw32 := hA.w32
  have had := hA.adr
  have hBp : RdOK (P.pi x.x.kept).base (8 * (P.pi x.x.kept).ws.length) := RdOK.of_wr (P.acc hacc).2
  have hget := P.get hrep x.e x.a.a x.a.b hla hlb
  have hmk := key_mark ha32 hb32 hab
  have hl : Look V P n x t s := ⟨hs, hst, ⟨hdi, hsi, hdx⟩, hr8, hrax, hφ1, hra, hrb, hcl⟩
  simp only [LMem]
  rw [kcells_pair V P]
  simp only [PairCells, HCells]
  xrun hk
  ·
    have hk1 : ((P.pi x.x.kept).ws.getD ((s.regs.rax.toBitVec + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 == s.regs.r8.toBitVec) = false := by assumption
    rw [hA.i16, hr8] at hk1
    xcut .mark
    case pre => exact ⟨hl, get_miss h0 (way_missK (ne_of_beq hk1)), hcx⟩
    case mem =>
      simp only [LMem]
      rw [kcells_pair V P]; simp only [PairCells, HCells]; xsep hm
  ·
    have hk1 : (P.pi x.x.kept).ws.getD ((s.regs.rax.toBitVec + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = s.regs.r8.toBitVec := by assumption
    have ht1 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((s.regs.rax.toBitVec + 25#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((s.regs.rax.toBitVec + 25#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 s.regs.rcx.toBitVec) = false := by assumption
    rw [hA.i16, hr8] at hk1
    rw [hA.i25, hA.i25m, hcx] at ht1
    have h1 := way_missT (o := 4 * (P.pi x.x.kept).set x.a.a x.a.b + 2) (tb_ne ht1) (p := P.pi x.x.kept) (a := x.a.a) (b := x.a.b)
    xcut .body
    case pre =>
      refine ⟨hl, pg_zero ?_⟩
      rw [← hget]; exact ConLecheX86.F2.Prove.Kept.PairGet.get_none (x := P.tab x.x.kept x.σ) (get_miss h0 h1) (fun h => hmk (hk1.symm.trans h))
    case mem =>
      simp only [LMem]
      rw [kcells_pair V P]; simp only [PairCells, HCells]; xsep hm
  ·
    have hk1 : (P.pi x.x.kept).ws.getD ((s.regs.rax.toBitVec + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = s.regs.r8.toBitVec := by assumption
    have ht1 : BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((s.regs.rax.toBitVec + 25#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((s.regs.rax.toBitVec + 25#64 - (P.pi x.x.kept).base).toNat % 8))) = BitVec.setWidth 8 s.regs.rcx.toBitVec := by assumption
    rw [hA.i16, hr8] at hk1
    rw [hA.i25, hA.i25m, hcx] at ht1
    have hv : X86WP.Heap.fld ((P.pi x.x.kept).ws.getD ((s.regs.rax.toBitVec + 24#64 - (P.pi x.x.kept).base).toNat / 8) 0#64).toNat 0 8 + 1 = pgCode (last x.σ x.e x.a.a x.a.b) := by
      rw [hA.i24, ← hget]
      exact (ConLecheX86.F2.Prove.Kept.PairGet.get_sets (x := P.tab x.x.kept x.σ) (get_w1 h0 (way_hit hk1 ((tb_eq _ _).mp ht1))) (Nat.succ_ne_zero _)).symm
    obtain ⟨r, hsome, hrr⟩ := vbyte_hit hv
    xcut (.got r x.σ x.x (x.φ - 1))
    case pre => exact got_kept V K hKd hst hφ1 (by exact hs) hsome hrr
    case mem =>
      simp only [LMem]
      rw [kcells_pair V P]; simp only [PairCells, HCells]; xsep hm

set_option maxHeartbeats 8000000 in
theorem r_mark {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt code k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    (P : PairKView V) (hfa : farC.Meets 32 (Kraken.Labels.label! "pm_far")) (n : Nat) (x : KArgs V LQ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K P n x R ra t).Region ((lastC V K n).Outcome 0 x R ra t) .mark := by
  xenter hk
  obtain ⟨⟨hs, hst, ⟨hdi, hsi, hdx⟩, hr8, hrax, hφ1, hra, hrb, hcl⟩, hz, hcx⟩ := hpre
  obtain ⟨hal, h14, h15, ⟨-, -, -, -, hla, hlb, -, -, hab⟩, hrep, hφn, hφt, hlim, hacc, harea, hge⟩ := id hst
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hs.2.1.2.2.2.2.1]; exact h14
  have hsl := slack_big
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hok := P.ok hrep
  have hA : SetAt (P.pi x.x.kept) x.a.a x.a.b (setAddr (P.pi x.x.kept) x.a.a x.a.b) := SetAt.of_ok hok.pair x.a.a x.a.b
  rw [← hrax] at hA
  have hj := hA.room
  have hw32 := hA.w32
  have had := hA.adr
  have hacP := P.acc hacc
  have hBp : RdOK (P.pi x.x.kept).base (8 * (P.pi x.x.kept).ws.length) := RdOK.of_wr hacP.2
  have hget := P.get hrep x.e x.a.a x.a.b hla hlb
  have hl : Look V P n x t s := ⟨hs, hst, ⟨hdi, hsi, hdx⟩, hr8, hrax, hφ1, hra, hrb, hcl⟩
  have hr24 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hs.1, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia
  simp only [LMem]
  rw [kcells_pair V P]
  simp only [PairCells]
  xrun hk
  case ht =>
    have hmark : ((P.pi x.x.kept).ws.getD ((s.regs.rax.toBitVec + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 == 18446744073709551615#64) = false := by assumption
    rw [hA.i16] at hmark
    xcut .body
    case pre =>
      refine ⟨hl, pg_zero ?_⟩
      rw [← hget]; exact ConLecheX86.F2.Prove.Kept.PairGet.get_none (x := P.tab x.x.kept x.σ) hz (fun h => ne_of_beq hmark h)
    case mem =>
      simp only [LMem]
      rw [kcells_pair V P]; simp only [PairCells]; xsep hm
  have hmark : (P.pi x.x.kept).ws.getD ((s.regs.rax.toBitVec + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = 18446744073709551615#64 := by assumption
  rw [hA.i16] at hmark
  rw [ConLecheX86.F2.Prove.Kept.PairGet.get_far (x := P.tab x.x.kept x.σ) hz hmark] at hget
  refine call_area (lo := x.lo) (d := 32) (by xtgt) hfa (x := ⟨P.hi x.x.kept, P.sec x.σ, ((x.a.a, x.a.b), x.e.toNat)⟩)
    (F := PairCells x.S (P.pi x.x.kept) ∗ KRestP V P x.S x.B x.x ∗
        (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 (x.φ - 1)) ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ Top t (M0 t) R ra) (by decide)
    (by show _ ≤ s.regs.rsp.toBitVec.toNat; lia) (by show StackArea x.lo s.regs.rsp.toBitVec; rw [hs.1]; exact harea.below (n := 24) (by lia)) ?mem (by show s.regs.rsp.toBitVec.toNat % 16 = 0; lia) (by exact hs.2.2.1)
    ⟨hok.rel, ⟨ha32, hb32, by show x.e.toNat < 256; have := x.e.toNat_le; lia⟩, by exact hr8, ?low⟩ (by have := hacP.1; rwa [← h14s] at this) ?ret ?ends
  case mem =>
    show _ ⊢ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ (HCells s.regs.r14.toBitVec (P.hi x.x.kept) ∗ _)
    simp only [PairCells]
    rw [h14s, hs.1]
    xent
  case low =>
    show s.regs.rcx.toBitVec.toNat % 2 ^ 8 = x.e.toNat
    have h := congrArg BitVec.toNat hcx
    rw [BitVec.toNat_setWidth] at h
    rw [h]; cases x.e <;> rfl
  case ends => intro ra' a' s' he _; exact False.elim he
  case ret =>
    intro s' hres
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hres
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, farC] at g1 g2 g3 g4 g5 g6 g7 ⊢
    have hcc : s'.regs.rcx.toBitVec.toNat = pgCode (last x.σ x.e x.a.a x.a.b) := by
      have h2 := ConLecheX86.F2.Prove.Kept.PairGet.farW_le (P.sec x.σ)[(((x.a.a, x.a.b), x.e.toNat) : Key)]?
      rw [g1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
      exact hget
    rw [h14s, hs.1]
    xrun hk
    ·
      have hn := pg_none hcc (by assumption)
      xcut .body
      case pre =>
        refine ⟨⟨by exact ⟨hs.1, hs.2.1, rfl, hs.2.2.2⟩, hst, ⟨?_, ?_, ?_⟩, ?_, ?_, hφ1, hra, hrb, hcl⟩, hn⟩
        · show s'.regs.rdi.toBitVec.toNat = _; rw [g5]; exact hdi
        · show s'.regs.rsi.toBitVec.toNat = _; rw [g4]; exact hsi
        · show s'.regs.rdx.toBitVec.toNat = _; rw [g3]; exact hdx
        · show s'.regs.r8.toBitVec = _; rw [g6]; exact hr8
        · show s'.regs.rax.toBitVec = _; rw [g2]; exact hrax
      case mem =>
        simp only [LMem]
        rw [kcells_pair V P]
        xsep hm
    ·
      obtain ⟨r, hr, hr1⟩ := pg_some hcc (by assumption)
      xcut (.got r x.σ x.x (x.φ - 1))
      case pre =>
        refine got_kept V K hKd hst hφ1 (by exact ⟨hs.1, hs.2.1, rfl, hs.2.2.2⟩) hr ?_
        show (BitVec.setWidth 64 (BitVec.setWidth 32 (s'.regs.rcx.toBitVec - 1#64))).toNat = r.toNat
        have hv : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (r.toNat + 1) := BitVec.eq_of_toNat_eq (by rw [hr1]; cases r <;> rfl)
        rw [hv]; cases r <;> rfl
      case mem =>
        simp only [LMem]
        rw [kcells_pair V P]
        xsep hm

end ConLecheX86.F2.Prove.F7.DqLast
