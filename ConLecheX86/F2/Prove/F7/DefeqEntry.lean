import ConLecheX86.F2.Prove.F7.DefeqMiss
import ConLecheX86.F2.Prove.F7.DefeqAfter

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairImgs PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.Kept.PairTwo ConLecheX86.F2.Prove.Kept.PairFar ConLecheX86.F2.Prove.Kept.PairHome
open ConLecheX86.Prove.Kept (PairImg PairCells PairOK)
open ConLecheX86.Prove.Kept.PmGet (way_hit way_missK way_missT get_w0 get_w1 get_miss tb_eq tb_ne ne_of_beq byte0)
open ConLecheX86.F2.Prove.F7.Moved (moveC)

namespace ConLecheX86.F2.Prove.F7.Defeq
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
/-- Two different handles do not make the mark's word. -/
theorem key_mark {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hab : a ≠ b) : PairImg.key a b ≠ markW := by
  intro h
  have h1 := congrArg BitVec.toNat h
  have h2 : markW.toNat = 2 ^ 64 - 1 := by decide
  rw [PairImg.key, BitVec.toNat_ofNat, h2] at h1
  omega

/-- The memory at the entry with the fuel `φ`, `rsp` as at the call. -/
def TMem (x : KArgs V HHD) (φ : Nat) (R : SepProp) (ra : Int64) (r : BitVec 64) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ) ∗
    ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R)

/-- **A kept lasting answer returned** without a frame. -/
theorem ret_hit {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool}
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t st : MachineData} (hrep : KRep V x.fe x.x x.σ) (hn : 1 ≤ n) (hab : x.a.a ≠ x.a.b) {r : Bool}
    (hr : last x.σ x.e x.a.a x.a.b = some r) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hrax : st.regs.rax.toBitVec.toNat = r.toNat) (hm : st.dmem ⊨ TMem V x (x.φ - 1) R ra t.regs.rsp.toBitVec) :
    (defeqC V K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine rmC.out_ret V r x.σ x.x (x.φ - 1) hrsp hdf hsaved hkept
    ⟨by show (K x.fe n x.e).defeq x.a.d x.a.a x.a.b x.σ = _; rw [defeq_mv V K hKd n x hn]; exact memo_hit hab (by rw [probe_run, probeV_last hr]),
      hrax, hrep, KGeom.refl x.x, Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ ?_
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
  exact hm'

set_option maxHeartbeats 8000000 in
/-- **`defeq__far`**: the second home. -/
theorem r_far {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    (P : PairKView V) (hfa : farC.Meets 32 (Kraken.Labels.label! "pm_far")) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K bodyF P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) .far := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hab, hz, hmk, hr8, hrax⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩ := id hargs
  obtain ⟨hacc, -, harea⟩ := id hacc0
  have hsl := slack_big
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hrs : RdOK s.regs.rsp.toBitVec 8 := by simpa using (harea.guard (slack := 0) (by have := harea.1; omega)).1
  have hok := P.ok hrep
  have hget := P.get hrep x.e x.a.a x.a.b hla hlb
  rw [ConLecheX86.F2.Prove.Kept.PairGet.get_far (x := P.tab x.x.kept x.σ) hz hmk] at hget
  rw [← h14]
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (by xanyR hm)
  have hg : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
  have hr8t : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := s.regs.rsp.toBitVec.isLt; omega
  have hpl := ProofIrrel.peel8 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by omega)
  have hacP := P.acc hacc
  rw [← h14] at hacP
  refine call_area (lo := x.lo) (d := 32) (by xtgt) hfa (x := ⟨P.hi x.x.kept, P.sec x.σ, ((x.a.a, x.a.b), x.e.toNat)⟩)
    (F := (PairCells s.regs.r14.toBitVec (P.pi x.x.kept) ∗ KRestP V P s.regs.r14.toBitVec x.B x.x ∗
        (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 64#64) ↦₆₄ BitVec.ofNat 64 (x.φ - 1)) ∗ ((s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) ∗ R) (by decide)
    (by show _ ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega) (by exact harea.below (n := 8) (by omega)) ?mem (by show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; omega) (by exact hdf)
    ⟨hok.rel, ⟨ha32, hb32, by show x.e.toNat < 256; have := x.e.toNat_le; omega⟩, by exact hr8, ?low⟩ hacP.1 ?ret ?ends
  case mem =>
    show _ ⊢ memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ (HCells s.regs.r14.toBitVec (P.hi x.x.kept) ∗ _)
    rw [hpl, kcells_pair V P]
    xent
  case low =>
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)))).toNat % 2 ^ 8 = x.e.toNat
    cases x.e <;> rfl
  case ends => intro ra' a' s' he _; exact False.elim he
  case ret =>
    intro s' hres
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hres
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, farC] at g1 g2 g3 g4 g5 g6 g7 ⊢
    have hcx : s'.regs.rcx.toBitVec.toNat = pgCode (last x.σ x.e x.a.a x.a.b) := by
      have h2 := ConLecheX86.F2.Prove.Kept.PairGet.farW_le (P.sec x.σ)[(((x.a.a, x.a.b), x.e.toNat) : Key)]?
      rw [g1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hget
    xrun hk
    ·
      have hn := pg_none hcx (by assumption)
      xcut .miss
      case pre =>
        refine ⟨hsp, hsaved, rfl, hkept, hal, ⟨h14, h15, ⟨?_, ?_, ?_, hla, hlb⟩, hrep, hφn, hφt, hlim, hargs.2.2.2.2.2.2.2⟩, hacc0, hφ1, hab, hn, ?_, ?_⟩
        · show s'.regs.rdi.toBitVec.toNat = _; rw [g5]; exact hdi
        · show s'.regs.rsi.toBitVec.toNat = _; rw [g4]; exact hsi
        · show s'.regs.rdx.toBitVec.toNat = _; rw [g3]; exact hdx
        · show s'.regs.r8.toBitVec = _; rw [g6]; exact hr8
        · show s'.regs.rax.toBitVec = _; rw [g2]; exact hrax
      case mem =>
        rw [hpl, kcells_pair V P, ← h14]
        xsep hm
    ·
      obtain ⟨r, hr, hr1⟩ := pg_some hcx (by assumption)
      xend
      refine ret_hit V K hKd hrep (by omega) hab hr (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept ?_ ?_
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (s'.regs.rcx.toBitVec - 1#64))).toNat = r.toNat
        have hv : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (r.toNat + 1) := BitVec.eq_of_toNat_eq (by rw [hr1]; cases r <;> rfl)
        rw [hv]; cases r <;> rfl
      · unfold TMem
        rw [← hsp, hpl, kcells_pair V P, ← h14]
        xsep hm

set_option maxHeartbeats 8000000 in
/-- **`defeq`, the entry.** -/
theorem r_entry {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    (P : PairKView V) (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K bodyF P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩ := id hargs
  obtain ⟨hacc, -, harea⟩ := id hacc0
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hrs : RdOK s.regs.rsp.toBitVec 8 := by simpa using (harea.guard (slack := 0) (by have := harea.1; omega)).1
  rw [← h14]
  xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (by xanyR hm)
  ·
    have hf : (1#64).ult (BitVec.ofNat 64 x.φ) = true := by assumption
    have hne : (BitVec.setWidth 32 s.regs.rdi.toBitVec == BitVec.setWidth 32 s.regs.rsi.toBitVec) = false := by
      assumption
    have htop' : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
    have hφ1 := fuel_two hf htop'
    have hab : x.a.a ≠ x.a.b := ne32 hdi hsi hne
    have hok := P.ok hrep
    have hA : SetAt (P.pi x.x.kept) x.a.a x.a.b (setAddr (P.pi x.x.kept) x.a.a x.a.b) := SetAt.of_ok hok.pair x.a.a x.a.b
    have hj := hA.room
    have hw32 := hA.w32
    have hB : RdOK (P.pi x.x.kept).base (8 * (P.pi x.x.kept).ws.length) := RdOK.of_wr (P.acc hacc).2
    have hget := P.get hrep x.e x.a.a x.a.b hla hlb
    have hmk := key_mark ha32 hb32 hab
    have hsi' : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.a.b := by rw [hsi]; exact Nat.mod_eq_of_lt hb32
    rw [fuel_sub1 (Nat.le_of_succ_le hφ1) htop', kcells_pair V P]
    simp only [PairCells, HCells]
    xrun hk
    rw [ConLecheX86.Prove.Kept.PmGet.key_eq hdi ha32 hsi']
    have hR : (P.pi x.x.kept).base + ((PairImg.key x.a.a x.a.b * 18446744072069020081#64) >>> 27 &&& BitVec.ofNat 64 ((2 ^ (P.pi x.x.kept).lg - 1) * 32)) = setAddr (P.pi x.x.kept) x.a.a x.a.b := by
      unfold setAddr; rw [BitVec.mul_comm 18446744072069020081#64]
    rw [hR]; clear hR
    have had := hA.adr
    have hsets : ∀ {v : Nat}, (P.pi x.x.kept).get x.e x.a.a x.a.b = v → v ≠ 0 → v = pgCode (last x.σ x.e x.a.a x.a.b) := fun h h0 => by
      rw [← hget]; exact (ConLecheX86.F2.Prove.Kept.PairGet.get_sets (x := P.tab x.x.kept x.σ) h h0).symm
    have hnone : (P.pi x.x.kept).get x.e x.a.a x.a.b = 0 → ¬ (P.tab x.x.kept x.σ).Marked x.a.a x.a.b → last x.σ x.e x.a.a x.a.b = none := fun h hm => by
      refine pg_zero ?_
      rw [← hget]; exact ConLecheX86.F2.Prove.Kept.PairGet.get_none (x := P.tab x.x.kept x.σ) h hm
    obtain ⟨sa, hsa⟩ : ∃ sa, setAddr (P.pi x.x.kept) x.a.a x.a.b = sa := ⟨_, rfl⟩
    rw [hsa] at hA had ⊢
    xrun hk
    ·
      have hk0 : (P.pi x.x.kept).ws.getD ((sa - (P.pi x.x.kept).base).toNat / 8) 0#64 = PairImg.key x.a.a x.a.b := by assumption
      have ht0 : BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((sa + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 9#64 - (P.pi x.x.kept).base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by assumption
      rw [hA.i0] at hk0
      rw [hA.i9, hA.i9m] at ht0
      have hv : X86WP.Heap.fld ((P.pi x.x.kept).ws.getD ((sa + 8#64 - (P.pi x.x.kept).base).toNat / 8) 0#64).toNat 0 8 + 1 = pgCode (last x.σ x.e x.a.a x.a.b) := by
        rw [hA.i8]; exact hsets (get_w0 (way_hit hk0 ((tb_eq _ _).mp ht0))) (Nat.succ_ne_zero _)
      obtain ⟨r, hsome, hrr⟩ := vbyte_hit hv
      xend
      refine ret_hit V K hKd hrep (by omega) hab hsome (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | rfl | exact hdf) hsaved hkept hrr ?_
      unfold TMem
      rw [kcells_pair V P, ← h14, ← hsp]
      simp only [PairCells, HCells]
      xsep hm
    ·
      have hk0 : ((P.pi x.x.kept).ws.getD ((sa - (P.pi x.x.kept).base).toNat / 8) 0#64 == PairImg.key x.a.a x.a.b) = false := by assumption
      rw [hA.i0] at hk0
      have h0 := way_missK (ne_of_beq hk0) (p := P.pi x.x.kept) (e := x.e)
      have hk1 : (P.pi x.x.kept).ws.getD ((sa + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = PairImg.key x.a.a x.a.b := by assumption
      have ht1 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((sa + 25#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 25#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by assumption
      rw [hA.i16] at hk1
      rw [hA.i25, hA.i25m] at ht1
      have h1 := way_missT (o := 4 * (P.pi x.x.kept).set x.a.a x.a.b + 2) (tb_ne ht1) (p := P.pi x.x.kept) (a := x.a.a) (b := x.a.b)
      xcut .miss
      case pre => exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hab, hnone (get_miss h0 h1) (fun h => hmk (hk1.symm.trans h)), rfl, hsa.symm⟩
      case mem =>
        rw [kcells_pair V P, ← h14]; simp only [PairCells, HCells]; xsep hm
    ·
      have hk0 : ((P.pi x.x.kept).ws.getD ((sa - (P.pi x.x.kept).base).toNat / 8) 0#64 == PairImg.key x.a.a x.a.b) = false := by assumption
      rw [hA.i0] at hk0
      have h0 := way_missK (ne_of_beq hk0) (p := P.pi x.x.kept) (e := x.e)
      have hk1 : (P.pi x.x.kept).ws.getD ((sa + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = PairImg.key x.a.a x.a.b := by assumption
      have ht1 : BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((sa + 25#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 25#64 - (P.pi x.x.kept).base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by assumption
      rw [hA.i16] at hk1
      rw [hA.i25, hA.i25m] at ht1
      have hv : X86WP.Heap.fld ((P.pi x.x.kept).ws.getD ((sa + 24#64 - (P.pi x.x.kept).base).toNat / 8) 0#64).toNat 0 8 + 1 = pgCode (last x.σ x.e x.a.a x.a.b) := by
        rw [hA.i24]; exact hsets (get_w1 h0 (way_hit hk1 ((tb_eq _ _).mp ht1))) (Nat.succ_ne_zero _)
      obtain ⟨r, hsome, hrr⟩ := vbyte_hit hv
      xend
      refine ret_hit V K hKd hrep (by omega) hab hsome (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | rfl | exact hdf) hsaved hkept hrr ?_
      unfold TMem
      rw [kcells_pair V P, ← h14, ← hsp]
      simp only [PairCells, HCells]
      xsep hm
    ·
      have hk0 : ((P.pi x.x.kept).ws.getD ((sa - (P.pi x.x.kept).base).toNat / 8) 0#64 == PairImg.key x.a.a x.a.b) = false := by assumption
      rw [hA.i0] at hk0
      have h0 := way_missK (ne_of_beq hk0) (p := P.pi x.x.kept) (e := x.e)
      have hk1 : ((P.pi x.x.kept).ws.getD ((sa + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 == PairImg.key x.a.a x.a.b) = false := by assumption
      rw [hA.i16] at hk1
      have h1 := way_missK (ne_of_beq hk1) (p := P.pi x.x.kept) (e := x.e)
      have hmark : (P.pi x.x.kept).ws.getD ((sa + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = 18446744073709551615#64 := by assumption
      rw [hA.i16] at hmark
      xcut .far
      case pre => exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hab, get_miss h0 h1, hmark, rfl, hsa.symm⟩
      case mem =>
        rw [kcells_pair V P, ← h14]; simp only [PairCells, HCells]; xsep hm
    ·
      have hk0 : ((P.pi x.x.kept).ws.getD ((sa - (P.pi x.x.kept).base).toNat / 8) 0#64 == PairImg.key x.a.a x.a.b) = false := by assumption
      rw [hA.i0] at hk0
      have h0 := way_missK (ne_of_beq hk0) (p := P.pi x.x.kept) (e := x.e)
      have hk1 : ((P.pi x.x.kept).ws.getD ((sa + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 == PairImg.key x.a.a x.a.b) = false := by assumption
      rw [hA.i16] at hk1
      have h1 := way_missK (ne_of_beq hk1) (p := P.pi x.x.kept) (e := x.e)
      have hmark : ((P.pi x.x.kept).ws.getD ((sa + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 == 18446744073709551615#64) = false := by assumption
      rw [hA.i16] at hmark
      xcut .miss
      case pre => exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hab, hnone (get_miss h0 h1) (fun h => ne_of_beq hmark h), rfl, hsa.symm⟩
      case mem =>
        rw [kcells_pair V P, ← h14]; simp only [PairCells, HCells]; xsep hm
    ·
      have ht0 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((sa + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 9#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by assumption
      rw [hA.i9, hA.i9m] at ht0
      have h0 := way_missT (tb_ne ht0) (p := P.pi x.x.kept) (a := x.a.a) (b := x.a.b)
      have hk1 : (P.pi x.x.kept).ws.getD ((sa + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = PairImg.key x.a.a x.a.b := by assumption
      have ht1 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((sa + 25#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 25#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by assumption
      rw [hA.i16] at hk1
      rw [hA.i25, hA.i25m] at ht1
      have h1 := way_missT (o := 4 * (P.pi x.x.kept).set x.a.a x.a.b + 2) (tb_ne ht1) (p := P.pi x.x.kept) (a := x.a.a) (b := x.a.b)
      xcut .miss
      case pre => exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hab, hnone (get_miss h0 h1) (fun h => hmk (hk1.symm.trans h)), rfl, hsa.symm⟩
      case mem =>
        rw [kcells_pair V P, ← h14]; simp only [PairCells, HCells]; xsep hm
    ·
      have ht0 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((sa + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 9#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by assumption
      rw [hA.i9, hA.i9m] at ht0
      have h0 := way_missT (tb_ne ht0) (p := P.pi x.x.kept) (a := x.a.a) (b := x.a.b)
      have hk1 : (P.pi x.x.kept).ws.getD ((sa + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = PairImg.key x.a.a x.a.b := by assumption
      have ht1 : BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((sa + 25#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 25#64 - (P.pi x.x.kept).base).toNat % 8))) = BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) := by assumption
      rw [hA.i16] at hk1
      rw [hA.i25, hA.i25m] at ht1
      have hv : X86WP.Heap.fld ((P.pi x.x.kept).ws.getD ((sa + 24#64 - (P.pi x.x.kept).base).toNat / 8) 0#64).toNat 0 8 + 1 = pgCode (last x.σ x.e x.a.a x.a.b) := by
        rw [hA.i24]; exact hsets (get_w1 h0 (way_hit hk1 ((tb_eq _ _).mp ht1))) (Nat.succ_ne_zero _)
      obtain ⟨r, hsome, hrr⟩ := vbyte_hit hv
      xend
      refine ret_hit V K hKd hrep (by omega) hab hsome (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | rfl | exact hdf) hsaved hkept hrr ?_
      unfold TMem
      rw [kcells_pair V P, ← h14, ← hsp]
      simp only [PairCells, HCells]
      xsep hm
    ·
      have ht0 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((sa + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 9#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by assumption
      rw [hA.i9, hA.i9m] at ht0
      have h0 := way_missT (tb_ne ht0) (p := P.pi x.x.kept) (a := x.a.a) (b := x.a.b)
      have hk1 : ((P.pi x.x.kept).ws.getD ((sa + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 == PairImg.key x.a.a x.a.b) = false := by assumption
      rw [hA.i16] at hk1
      have h1 := way_missK (ne_of_beq hk1) (p := P.pi x.x.kept) (e := x.e)
      have hmark : (P.pi x.x.kept).ws.getD ((sa + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 = 18446744073709551615#64 := by assumption
      rw [hA.i16] at hmark
      xcut .far
      case pre => exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hab, get_miss h0 h1, hmark, rfl, hsa.symm⟩
      case mem =>
        rw [kcells_pair V P, ← h14]; simp only [PairCells, HCells]; xsep hm
    ·
      have ht0 : (BitVec.setWidth 8 ((P.pi x.x.kept).ws.getD ((sa + 9#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 >>> (8 * ((sa + 9#64 - (P.pi x.x.kept).base).toNat % 8))) == BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat)) = false := by assumption
      rw [hA.i9, hA.i9m] at ht0
      have h0 := way_missT (tb_ne ht0) (p := P.pi x.x.kept) (a := x.a.a) (b := x.a.b)
      have hk1 : ((P.pi x.x.kept).ws.getD ((sa + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 == PairImg.key x.a.a x.a.b) = false := by assumption
      rw [hA.i16] at hk1
      have h1 := way_missK (ne_of_beq hk1) (p := P.pi x.x.kept) (e := x.e)
      have hmark : ((P.pi x.x.kept).ws.getD ((sa + 16#64 - (P.pi x.x.kept).base).toNat / 8) 0#64 == 18446744073709551615#64) = false := by assumption
      rw [hA.i16] at hmark
      xcut .miss
      case pre => exact ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc0, hφ1, hab, hnone (get_miss h0 h1) (fun h => ne_of_beq hmark h), rfl, hsa.symm⟩
      case mem =>
        rw [kcells_pair V P, ← h14]; simp only [PairCells, HCells]; xsep hm
  ·
    rename_i hf heq
    have htop' : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
    have hφ1 := fuel_two hf htop'
    have hab : x.a.a = x.a.b := eq32 hdi hsi ha32 hb32 heq
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret V true x.σ x.x (x.φ - 1) (by rw [hsp]) (by first | rfl | exact hdf) hsaved hkept
      ⟨by show (K x.fe n x.e).defeq x.a.d x.a.a x.a.b x.σ = _; rw [defeq_mv V K hKd n x (by omega)]; exact memo_refl hab,
        rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl x.x, Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ ?_
    rw [fuel_sub1 (Nat.le_of_succ_le hφ1) htop', h14] at hm
    rw [← hsp]
    show m ⊨ _
    simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
    have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) hm
    xsep hm'

/-- **`defeq` meets `defeqC V K n`**, over its callees: `defeq_body`, `pm_get`, `pm_get_l`, `pm_put`, `pm_far`, `pm_over`, `mq_move`. -/
theorem defeq_meets_code {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b = memoB fe e (fun d a b => movedHF2 fe e d a b (bodyF e (K fe f e) fe d a b)) d a b)
    (P : PairKView V) (PW : PairPutI V P) (sv : SwView V)
    {np : Nat} (hnp : np + 512 ≤ cStackSlack) (hpp : (pmPutK V np).Meets 0 (Kraken.Labels.label! "pm_put"))
    {ng : Nat} (hng : ng + 512 ≤ cStackSlack) (hpg : (pmGetK V ng).Meets 0 (Kraken.Labels.label! "pm_get"))
    {nl : Nat} (hnl : nl + 512 ≤ cStackSlack) (hpl : (pmGetLK V nl).Meets 0 (Kraken.Labels.label! "pm_get_l"))
    {nm : Nat} (hnm : nm + 512 ≤ cStackSlack) (hmv : (moveC V nm).Meets 0 (Kraken.Labels.label! "mq_move"))
    (hfa : farC.Meets 32 (Kraken.Labels.label! "pm_far")) (hov : overC.Meets 64 (Kraken.Labels.label! "pm_over"))
    (hbody : ∀ f, 1 ≤ f → KnotBelow V K (f + 1) → (ConLecheX86.F2.Prove.F7.V13.armNeC V K bodyF f).Meets 0 (Kraken.Labels.label! "defeq_body"))
    (n : Nat) (hbelow : KnotBelow V K n) : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [defeqC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.ofNat_eq_ofNat, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K bodyF P n x R ra t).runs_label
    (fun
      | .entry => r_entry V K hk hKd P n x R ra t
      | .far => r_far V K hk hKd P hfa n x R ra t
      | .miss => r_miss V K hk hKd P sv hbody n hbelow x R ra t
      | .ask => r_ask V K hk hKd P sv hnl hpl hbody n hbelow x R ra t
      | .after v σ1 x1 φ1 => r_after V K hk P PW hov n x R ra t v σ1 x1 φ1
      | .put v σ1 x1 φ1 => r_put V K hk P hnp hpp n x R ra t v σ1 x1 φ1
      | .ret v σ1 x1 φ1 => r_ret V K hk P n x R ra t v σ1 x1 φ1
      | .mq x1 φ1 => r_mq V K hk P hnm hmv hbody n hbelow x R ra t x1 φ1
      | .mqafter v σ1 x1 φ1 => r_mqafter V K hk P hKd n x R ra t v σ1 x1 φ1
      | .look σ1 x1 φ1 p q dw => r_look V K hk P hng hpg n x R ra t σ1 x1 φ1 p q dw
      | .mask σ1 x1 φ1 p q dw => r_mask V K hk P hnl hpl n x R ra t σ1 x1 φ1 p q dw
      | .old σ1 x1 φ1 p q dw => r_old V K hk P sv hnp hpp hbody n hbelow x R ra t σ1 x1 φ1 p q dw
      | .hit r σ1 x1 φ1 => r_hit V K hk P n x R ra t r σ1 x1 φ1) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F7.Defeq
