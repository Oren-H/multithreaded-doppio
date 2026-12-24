import ConLecheX86.F2.Prove.F11.StreamNestedLem
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamNestedOkCode
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamNested
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.StreamNested

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.StreamNestedOkCode (code)

set_option linter.unusedSectionVars false

variable (T : TierI) [XHost] (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

/-! ## Helpers -/

/-- A u32 at a 4-aligned byte of a word. -/
theorem lev_u32 (w : BitVec 64) (b : Nat) :
    (BitVec.setWidth 32 (w >>> (8 * (4 * b)))).toNat = w.toNat / 2 ^ (32 * b) % 2 ^ 32 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  congr 3; omega

/-- The FIRE record is readable. -/
theorem lev_fire_rd {a : IArgs T NestedArgs} {fire rt : BitVec 64} {n : Nat}
    (hra : IbRoomAcc a.S a.rt a.rl) (h1 : a.rt.toNat ≤ fire.toNat) (h2 : fire.toNat + n ≤ rt.toNat)
    (h3 : rt.toNat ≤ a.rl.toNat) : RdOK fire n := by
  refine RdOK.within_wr hra.2.2.2 ?_
  rw [BitVec.toNat_sub_of_le (by exact h1)]
  omega

/-- `base + ofNat off - base`. -/
theorem lev_off {base r : BitVec 64} {off : Nat} (hr : r = base + BitVec.ofNat 64 off) (h : off < 2 ^ 64) :
    (r - base).toNat = off := by
  rw [hr, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The `j`-th u32 of a word list, as the stepper reads it. -/
theorem lev_u32At (ws : List (BitVec 64)) (j : Nat) :
    (BitVec.setWidth 32 (ws.getD (j / 2) 0#64 >>> (8 * (4 * (j % 2))))).toNat = (u32At ws j).toNat := by
  rw [lev_u32]
  unfold u32At
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [if_pos h, h]
    simp only [lo32, BitVec.toNat_setWidth, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  · rw [if_neg (by omega), h]
    simp only [hi32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_one]

set_option maxHeartbeats 8000000 in
theorem r_lev {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T NestedArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) :
    (cuts T FR nd a R ra t).Region ((C T FR nd).Outcome 0 a R ra t) (.lev g) := by
  xenter hk
  obtain ⟨⟨hdf, hkept, h14s, h15s, hEF, hrep, hgeo, hka, hext, hφ, hext_pk, hrtf, hfrt, hroom, hfire⟩,
    ⟨hrsp, hrbx, hr12, hr13, hrbp, hdom32⟩, hrsi, hrdi, hrcx, hil, hll, hpre, hvl, hσ3, hsp, hpl, hK1, hKF⟩ := hpre
  have hok := hrep.1
  obtain ⟨hus1, hspan⟩ := viewLs_span hok.wf2 hok.arena hvl
  obtain ⟨-, hlf⟩ := viewLs_fields hok.arena hvl
  have hws : g.x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  dsimp only [Handle] at hus1 hspan
  obtain ⟨hf0, hfl, hflv, hfq, hfpins, hfw⟩ := hfire
  have hfwl : g.fw.length = (qF g.lvls + 1 + g.pins.length + 1) / 2 := hfw
  have hfrt' := hroom.le2
  have hrdF : RdOK g.fire (8 * g.fw.length) := lev_fire_rd T hEF.hracc hrtf hfrt hfrt'
  have hB : RdOK a.B (4 * g.x.img.us.length) := hka.1.2.1
  have hoA : (s.regs.rsi.toBitVec - a.B).toNat = 4 * g.us + 16 + 4 * g.i := lev_off hrsi (by omega)
  have hoF : (s.regs.rdi.toBitVec - g.fire).toNat = 8 + 4 * g.i := lev_off hrdi (by omega)
  have hrdA : RdOK s.regs.rsi.toBitVec 4 := by rw [hrsi]; exact hB.sub _ _ (by omega)
  have hrdF4 : RdOK s.regs.rdi.toBitVec 4 := by rw [hrdi]; exact hrdF.sub _ _ (by unfold qF at hfwl; omega)
  unfold MF FrM
  rw [kcells_at (B' := a.B) rfl]
  have eA : (4 * g.us + 16 + 4 * g.i) / 4 = g.us + 4 + g.i :=
    (fun u i : Nat => (by omega : (4 * u + 16 + 4 * i) / 4 = u + 4 + i)) g.us g.i
  have eA' : (4 * g.us + 16 + 4 * g.i) % 4 = 0 :=
    (fun u i : Nat => (by omega : (4 * u + 16 + 4 * i) % 4 = 0)) g.us g.i
  have eF : (8 + 4 * g.i) / 8 = (2 + g.i) / 2 := by omega
  have eF' : (8 + 4 * g.i) % 8 = 4 * ((2 + g.i) % 2) := by omega
  have hAv : (g.x.img.us.getD (g.us + 4 + g.i) 0#32).toNat = g.l[g.i] := hlf g.i hil
  have hFv : (BitVec.setWidth 32 (g.fw.getD ((2 + g.i) / 2) 0#64 >>> (8 * (4 * ((2 + g.i) % 2))))).toNat =
      g.lvls[g.i]'(by omega) := by
    rw [lev_u32At]; exact hflv g.i (by omega)
  have hrcx1 : 1 ≤ s.regs.rcx.toBitVec.toNat := by omega
  have hrcxN : (s.regs.rcx.toBitVec - 1#64).toNat = g.l.length - (g.i + 1) := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := s.regs.rcx.toBitVec.isLt; omega
  have hBs : ∀ s' : MachineData, s'.df = false → Kept t s' → s'.regs.r14 = t.regs.r14 → s'.regs.r15 = t.regs.r15 →
      Bs T nd a t s' g := fun _ q1 q2 q3 q4 =>
    ⟨q1, q2, q3, q4, hEF, hrep, hgeo, hka, hext, hφ, hext_pk, hrtf, hfrt, hroom, ⟨hf0, hfl, hflv, hfq, hfpins, hfw⟩⟩
  xnormt
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rsi.toBitVec) (w := .W32) (X86WP.Heap.MemRd.of_words32_in (a := a.B) (vs := g.x.img.us)
    (by xent) rfl (by rw [hoA, eA']) (by rw [hoA, eA]; omega)) (fun ra0 => ?_)
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rdi.toBitVec) (w := .W32) (X86WP.Heap.MemRd.of_words64_in_at (w := .W32) (a := g.fire)
    (ws := g.fw) (by xent) rfl (by rw [hoF, eF']; show 4 * ((2 + g.i) % 2) + 4 ≤ 8; omega)
    (by rw [hoF, eF]; unfold qF at hfwl; omega)) (fun rf0 => ?_)
  xrun hk
  ·
    have hne : (g.x.img.us.getD ((s.regs.rsi.toBitVec - a.B).toNat / 4) 0#32 ==
        BitVec.setWidth 32
          (g.fw.getD ((s.regs.rdi.toBitVec - g.fire).toNat / 8) 0#64 >>>
            (8 * ((s.regs.rdi.toBitVec - g.fire).toNat % 8)))) = false := by assumption
    rw [hoA, hoF, eA, eF, eF'] at hne
    have hlne : g.l ≠ g.lvls := by
      intro he
      apply beq_eq_false_iff_ne.1 hne
      apply BitVec.eq_of_toNat_eq
      rw [hAv, hFv]
      simp only [he]
    xcut (.fls g)
    · exact ⟨hBs _ (by first | rfl | exact hdf) hkept h14s h15s, hrsp, hKF hlne⟩
    · show m ⊨ MF T a t R ra g
      unfold MF FrM; rw [kcells_at (B' := a.B) rfl]; exact hm
    · show 3 * 2 ^ 64 < 10 * 2 ^ 64 + (g.l.length - g.i); omega
  ·
    have heq : g.x.img.us.getD ((s.regs.rsi.toBitVec - a.B).toNat / 4) 0#32 =
        BitVec.setWidth 32
          (g.fw.getD ((s.regs.rdi.toBitVec - g.fire).toNat / 8) 0#64 >>>
            (8 * ((s.regs.rdi.toBitVec - g.fire).toNat % 8))) := by assumption
    have hnz : (s.regs.rcx.toBitVec - 1#64 == 0#64) = false := by assumption
    rw [hoA, hoF, eA, eF, eF'] at heq
    have hli : g.l[g.i] = g.lvls[g.i]'(by omega) := by rw [← hAv, ← hFv, heq]
    have hnz' : g.l.length - (g.i + 1) ≠ 0 := by
      intro h; apply beq_eq_false_iff_ne.1 hnz; apply BitVec.eq_of_toNat_eq; rw [hrcxN, h]; rfl
    xcut (.lev {g with i := g.i + 1})
    · refine ⟨hBs _ (by first | rfl | exact hdf) hkept h14s h15s, ⟨hrsp, hrbx, hr12, hr13, hrbp, hdom32⟩, ?_, ?_, hrcxN,
        by dsimp only; omega, hll, ?_, hvl, hσ3, hsp, hpl, hK1, hKF⟩
      · show s.regs.rsi.toBitVec + 4#64 = a.B + BitVec.ofNat 64 (4 * g.us + 16 + 4 * (g.i + 1))
        rw [hrsi, BitVec.add_assoc]; congr 1
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 1 <;> omega
      · show s.regs.rdi.toBitVec + 4#64 = g.fire + BitVec.ofNat 64 (8 + 4 * (g.i + 1))
        rw [hrdi, BitVec.add_assoc]; congr 1
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 1 <;> omega
      · intro j h1 h2 hj
        dsimp only at hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact hpre j h1 h2 hj
        · subst hj; exact hli
    · show m ⊨ MF T a t R ra {g with i := g.i + 1}
      unfold MF FrM; rw [kcells_at (B' := a.B) rfl]; exact hm
    · show 10 * 2 ^ 64 + (g.l.length - (g.i + 1)) < 10 * 2 ^ 64 + (g.l.length - g.i); omega
  ·
    have heq : g.x.img.us.getD ((s.regs.rsi.toBitVec - a.B).toNat / 4) 0#32 =
        BitVec.setWidth 32
          (g.fw.getD ((s.regs.rdi.toBitVec - g.fire).toNat / 8) 0#64 >>>
            (8 * ((s.regs.rdi.toBitVec - g.fire).toNat % 8))) := by assumption
    have hz : s.regs.rcx.toBitVec - 1#64 = 0#64 := by assumption
    rw [hoA, hoF, eA, eF, eF'] at heq
    have hli : g.l[g.i] = g.lvls[g.i]'(by omega) := by rw [← hAv, ← hFv, heq]
    have hlast : g.i + 1 = g.l.length := by
      have := congrArg BitVec.toNat hz; rw [hrcxN] at this; simp at this; omega
    have hleq : g.l = g.lvls := by
      apply List.ext_getElem hll
      intro j h1 h2
      rcases Nat.lt_or_ge j g.i with hj | hj
      · exact hpre j h1 h2 hj
      · have : j = g.i := by omega
        subst this; exact hli
    xcut (.levok g)
    · exact ⟨hBs _ (by first | rfl | exact hdf) hkept h14s h15s, ⟨hrsp, hrbx, hr12, hr13, hrbp, hdom32⟩, hσ3, hsp, hpl,
        hK1 hleq⟩
    · show m ⊨ MF T a t R ra g
      unfold MF FrM; rw [kcells_at (B' := a.B) rfl]; exact hm
    · show 9 * 2 ^ 64 < 10 * 2 ^ 64 + (g.l.length - g.i); omega

/-- A give-up's memory: everything but the caller's frame becomes `anyHeap` (F7 Whnf's `end_any`). -/
theorem lev_end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem lev_step8 (c : BitVec 64) (m : Nat) (hm : 8 ≤ m) (h : m ≤ 2 ^ 64) :
    memRegion c m = memRegion c 8 ∗ memRegion (c + 8#64) (m - 8) := by
  have e : m = 8 + (m - 8) := by omega
  conv => lhs; rw [e]
  rw [memRegion_split _ 8 _ (by omega)]

/-- The buffer carved out of the stack below `r`: the stack below `b`, the three header words, the free word and
the rest. -/
theorem lev_carve {lo r b : BitVec 64} {n : Nat} (hb : b.toNat + n = r.toNat) (hlo : lo.toNat ≤ b.toNat)
    (h32 : 32 ≤ n) :
    memRegion lo (r.toNat - lo.toNat) = memRegion lo (b.toNat - lo.toNat) ∗ (memRegion b 8 ∗
      memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) (n - 32)) := by
  have hr := r.isLt
  have e1 : r.toNat - lo.toNat = (b.toNat - lo.toNat) + n := by omega
  have e2 : lo + BitVec.ofNat 64 (b.toNat - lo.toNat) = b := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e1, memRegion_split _ _ _ (by omega), e2]
  have a16 : b + 8#64 + 8#64 = b + 16#64 := by rw [BitVec.add_assoc]; rfl
  have a24 : b + 16#64 + 8#64 = b + 24#64 := by rw [BitVec.add_assoc]; rfl
  have a32 : b + 24#64 + 8#64 = b + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [lev_step8 b n (by omega) (by omega), lev_step8 (b + 8#64) (n - 8) (by omega) (by omega), a16,
    lev_step8 (b + 16#64) (n - 8 - 8) (by omega) (by omega), a24,
    lev_step8 (b + 24#64) (n - 8 - 8 - 8) (by omega) (by omega), a32,
    show n - 8 - 8 - 8 - 8 = n - 32 by omega]

/-- A count word read back: its value is the count. -/
private theorem lev_cnt_val {D : BitVec 64} {n : Nat} (h : D.toNat = n) : D = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt D.isLt]

private theorem lev_cnt_zero {D : BitVec 64} {n : Nat} (h : D.toNat = n) (hz : D = 0#64) : n = 0 := by
  rw [← h, hz]; rfl

private theorem lev_cnt_pos {D : BitVec 64} {n : Nat} (h : D.toNat = n) (hz : (D == 0#64) = false) : 0 < n := by
  rw [← h]; apply Nat.pos_of_ne_zero; intro h0
  rw [show D = 0#64 from BitVec.eq_of_toNat_eq h0] at hz; simp at hz

set_option maxHeartbeats 8000000 in
theorem r_levok {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 40 ≤ nd) (a : IArgs T NestedArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) :
    (cuts T FR nd a R ra t).Region ((C T FR nd).Outcome 0 a R ra t) (.levok g) := by
  xenter hk
  obtain ⟨⟨hdf, hkept, h14s, h15s, hEF, hrep, hgeo, hka, hext, hφ, hext_pk, hrtf, hfrt, hroom, hfire⟩,
    ⟨hrsp, hrbx, hr12, hr13, hrbp, hdom32⟩, hσ3, hsp, hpl, hK1⟩ := hpre
  obtain ⟨hf0, hfl, hflv, hfq, hfpins, hfw⟩ := hfire
  have hfwl : g.fw.length = (qF g.lvls + 1 + g.pins.length + 1) / 2 := hfw
  have hel6 : g.e.length = 6 := hEF.hel
  have hfrt' := hroom.le2
  have hrdF : RdOK s.regs.r12.toBitVec (8 * g.fw.length) := by
    rw [hr12]; exact lev_fire_rd T hEF.hracc hrtf hfrt hfrt'
  have hrde : RdOK s.regs.rbx.toBitVec (8 * g.e.length) := by rw [hrbx]; exact hEF.hrsacc
  have h14 : s.regs.r14.toBitVec = a.S := by rw [h14s]; exact hEF.h14
  have hS : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hka.1.1
  have hll32 : g.lvls.length < 2 ^ 32 := by have := (hi32 g.fw 0).isLt; omega
  have hX : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.fw.getD 0 0#64 >>> 32)) + 1#64 &&& 18446744073709551614#64) =
      BitVec.ofNat 64 (2 * ((g.lvls.length + 1) / 2)) := by
    apply BitVec.eq_of_toNat_eq
    have hm : (18446744073709551614#64).toNat = (2 ^ 63 - 1) <<< 1 := by decide
    rw [BitVec.toNat_and, hm, ConLecheX86.Prove.Store.and_mask, BitVec.toNat_add, zx64 hfl, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  have hr12q : s.regs.r12.toBitVec + BitVec.ofNat 64 (2 * ((g.lvls.length + 1) / 2)) * 4#64 + 8#64 =
      s.regs.r12.toBitVec + BitVec.ofNat 64 (4 * qF g.lvls) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; unfold qF; omega
  have hmiv : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 0))).toNat = a.a.rc.mI := by
    rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    exact hEF.hmi
  have hrpv : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 32))).toNat = a.a.rc.rP := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    exact hEF.hrp
  have hq2 : qF g.lvls % 2 = 0 := by unfold qF; omega
  have hqf : qF g.lvls / 2 < g.fw.length := by rw [hfwl]; omega
  have hfire64 : g.fire.toNat + 8 * g.fw.length < 2 ^ 64 := Nat.lt_of_le_of_lt hfrt g.rt.isLt
  have hcnt : (BitVec.setWidth 64 (BitVec.setWidth 32
      (g.fw.getD ((BitVec.ofNat 64 (4 * qF g.lvls)).toNat / 8) 0#64))).toNat = g.pins.length := by
    have e : (BitVec.ofNat 64 (4 * qF g.lvls)).toNat / 8 = qF g.lvls / 2 := by
      rw [BitVec.toNat_ofNat]; unfold qF; omega
    rw [e]
    have := hfq
    unfold u32At at this
    rw [if_pos hq2] at this
    exact zx64 this
  have hp32 : g.pins.length < 2 ^ 32 := by have := (u32At g.fw (qF g.lvls)).isLt; omega
  have hn32 : nB a.a < 2 ^ 32 := by
    unfold nB; have := (BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 0))).isLt
    have := (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 0)).isLt; rw [zx64 rfl] at hmiv; omega
  have hcx : ∀ vb : BitVec 64, vb.toNat = nB a.a →
      ((BitVec.setWidth 64 (BitVec.setWidth 32 (g.fw.getD ((BitVec.ofNat 64 (4 * qF g.lvls)).toNat / 8) 0#64)) + vb) *
        4#64 + 47#64 &&& 18446744073709551600#64) = BitVec.ofNat 64 (bsz T g a.a) := by
    intro vb hv
    apply BitVec.eq_of_toNat_eq
    rw [and_m16_toNat', BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, hcnt, hv, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold bsz; omega
  have hcx0 : (0#64 : BitVec 64).toNat = nB a.a →
      (BitVec.setWidth 64 (BitVec.setWidth 32 (g.fw.getD ((BitVec.ofNat 64 (4 * qF g.lvls)).toNat / 8) 0#64)) *
        4#64 + 47#64 &&& 18446744073709551600#64) = BitVec.ofNat 64 (bsz T g a.a) := fun h => by
    have := hcx 0#64 h; rwa [BitVec.add_zero] at this
  have hts := hEF.hneed
  have hlim := hEF.hlim
  unfold cStackSlack at hlim
  have hsrsp : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hrsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega
  have hbsz : 32 + 4 * (g.pins.length + nB a.a) ≤ bsz T g a.a ∧ bsz T g a.a % 16 = 0 ∧ bsz T g a.a < 2 ^ 40 := by
    unfold bsz; omega
  have hfa : FireAt (.nested g.lvls g.pins) g.fw := ⟨hf0, hfl, hflv, hfq, hfpins, hfw⟩
  have hBs : ∀ s' : MachineData, s'.df = false → Kept t s' → s'.regs.r14 = t.regs.r14 → s'.regs.r15 = t.regs.r15 →
      Bs T nd a t s' g := fun _ q1 q2 q3 q4 =>
    ⟨q1, q2, q3, q4, hEF, hrep, hgeo, hka, hext, hφ, hext_pk, hrtf, hfrt, hroom, hfa⟩
  unfold MF FrM KnotWords LimitCell
  rw [← hr12, ← hrbx, ← h14]
  xstep 9
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 0)) -
      BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 32))).toNat = nB a.a := by
    have hu : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 0))).ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 32))) = false := by assumption
    rw [BitVec.ult, decide_eq_false_iff_not, hmiv, hrpv] at hu
    rw [BitVec.toNat_sub, hmiv, hrpv]; unfold nB
    have := (BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 0))).isLt
    omega
  rotate_left
  have hbx : (0#64 : BitVec 64).toNat = nB a.a := by
    have hu : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 0))).ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 1 0#64 >>> 32))) = true := by assumption
    rw [BitVec.ult, decide_eq_true_iff, hmiv, hrpv] at hu
    unfold nB; show 0 = _; omega
  rotate_left
  all_goals rw [hX, hr12q]
  all_goals xrun hk
  · xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted h14s h15s (by first | rfl | exact hdf) hkept
      (lev_end_any hm (by xent))
  all_goals try (xend
                 exact ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted h14s h15s (by first | rfl | exact hdf)
                   hkept (lev_end_any hm (by xent)))
  all_goals first | rw [hcx _ hbx] at * | rw [hcx0 hbx] at *
  all_goals
    have hu1 : s.regs.rsp.toBitVec.ult a.lim = false := by assumption
    have hu2 : (s.regs.rsp.toBitVec - a.lim).ult (BitVec.ofNat 64 (bsz T g a.a)) = false := by assumption
    rw [BitVec.ult, decide_eq_false_iff_not] at hu1 hu2
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hu2
    have hroomB : RoomB T a t g := by
      unfold RoomB; have := a.lim.isLt; have := s.regs.rsp.toBitVec.isLt; omega
    have hroomB' : a.lim.toNat + 40 + bsz T g a.a ≤ t.regs.rsp.toBitVec.toNat := hroomB
    have hbpN : (bp T g a t).toNat = t.regs.rsp.toBitVec.toNat - (40 + bsz T g a.a) := by
      unfold bp; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega
    have hbeq : s.regs.rsp.toBitVec - BitVec.ofNat 64 (bsz T g a.a) = bp T g a t := by
      apply BitVec.eq_of_toNat_eq
      rw [hbpN, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := s.regs.rsp.toBitVec.isLt; omega
    obtain ⟨-, hsw0⟩ := hEF.harea.guard (slack := 40 + bsz T g a.a) (by omega)
    have hw0 : WrOK (bp T g a t) 8 := WrOK.within hsw0 (by rw [BitVec.sub_self]; simp)
    have hw8 : WrOK (bp T g a t + 8#64) 8 :=
      WrOK.within hsw0 (by rw [X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; omega)
    have hw16 : WrOK (bp T g a t + 16#64) 8 :=
      WrOK.within hsw0 (by rw [X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; omega)
    rw [hbeq, ← hrsp, lev_carve (lo := a.lo) (r := s.regs.rsp.toBitVec) (b := bp T g a t) (n := bsz T g a.a) (by rw [hbpN, hsrsp]; omega)
      (by rw [hbpN]; omega) (by omega)]
    xrun hk
    ·
      have hz : BitVec.setWidth 64
          (BitVec.setWidth 32 (g.fw.getD ((BitVec.ofNat 64 (4 * qF g.lvls)).toNat / 8) 0#64)) = 0#64 := by assumption
      have hlen0 : g.pins.length = 0 := lev_cnt_zero hcnt hz
      have hpl0 : g.pins = [] := List.length_eq_zero_iff.1 hlen0
      have hK2 : K2 T a {g with ps := [], σp := g.σ} := by
        intro b σ'' hb
        have hfull : (g.pins.mapM (@liftF RState T.I (nB a.a)) : AM RState (List Handle)) g.σ3 = .ok ([], g.σ) := by
          rw [hpl0, hσ3]; rfl
        exact hK1 b σ'' (by rw [@tailG_run RState T.I _ _ _ _ _ _ hfull]; exact hb)
      xcut (.pinsdone {g with ps := [], σp := g.σ})
      · refine ⟨hBs _ (by first | rfl | exact hdf) hkept h14s h15s, rfl, hroomB, hbx, ?_, hrbp, ?_, rfl, hK2, ?_, ?_,
          (fun _ hv => nomatch hv), hdom32⟩
        · show bp T g a t + 32#64 = bp T g a t + BitVec.ofNat 64 (32 + 4 * g.pins.length)
          rw [hlen0]
        · show ([] : List Handle).length = g.pins.length
          rw [hlen0]; rfl
        · show SpineAt g.σ3.store g.dom g.args
          rw [hσ3]; exact hsp
        · show g.σ3.store.Ext g.σ.store
          rw [hσ3]; exact Store.Ext.refl _
      · rw [hz, lev_cnt_val hr13] at hm
        show m ⊨ MB T a t R ra {g with ps := [], σp := g.σ} 0 []
        delta MB FrM BufM KnotWords LimitCell
        dsimp only
        rw [show bp T {g with ps := [], σp := g.σ} a t = bp T g a t from rfl,
          show bsz T {g with ps := [], σp := g.σ} a.a = bsz T g a.a from rfl,
          List.map_nil, pointsToWords32_nil, List.length_nil, Nat.mul_zero, Nat.add_zero, SepProp.emp_sepConj,
          ← hr12, ← hrbx, ← h14, ← hrsp]
        xsep hm
      all_goals try (show 7 * 2 ^ 64 < 9 * 2 ^ 64; omega)
    ·
      have hnz : (BitVec.setWidth 64
          (BitVec.setWidth 32 (g.fw.getD ((BitVec.ofNat 64 (4 * qF g.lvls)).toNat / 8) 0#64)) == 0#64) = false := by
        assumption
      have hpos : 0 < g.pins.length := lev_cnt_pos hcnt hnz
      xcut (.pin {g with i := 0, ps := []})
      · refine ⟨hBs _ (by first | rfl | exact hdf) hkept h14s h15s, rfl, hroomB, hbx, ?_, rfl, hrbp, hpos, rfl, ?_,
          hK1, ?_, ?_, ?_, (fun _ hv => nomatch hv), hdom32⟩
        · show s.regs.r12.toBitVec + BitVec.ofNat 64 (4 * qF g.lvls) + 4#64 =
            g.fire + BitVec.ofNat 64 (4 * (qF g.lvls + 1 + 0))
          rw [hr12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · show (@List.mapM (AM RState) _ _ _ (@liftF RState T.I (nB a.a)) (g.pins.take 0)) g.σ3 = .ok ([], g.σ)
          rw [List.take_zero, hσ3]; rfl
        · show SpineAt g.σ3.store g.dom g.args
          rw [hσ3]; exact hsp
        · show ∀ p ∈ g.pins, LiveE g.σ3.store p
          rw [hσ3]; exact hpl
        · show g.σ3.store.Ext g.σ.store
          rw [hσ3]; exact Store.Ext.refl _
      · rw [lev_cnt_val hcnt, lev_cnt_val hr13] at hm
        show m ⊨ MB T a t R ra {g with i := 0, ps := []} (g.pins.length - 0) []
        delta MB FrM BufM KnotWords LimitCell
        dsimp only
        rw [show bp T {g with i := 0, ps := []} a t = bp T g a t from rfl,
          show bsz T {g with i := 0, ps := []} a.a = bsz T g a.a from rfl,
          List.map_nil, pointsToWords32_nil, List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
          SepProp.emp_sepConj, ← hr12, ← hrbx, ← h14, ← hrsp]
        xsep hm
      all_goals try (show 8 * 2 ^ 64 + (g.pins.length - 0) < 9 * 2 ^ 64; omega)

end ConLecheX86.F2.Prove.F11.StreamNested
