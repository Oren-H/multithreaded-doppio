import ConLecheX86.F2.Prove.F7.LitMajorLimb2
import ConLecheX86.F2.Prove.F7.LitMajorMeets2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Store.BigPlace (limb0 place_l room_l)
open ConLecheX86.F2.Prove.Nat.View (limbsAt limbsAt_length arena_limbs arena_put putUs)

namespace ConLecheX86.F2.Prove.F7.LitMajor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
/-- The words that stand at the place, put there, change nothing. -/
theorem kcells_same (x : KArgs V HD) (x' : KImg V) {k : Nat} (h : limb0 x'.img + 2 * k ≤ x'.img.us.length) :
    KCells V x.S x.B (x'.putAt (limbsAt x'.img.us (limb0 x'.img) k)) = KCells V x.S x.B x' := by
  rw [kcells_us, kcells_us]
  show ((X86WP.Heap.pointsToWords32 x.B (putUs x'.img.us (limb0 x'.img) (limbsAt x'.img.us (limb0 x'.img) k))) ∗ KRest V x x') = _
  rw [arena_put x.B x'.img.us (limb0 x'.img) _ (by rw [limbsAt_length]; exact h), limbsAt_length, ← arena_limbs x.B x'.img.us (limb0 x'.img) k h]

theorem inv_zero {V : KView} (g : LG V) : Inv g 0 1 := by
  unfold Inv
  rw [List.take_zero, List.take_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]

set_option maxHeartbeats 8000000 in
theorem r_big {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG V) :
    (cuts V K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.litMajorC V K n).Outcome 0 x R ra t) (.big g) := by
  xenter hk
  obtain ⟨hsp, hbx, hLC⟩ := hpre
  obtain ⟨⟨hdf, hkept, h13, h14, h15⟩, hEF, hv, hbig, hb1, hrep, hG, hX, hΦ, hX_pk, htop, hlimbs⟩ := id hLC
  obtain ⟨hS14, hS15, hal, hφn, hφt, hlim, hacc, harea, hge, hi32⟩ := id hEF
  replace hi32 : @LT.lt Nat _ x.a.i (2 ^ 32) := hi32
  have hok := hrep.1
  have hv1 : g.σ.store.viewE? x.a.i = some (.natLit g.v) := hX.viewE? hv
  obtain ⟨hw1, hw4, -, -⟩ := big_facts hok (V.payload hrep.2.1) hv1 hbig
  obtain ⟨hk2, -⟩ := limbs_big hbig
  have e14 : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS14
  have e15 : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hS15
  have hlen := hok.arena.len
  have h1 := hok.wf2.top_le
  have h2 := hok.wf2.cap_le
  have hit := hok.top
  have hlm : g.x.img.limit = g.x.img.us.length := hok.limit.trans hlen.symm
  have hacc' := hacc.of_geom hG
  have hB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := e15 ▸ hacc'.1.2.1
  have hSw : WrOK s.regs.r14.toBitVec 4096 := e14 ▸ hacc'.1.1
  have hsl : cStackSlack = 331776 := rfl
  have hT := t.regs.rsp.toBitVec.isLt
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hu2 : g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 (x.a.i + 6) := by rw [hbx]; exact u64_lo hw1 (by omega)
  have hbx3 : s.regs.rbx.toBitVec.toNat + 3 < g.x.img.us.length := by rw [hbx]; omega
  simp only [FM, KCells, StoreCells2]
  rw [← e15, ← e14]
  xstep 2
  rw [hu2, zx64_ofNat (by omega)]
  have hq6 : (BitVec.ofNat 64 (x.a.i + 6)).toNat = x.a.i + 6 := by simp only [BitVec.toNat_ofNat]; omega
  have hq7 : (BitVec.ofNat 64 (x.a.i + 6)).toNat + 3 < g.x.img.us.length := by rw [hq6]; omega
  xstep 1
  rw [hq6, show x.a.i + 6 + 2 = x.a.i + 8 from rfl, hw4]
  xstep 4
  rw [place_l (by omega)]
  have hdi0 : s.regs.r15.toBitVec + BitVec.ofNat 64 (x.a.i + 6) * 4#64 + 16#64 = x.B + BitVec.ofNat 64 (4 * (x.a.i + 10)) := by
    rw [e15]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hk32 : limbs g.v < 2 ^ 32 := by omega
  xrun hk
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept (by xabsorb2 hm)
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept (by xabsorb2 hm)
  ·
    rename_i hg1 hg2 _
    have hrcx : (BitVec.ofNat 64 (limbs g.v) * 8#64 + 15#64 &&& 18446744073709551600#64) = BitVec.ofNat 64 (16 * ((8 * limbs g.v + 15) / 16)) := by
      apply BitVec.eq_of_toNat_eq
      rw [mask16]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
    rw [hrcx] at hg2 ⊢
    have hg1' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg1; exact hg1
    have hg2' : 16 * ((8 * limbs g.v + 15) / 16) ≤ s.regs.rsp.toBitVec.toNat - x.lim.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at hg2
      omega
    have hcr : 16 * ((8 * limbs g.v + 15) / 16) ≤ s.regs.rsp.toBitVec.toNat := Nat.le_trans hg2' (Nat.sub_le _ _)
    have hsn : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (16 * ((8 * limbs g.v + 15) / 16))).toNat = s.regs.rsp.toBitVec.toNat - 16 * ((8 * limbs g.v + 15) / 16) := by
      clear hg2'
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    refine exit_cut_ex (fun b : {b : List (BitVec 64) // b.length = limbs g.v} => Cut.borrow ⟨g.σ, g.x, g.φ, g.v, false, b.1⟩ 0) (fun _ => rfl) (fun m0 hm0 => ?_)
    have hsplit := split_buf (lo := x.lo) (r := s.regs.rsp.toBitVec) (k := limbs g.v) (c := 16 * ((8 * limbs g.v + 15) / 16)) (by omega) (by omega)
    have hm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hsplit))) hm0
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm1
    obtain ⟨buf, hm2⟩ := sat_ex hm1
    refine ⟨buf, ?_, ?_, ?_⟩
    · exact ⟨⟨⟨hsp, hbx, hq6⟩, ⟨⟨by first | rfl | exact hdf, hkept, h13, h14, h15⟩, hEF, hv, hbig, hb1, hrep, hG, hX, hΦ, hX_pk, htop, hlimbs⟩, rfl,
        ⟨rfl, by show (s.regs.rsp.toBitVec - _).toNat + 16 * ((8 * limbs g.v + 15) / 16) = s.regs.rsp.toBitVec.toNat; rw [hsn]; omega, by show _ ≤ (s.regs.rsp.toBitVec - _).toNat; rw [hsn]; omega⟩, buf.2⟩,
        hdi0, by first | rfl | trivial, by show 0 < limbs g.v; omega, inv_zero _⟩
    · dsimp only [cuts, LMem]
      simp only [KCells, StoreCells2]
      rw [← e15, ← e14]
      xsep hm2
    · show 2 * (limbs g.v - 0) + 2 < 2 ^ 64 + 1
      omega
  ·
    rename_i hc _
    have hroom : limb0 g.x.img + 2 * limbs g.v ≤ g.x.img.limit := room_l (by unfold limb0; omega) (by omega) (by omega) hc
    xcut (.borrow ⟨g.σ, g.x, g.φ, g.v, true, limbsAt g.x.img.us (limb0 g.x.img) (limbs g.v)⟩ 0)
    · exact ⟨⟨⟨hsp, hbx, hq6⟩, ⟨⟨by first | rfl | exact hdf, hkept, h13, h14, h15⟩, hEF, hv, hbig, hb1, hrep, hG, hX, hΦ, hX_pk, htop, hlimbs⟩, rfl,
        ⟨by show s.regs.r15.toBitVec + _ = _; rw [e15]; rfl, by rw [← hlm]; exact hroom, rfl⟩, limbsAt_length _ _ _⟩,
        hdi0, by first | rfl | trivial, by show 0 < limbs g.v; omega, inv_zero _⟩
    · dsimp only [LMem, FM]
      rw [kcells_same V x g.x (by rw [← hlm]; exact hroom)]
      simp only [KCells, StoreCells2]
      rw [← e15, ← e14]
      xsep hm
    · show 2 * (limbs g.v - 0) + 2 < 2 ^ 64 + 1
      omega

end Region

end ConLecheX86.F2.Prove.F7.LitMajor
