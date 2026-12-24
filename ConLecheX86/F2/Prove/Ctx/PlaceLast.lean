import ConLecheX86.F2.Prove.Ctx.PlaceKid
import ConLecheX86.F2.Prove.Walk.AbsGoRBin

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.F2.Prove.Lvl.Nf (Proc KeepB wpS_callP afterP)

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK WkAcc WkPlace wkOff)

namespace ConLecheX86.F2.Prove.Ctx.Place

/-- The word of a call's frame goes back to the stack's area (variables only). -/
theorem join_lo {M M' w Ce a b c R : SepProp} (h : w ∗ M ⊢ M') : M ∗ Ce ∗ a ∗ b ∗ c ∗ w ∗ R ⊢ a ∗ b ∗ c ∗ M' ∗ (Ce ∗ R) :=
  entails_trans (Entails.of_eq (show _ = (w ∗ M) ∗ (a ∗ b ∗ c ∗ Ce ∗ R) by ac_rfl)) (entails_trans (sepConj_mono_left h) (Entails.of_eq (by ac_rfl)))

/-- `cmpl %edx, %eax; cmovbl %edx, %eax`: the larger one of two places. -/
theorem max_eq {r p : BitVec 64} (hr : r.toNat < 65536) (hp : p.toNat < 65536) :
    (BitVec.setWidth 64 (if (BitVec.setWidth 32 r).ult (BitVec.setWidth 32 p) = true then BitVec.setWidth 32 p else BitVec.setWidth 32 r)).toNat = max p.toNat r.toNat := by
  have h1 : (BitVec.setWidth 32 r).toNat = r.toNat := by rw [BitVec.toNat_setWidth]; lia
  have h2 : (BitVec.setWidth 32 p).toNat = p.toNat := by rw [BitVec.toNat_setWidth]; lia
  rw [BitVec.toNat_setWidth, BitVec.ult_eq_decide, h1, h2]
  by_cases h : r.toNat < p.toNat
  · rw [ite_eq_left (by simpa using h), h2]; lia
  · rw [ite_eq_right (by simpa using h), h1]; lia

variable [XHost]

/-- The frame's memory is a return's. -/
theorem fr_out {x : PlaceArgs} {z : BitVec 64} {y : PlaceRes} {lo : BitVec 64} {R : SepProp} {ra : Int64} {T : BitVec 64} (h : lo.toNat + 16 ≤ T.toNat) :
    FrMem x z y lo R ra T ⊢ (T ↦₆₄ ra.toBitVec) ∗ (memRegion lo (T.toNat - lo.toNat) ∗ (Cells x y ∗ R)) := sepConj_mono_right (fr_close h)

set_option maxHeartbeats 4000000 in
theorem r_last {k : Nat} (hk : XInfixAt PlaceCode.code k) (x : PlaceArgs) (hrec : (placeBelow x.e).Meets (Kraken.Labels.label! "ctx_place"))
    (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (z : BitVec 64) (c q : Nat) (y : PlaceRes) :
    (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) (.last z c q y) := by
  xenter hk
  obtain ⟨E, Fm, hax, hq, hdi, hce, hcl, hall⟩ := hpre
  have K := Fm.toKp
  have hl := Fm.lim
  have hrsp := Fm.rsp
  have hok := E.ok
  have hfr := (E.frame hl).1
  have he32 := E.e32
  have h14 : s.regs.r14.toBitVec = x.S := by rw [K.keep.2.2.1]; exact E.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [K.keep.2.2.2]; exact E.r15
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hrsp]; exact sub16 (by lia)
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome hcl
  obtain ⟨-, -, hspan, -⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv
  have hupos := Node.units_pos (Node.e v)
  have hj : s.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hupos) hspan
  have hrB := E.rdB
  rw [← h15] at hrB
  have hT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hT8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hg := E.area.guard (slack := 32) hfr
  have eg : t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 16#64 := by rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hrd, hwr⟩ := hg
  rw [eg] at hrd hwr
  have w1 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr.within (by rw [show s.regs.rsp.toBitVec - 8#64 - (s.regs.rsp.toBitVec - 16#64) = 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have r1 := RdOK.of_wr w1
  have r0 : RdOK s.regs.rsp.toBitVec 8 := hrd.within (by rw [show s.regs.rsp.toBitVec - (s.regs.rsp.toBitVec - 16#64) = 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have r8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hrd.within (by rw [show s.regs.rsp.toBitVec + 8#64 - (s.regs.rsp.toBitVec - 16#64) = 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have r16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hrd.within (by rw [show s.regs.rsp.toBitVec + 16#64 - (s.regs.rsp.toBitVec - 16#64) = 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  clear hrd hwr
  simp only [FrMem]
  rw [hT8, show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec from hrsp.symm, hT, area8 (T := s.regs.rsp.toBitVec) (by lia)]
  have hCe : Cells x y = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ CtxCells x.S x.top x.low x.ws ∗ PlaceFl x.S x.lim x.first x.left y.ser y.sers y.tab ∗ NumCells x.S (setWk x.c y.w))) := by
    rw [h15]; rfl
  rw [hCe]
  xstep 3
  ·
    have hbit : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 = 0#32 := by with_reducible assumption
    rw [hdi] at hbit
    have hcut := (ConLecheX86.F2.Prove.Walk.AbsGo.rbin_cut_iff hok hv).mp hbit
    xcut (.put z q y)
    · exact ⟨E, ⟨⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hrsp, hl, Fm.slot⟩, hax, hq, hall q (Nat.le_refl _) (Part.of_cut hok.wf hcl hcut q)⟩
    · simp only [FrMem]
      rw [hT8, show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec from hrsp.symm, hT, area8 (T := s.regs.rsp.toBitVec) (by lia), hCe]
      xsep hm
  ·
    have hbit : (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false := by with_reducible assumption
    rw [hdi] at hbit
    have hcut := ConLecheX86.F2.Prove.Walk.AbsGo.rbin_cutF hok hv hbit
    xstep 1
    refine wpS_kid (y := y) (r := 32) (c := c) (F := ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ z) ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.e) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rax.toBitVec) ∗ R)
      hrec E ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ ⟨hce, hcl⟩ hcut hdi ?_ hl (by lia) (by lia) ?_ ?_
    · show (s.regs.rsp.toBitVec - 8#64).toNat + 32 = _
      rw [sub8 (by lia)]; lia
    · rw [hCe]
      xent
    · intro y' s' K' hans
      show wpS _ _ _ _ (Satisfies (memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) ∗ _))
      have hback : (memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) ∗ Cells x y' ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ z) ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.e) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rax.toBitVec) ∗ R) ⊢
          FrMem x z y' lo R ra t.regs.rsp.toBitVec := by
        unfold FrMem
        rw [hT8, show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec from hrsp.symm, hT]
        exact join_lo (by rw [area8 (T := s.regs.rsp.toBitVec) (by lia)]; exact sepConj_mono_left (pointsTo64_memRegion _ _))
      have K'' := fun (_ : Unit) => K'
      clear K'
      simp only [afterP]
      xrun hk
      ·
        have hs : (BitVec.setWidth 32 s'.regs.rax.toBitVec).msb = false := by with_reducible assumption
        obtain ⟨K1, K2, K3, K4, K5⟩ := K'' ()
        rcases hans with h | ⟨h1, h2⟩
        · rw [sign_none h] at hs; cases hs
        have hmx := max_eq h1 (show s.regs.rax.toBitVec.toNat < 65536 by rw [hax]; exact hq)
        rw [hax] at hmx
        xcut (.put z (max q s'.regs.rax.toBitVec.toNat) y')
        · exact ⟨E, ⟨⟨K1, K2, K3, rfl, K5⟩, hrsp, hl, Fm.slot⟩, hmx, by lia, hall _ (Nat.le_max_left _ _) (h2.mono (Nat.le_max_right _ _))⟩
        · exact Satisfies.mono hback hm
      ·
        obtain ⟨K1, K2, K3, K4, K5⟩ := K'' ()
        xend
        refine out_none (y := y') E ⟨K1, K2, K3, rfl, K5⟩ ?_ rfl (Satisfies.mono (entails_trans hback (fr_out (by lia))) hm)
        show s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64
        rw [hT, BitVec.add_assoc]; rfl

end ConLecheX86.F2.Prove.Ctx.Place
