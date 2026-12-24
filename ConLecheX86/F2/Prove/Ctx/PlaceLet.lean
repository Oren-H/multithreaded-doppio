import ConLecheX86.F2.Prove.Ctx.PlaceLast

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.F2.Prove.Lvl.Nf (Proc KeepB wpS_callP afterP)

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK WkAcc WkPlace wkOff)

namespace ConLecheX86.F2.Prove.Ctx.Place

/-- What the image says of a let: its three parts, with the units where they stand. -/
structure LetParts (x : PlaceArgs) (T v b : Nat) : Prop where
  uT : x.img.us.getD (x.e + 2) 0#32 = BitVec.ofNat 32 T
  uv : x.img.us.getD (x.e + 3) 0#32 = BitVec.ofNat 32 v
  ub : x.img.us.getD (x.e + 6) 0#32 = BitVec.ofNat 32 b
  len : x.e + 8 ≤ x.img.us.length
  kT : Kid x T
  kv : Kid x v
  kb : Kid x b

theorem letParts {x : PlaceArgs} (hok : StoreImgOK2 x.st x.img) {T v b : Nat} (hv : x.st.viewE? x.e = some (.letE T v b)) : LetParts x T v b := by
  obtain ⟨-, hfo, hsp, h32⟩ := ConLecheX86.F2.Prove.Walk.AbsGo.node_words hok hv
  have hwf := hok.wf
  have hkl := fun c (hc : c ∈ (Node.e (.letE T v b)).kids) => Store.WF.kids_lt hwf (ConLecheX86.Link.node?_of_viewE hv) c hc
  obtain ⟨d1, d2, d3⟩ := ConLecheX86.Prove.Walk.kids_letE hwf hv
  have l1 := hkl T (by simp [Node.kids])
  exact ⟨unit_lo hfo.1, unit_hi hfo.1 (Nat.lt_trans l1 h32), unit_lo hfo.2, hsp, ⟨l1, d1⟩, ⟨hkl v (by simp [Node.kids]), d2⟩, ⟨hkl b (by simp [Node.kids]), d3⟩⟩

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_letB {k : Nat} (hk : XInfixAt PlaceCode.code k) (x : PlaceArgs) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (z : BitVec 64) (q : Nat) (y : PlaceRes) :
    (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) (.letB z q y) := by
  xenter hk
  obtain ⟨E, Fm, hax, hq, T, v, b, hv, hpT, hpv⟩ := hpre
  have K := Fm.toKp
  have hl := Fm.lim
  have hrsp := Fm.rsp
  have hok := E.ok
  have hfr := (E.frame hl).1
  have he32 := E.e32
  have h14 : s.regs.r14.toBitVec = x.S := by rw [K.keep.2.2.1]; exact E.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [K.keep.2.2.2]; exact E.r15
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hrsp]; exact sub16 (by lia)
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
  have L := letParts hok hv
  have hen : (BitVec.ofNat 64 x.e).toNat = x.e := by rw [BitVec.toNat_ofNat]; lia
  have hlen := L.len
  have hj : (BitVec.ofNat 64 x.e).toNat + 6 < x.img.us.length := by lia
  have hub : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.ofNat 64 x.e).toNat + 6) 0#32)).toNat = b := by rw [hen]; exact unit64 L.ub (Nat.lt_trans L.kb.lt he32)
  simp only [FrMem]
  rw [hT8, show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec from hrsp.symm, hT]
  have hCe : Cells x y = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ CtxCells x.S x.top x.low x.ws ∗ PlaceFl x.S x.lim x.first x.left y.ser y.sers y.tab ∗ NumCells x.S (setWk x.c y.w))) := by
    rw [h15]; rfl
  rw [hCe]
  xrun hk
  xcut (.last z b q y)
  · exact ⟨E, ⟨⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hrsp, hl, Fm.slot⟩, hax, hq, hub, L.kb.lt, L.kb.live, fun q' h h' => Part.letE hok.wf hv (hpT.mono h) (hpv.mono h) h'⟩
  · simp only [FrMem]
    rw [hT8, show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec from hrsp.symm, hT, hCe]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_letV {k : Nat} (hk : XInfixAt PlaceCode.code k) (x : PlaceArgs) (hrec : (placeBelow x.e).Meets (Kraken.Labels.label! "ctx_place"))
    (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (z : BitVec 64) (q : Nat) (y : PlaceRes) :
    (cuts x lo R ra t).Region (ctxPlaceP.Out x lo R ra t) (.letV z q y) := by
  xenter hk
  obtain ⟨E, Fm, hax, hq, T, v, b, hv, hpT⟩ := hpre
  have K := Fm.toKp
  have hl := Fm.lim
  have hrsp := Fm.rsp
  have hok := E.ok
  have hfr := (E.frame hl).1
  have he32 := E.e32
  have h14 : s.regs.r14.toBitVec = x.S := by rw [K.keep.2.2.1]; exact E.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [K.keep.2.2.2]; exact E.r15
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hrsp]; exact sub16 (by lia)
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
  have L := letParts hok hv
  have hen : (BitVec.ofNat 64 x.e).toNat = x.e := by rw [BitVec.toNat_ofNat]; lia
  have hlen := L.len
  have hvl := L.kv.lt
  have hj : (BitVec.ofNat 64 x.e).toNat + 3 < x.img.us.length := by lia
  have huv : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.ofNat 64 x.e).toNat + 3) 0#32)).toNat = v := by rw [hen]; exact unit64 L.uv (Nat.lt_trans hvl he32)
  obtain ⟨vn, hvn⟩ := ConLecheX86.Prove.Walk.view_of_isSome L.kv.live
  simp only [FrMem]
  rw [hT8, show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec from hrsp.symm, hT, area8 (T := s.regs.rsp.toBitVec) (by lia)]
  have hCe : Cells x y = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ CtxCells x.S x.top x.low x.ws ∗ PlaceFl x.S x.lim x.first x.left y.ser y.sers y.tab ∗ NumCells x.S (setWk x.c y.w))) := by
    rw [h15]; rfl
  rw [hCe]
  xstep 3
  obtain ⟨V, hV⟩ : ∃ V, BitVec.setWidth 64 (x.img.us.getD ((BitVec.ofNat 64 x.e).toNat + 3) 0#32) = V := ⟨_, rfl⟩
  rw [hV] at huv ⊢
  clear hV
  have hjv : V.toNat < x.img.us.length := by lia
  xstep 2
  ·
    have hbit : x.img.us.getD V.toNat 0#32 &&& 256#32 = 0#32 := by with_reducible assumption
    rw [huv] at hbit
    have hcut := (ConLecheX86.F2.Prove.Walk.AbsGo.rbin_cut_iff hok hvn).mp hbit
    xcut (.letB z q y)
    · exact ⟨E, ⟨⟨K.keep, K.r12, K.r13, K.df, K.tab⟩, hrsp, hl, Fm.slot⟩, hax, hq, T, v, b, hv, hpT, Part.of_cut hok.wf L.kv.live hcut q⟩
    · simp only [FrMem]
      rw [hT8, show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec from hrsp.symm, hT, area8 (T := s.regs.rsp.toBitVec) (by lia), hCe]
      xsep hm
  ·
    have hbit : (x.img.us.getD V.toNat 0#32 &&& 256#32 == 0#32) = false := by with_reducible assumption
    rw [huv] at hbit
    have hcut := ConLecheX86.F2.Prove.Walk.AbsGo.rbin_cutF hok hvn hbit
    xstep 1
    refine wpS_kid (y := y) (r := 32) (c := v) (F := ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ z) ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 x.e) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rax.toBitVec) ∗ R)
      hrec E ⟨K.keep, K.r12, K.r13, K.df, K.tab⟩ L.kv hcut huv ?_ hl (by lia) (by lia) ?_ ?_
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
        xcut (.letB z (max q s'.regs.rax.toBitVec.toNat) y')
        · exact ⟨E, ⟨⟨K1, K2, K3, rfl, K5⟩, hrsp, hl, Fm.slot⟩, hmx, by lia, T, v, b, hv, hpT.mono (Nat.le_max_left _ _), h2.mono (Nat.le_max_right _ _)⟩
        · exact Satisfies.mono hback hm
      ·
        obtain ⟨K1, K2, K3, K4, K5⟩ := K'' ()
        xend
        refine out_none (y := y') E ⟨K1, K2, K3, rfl, K5⟩ ?_ rfl (Satisfies.mono (entails_trans hback (fr_out (by lia))) hm)
        show s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64
        rw [hT, BitVec.add_assoc]; rfl

end ConLecheX86.F2.Prove.Ctx.Place
