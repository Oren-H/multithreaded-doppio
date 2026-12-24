import ConLecheX86.F2.Prove.F11.G2.IsRecCuts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.IsRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.IsRec

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

def r_mem_y : Program := ⸨prog|
ib_is_rec__yes:
  movl $1, %eax
  jmp ib_is_rec__out⸩

def r_mem_n : Program := ⸨prog|
ib_is_rec__no:
  xorl %eax, %eax
ib_is_rec__out:
  movq %rbp, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

theorem r_mem_b7 : b7 = r_mem_y ++ r_mem_n := rfl

/-- The code with b7 in its two parts. -/
def r_mem_codeS : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ (r_mem_y ++ r_mem_n)

section Regions

variable [XHost] (T : TierI)

omit [XHost] in
/-- The names buffer is an owned region of `4 capN k` bytes. -/
theorem r_mem_bufR (a : IArgs T ShA) (sp : BitVec 64) (hsp : sp.toNat + 32 + 4 * capN (kk T a) ≤ 2 ^ 64) :
    Buf T a sp ⊢ memRegion (sp + 32#64) (4 * capN (kk T a)) := by
  unfold Buf
  have hl : (u32s a.a.p.memberNames).length = kk T a := by simp [u32s, BlockShape.memberNames, kk]
  have hc := k_le_cap (kk T a)
  rw [show 4 * capN (kk T a) = 4 * kk T a + 4 * (capN (kk T a) - kk T a) by lia,
    memRegion_split _ _ _ (by lia)]
  refine sepConj_mono ?_ ?_
  · have := words32_memRegion (sp + 32#64) (u32s a.a.p.memberNames) (by rw [hl]; lia)
    rwa [hl] at this
  · have e : sp + 32#64 + BitVec.ofNat 64 (4 * kk T a) = sp + BitVec.ofNat 64 (32 + 4 * kk T a) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    rw [e]; exact fun _ h => h

omit [XHost] in
/-- The stack area up to the return cell `r`: the four pushed words at `bp = r - 32`, the frame's four words at
`sp`, the names buffer, the area below `sp`. -/
theorem r_mem_area {lo sp bp r : BitVec 64} {n : Nat} (hbp : bp = r - 32#64) (hfr : sp.toNat + 32 + frF n = r.toNat)
    (hlo : lo.toNat ≤ sp.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion bp 8 ∗ (memRegion (bp + 8#64) 8 ∗ (memRegion (bp + 16#64) 8 ∗
      (memRegion (bp + 24#64) 8 ∗ (memRegion sp 8 ∗ (memRegion (sp + 8#64) 8 ∗ (memRegion (sp + 16#64) 8 ∗
        (memRegion (sp + 24#64) 8 ∗ (memRegion (sp + 32#64) (4 * capN n) ∗
          memRegion lo (sp.toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  have hfe := frF_eq n
  rw [frame4 (lo := lo) (r := r) (by lia), ← hbp]
  have e1 : r - 24#64 = bp + 8#64 := by subst hbp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 16#64 = bp + 16#64 := by subst hbp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 8#64 = bp + 24#64 := by subst hbp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hbpN : bp.toNat = sp.toNat + frF n := by
    subst hbp; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, memRegion_split_below (lo := lo) (r := bp) (n := frF n) (by lia)]
  have e4 : bp - BitVec.ofNat 64 (frF n) = sp := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e5 : bp.toNat - frF n - lo.toNat = sp.toNat - lo.toNat := by lia
  have s1 : memRegion sp (32 + 4 * capN n) = memRegion sp 32 ∗ memRegion (sp + 32#64) (4 * capN n) :=
    memRegion_split sp 32 _ (by lia)
  have s2 : memRegion sp 32 = memRegion sp 8 ∗ memRegion (sp + 8#64) 24 := memRegion_split sp 8 24 (by lia)
  have s3 : memRegion (sp + 8#64) 24 = memRegion (sp + 8#64) 8 ∗ memRegion (sp + 16#64) 16 := by
    have := memRegion_split (sp + 8#64) 8 16 (by lia)
    rw [show sp + 8#64 + BitVec.ofNat 64 8 = sp + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this; exact this
  have s4 : memRegion (sp + 16#64) 16 = memRegion (sp + 16#64) 8 ∗ memRegion (sp + 24#64) 8 := by
    have := memRegion_split (sp + 16#64) 8 8 (by lia)
    rw [show sp + 16#64 + BitVec.ofNat 64 8 = sp + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this; exact this
  rw [e4, e5, hfe, s1, s2, s3, s4]
  simp only [sepConj_assoc]

omit [XHost] in
/-- A record of the chunks taken out beside a loop head's memory. -/
theorem r_mem_take {ad : BitVec 64} {rec : List (BitVec 64)} {a : IArgs T ShA} {R : SepProp} {ra : Int64}
    {t s : MachineData} {g : G T} {c8 c16 buf : SepProp} {m : Mem 64}
    (hin : InRO a.a.R ad rec) (hm : m ⊨ Fr T a R ra t s g c8 c16 buf) :
    m ⊨ (ad ↦₆₄ᵣ* rec) ∗ Fr T a R ra t s g c8 c16 buf := by
  unfold Fr at hm ⊢
  have h1 : m ⊨ ROCells a.a.R ∗ (Top ra t s.regs.rbp.toBitVec ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (kk T a)) ∗
      c8 ∗ c16 ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ConLecheX86.Prove.F11.G2.shCtors g.hdr) ∗ buf ∗ KCells T.V a.S a.B g.x ∗
      KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R) := by xsep hm
  have h2 := take_sat hin h1
  xsep h2

omit [XHost] in
/-- The record given back. -/
theorem r_mem_give {ad : BitVec 64} {rec : List (BitVec 64)} {a : IArgs T ShA} {R : SepProp} {ra : Int64}
    {t s : MachineData} {g : G T} {c8 c16 buf : SepProp} {m : Mem 64}
    (hin : InRO a.a.R ad rec) (hm : m ⊨ (ad ↦₆₄ᵣ* rec) ∗ Fr T a R ra t s g c8 c16 buf) :
    m ⊨ Fr T a R ra t s g c8 c16 buf := by
  unfold Fr at hm ⊢
  have h1 : m ⊨ (ad ↦₆₄ᵣ* rec) ∗ (ROCells a.a.R ∗ (Top ra t s.regs.rbp.toBitVec ∗
      (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (kk T a)) ∗
      c8 ∗ c16 ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ConLecheX86.Prove.F11.G2.shCtors g.hdr) ∗ buf ∗ KCells T.V a.S a.B g.x ∗
      KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) := by xsep hm
  have h2 := give_sat hin h1
  xsep h2

theorem r_mem_code {k : Nat} (hk : XInfixAt code k) : XInfixAt r_mem_codeS k := by
  unfold r_mem_codeS; rw [← r_mem_b7]; exact hk

theorem r_mem_pf {k : Nat} (hk : XInfixAt code k) (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G T) (i : Nat) :
    (cuts T a R ra t).Region ((isRecC T).Outcome 0 a R ra t) (.mem g i) := by
  xenter hk
  obtain ⟨⟨hbp, hbp2, hfr, hlimsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep,
    hgeo, hext, hφ, hext_pk⟩, hik, hr12, hmodel⟩ := hpre
  obtain ⟨-, -, -, -, -, hlim, -, hroom⟩ := id hargs
  obtain ⟨hka, -, hRacc, harea⟩ := id hacc
  rw [hs0] at harea
  have hlim' : a.lo.toNat + 331776 ≤ a.lim.toNat := hlim
  have hfr8 := frF_mod (kk T a)
  have hfe := frF_eq (kk T a)
  have htlt := t.regs.rsp.toBitVec.isLt
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 32 + frF (kk T a)) (by lia)
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 (32 + frF (kk T a)) = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [hts] at hsr hsw
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + frF (kk T a) := by
    have := t.regs.rsp.toBitVec.isLt
    rw [hbp2, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hrbp : RdOK s.regs.rbp.toBitVec 40 := by
    have := hsr.sub (frF (kk T a)) 40 (by lia)
    rwa [← hbp2] at this
  have hrbpw : WrOK s.regs.rbp.toBitVec 40 := by
    have := hsw.sub (frF (kk T a)) 40 (by lia)
    rwa [← hbp2] at this
  have hrsp : RdOK s.regs.rsp.toBitVec 32 := hsr.within (by simp; lia)
  have hwsp : WrOK s.regs.rsp.toBitVec 32 := hsw.within (by simp; lia)
  clear hsr hsw
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
  have hhl8 : 8 < g.hdr.length := by rw [hhl]; decide
  have hk32 : kk T a < 2 ^ 32 := by
    have := (lo32 g.hdr 0).isLt; unfold ShK BlockShape.k at hK; unfold kk; lia
  delta Fr Top
  have hk' := r_mem_code hk
  xrun hk'
  case ht.h.h.h.h.h.h.h =>
    rename_i hz _
    have hiK : i = kk T a := by
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by lia)] at this
      lia
    xend
    have hres : @blockIsRec RState T.I a.a.p a.σ = .ok (false, g.σ) := by
      rw [hmodel]; exact restM_end T.I _ _ (by rw [hiK]; exact Nat.le_refl _) g.σ
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T false g.σ g.x g.φ a.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hres, rfl, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo, ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩ ?_
    · show s.regs.rbp.toBitVec + 40#64 = t.regs.rsp.toBitVec + 8#64
      rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗ ⌜a.rt = a.rt⌝ ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
      rw [pure_sepConj_of_true rfl, r_mem_area (lo := a.lo) (sp := s.regs.rsp.toBitVec)
        (bp := s.regs.rbp.toBitVec) (n := kk T a) hbp hfr (by lia)]
      rw [show t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 32#64 by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_left (r_mem_bufR T a _ (by lia)))))))) hm
      xsep hm'
  case h.hf =>
    rename_i hnz
    have hpos : i < kk T a := by
      have h0 := beq_eq_false_iff_ne.1 hnz
      rcases Nat.lt_or_ge i (kk T a) with hc | hc
      · exact hc
      · exact absurd (by rw [show kk T a - i = 0 by lia]) h0
    obtain ⟨e, heIn, hel, hname, htype, hdty, hnidx, hnct, hlps, hcs⟩ := hMs i hpos
    have heIn' : InRO a.a.R s.regs.r12.toBitVec e := by rw [hr12]; exact heIn
    have hrd : RdOK s.regs.r12.toBitVec (8 * e.length) := ro_acc hRacc heIn'
    have hel4 : 4 < e.length := by rw [hel]; decide
    refine wpS_conseq (fun m hm => r_mem_take T heIn' hm) ?_
    delta Fr Top
    xrun hk'
    have hrbx : ConLecheX86.Prove.F11.G2.shCtors g.hdr + BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 0)) * 24#64 =
        CsAddr g.hdr e 0 := by
      rw [BitVec.ushiftRight_zero]; unfold CsAddr; apply BitVec.eq_of_toNat_eq
      have := (BitVec.setWidth 32 (e.getD 2 0#64)).isLt
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, u32_toNat, lo32, ConLecheX86.Prove.F11.G2.shCtors]
      lia
    have hnC : nC T a i = (hi32 e 2).toNat := by
      unfold nC; rw [getD_of_lt hpos]; exact hnct.symm
    have hc16 : BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 32)) = BitVec.ofNat 64 (nC T a i - 0) := by
      apply BitVec.eq_of_toNat_eq
      rw [u32_toNat, BitVec.toNat_ofNat, Nat.sub_zero, hnC,
        Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    xcut (.ctor g i 0 e)
    · refine ⟨⟨hbp, hbp2, hfr, hlimsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep,
        hgeo, hext, hφ, hext_pk⟩, hpos, hr12, ⟨heIn, hel, hnC.symm, ?_⟩, Nat.zero_le _, hrbx, ?_⟩
      · show ∀ j (hj : j < (a.a.p.members.getD i default).ctors.length),
          CsIn a.a.R a.a.b (CsAddr g.hdr e j) ((a.a.p.members.getD i default).ctors[j])
        rw [getD_of_lt hpos]; exact hcs
      · rw [hmodel, restM_step T.I a.a.p i hpos]
    · rw [hc16] at hm
      refine r_mem_give T heIn' ?_
      delta Fr Top
      dsimp only
      xnormt
      xsep hm
    · show (kk T a - i - 1) * 2 ^ 70 + (nC T a i - 0) * 2 ^ 34 + (2 ^ 34 - 1) < (kk T a - i) * 2 ^ 70
      have := (hi32 e 2).isLt
      have h1 : kk T a - i = (kk T a - i - 1) + 1 := by lia
      rw [h1, Nat.add_mul, hnC]
      lia

end Regions

end ConLecheX86.F2.Prove.F11.G2.IsRec
