import ConLecheX86.F2.Prove.F11.Iota.ParamsOkIStep
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.ParamsOkI

open_if_ns ConLecheX86.Prove.F11 ConLecheX86.Prove.F1.Decl
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Blk
open ConLecheX86.F2.Prove.F11.Iota.RecOf (tag_v fields_v span_e tag8n ne8 unit32n)

variable [XHost] (T : TierI) (nd : Nat)

set_option maxHeartbeats 4000000 in
theorem r_tele {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.ParamsOk.code k) (a : IArgs T RbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (i n cur F : Nat) (ty : Handle) :
    (cuts T nd a R ra t).Region ((paramsOkIC32 T nd).Outcome 0 a R ra t) (.tele i n cur F ty) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hargsT, haccT, hb, hsi⟩, hr9, hiT, hr8, hcx, hmod, hdx, hax, hlc, hF, hnF,
    hci, hdone⟩ := hpre
  obtain ⟨h14, h15, ⟨hregs, ho32⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargsT
  obtain ⟨hka, hra, ⟨hbacc, hSacc⟩, harea⟩ := id haccT
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have har := hrep.1.arena
  have hc32 : @LT.lt Nat instLTNat cur (2 ^ 32) := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlc
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlc
  have h1 := ConLecheX86.Prove.F11.WalkPureAux.one_le hwf hv
  obtain ⟨F1, rfl⟩ : ∃ F1, F = F1 + 1 := ⟨F - 1, by omega⟩
  have hT8 := tag8n (us := a.x.img.us) hax (tag_v har hv)
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15', h15]
  have hBw : WrOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := by rw [hB']; exact hka.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := RdOK.of_wr hBw
  have hlen := har.len
  have hj : s.regs.rax.toBitVec.toNat + 3 ≤ a.x.img.us.length := by
    have h3 : cur + 3 ≤ a.x.img.us.length := ConLecheX86.F2.Prove.F7.viewE_span hrep.1 hv
    omega
  have hnT := hb.nT
  have hsr8 : RdOK s.regs.rsp.toBitVec 8 := by
    obtain ⟨hsr, -⟩ := harea.guard (slack := 0) (by omega)
    rw [hsp]; simpa using hsr
  have htop := hb.top
  have hbnd := hb.bnd
  obtain ⟨cv, caps, hcv, rfl⟩ := hci
  rw [show (paramsOkIC32 T nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← hB']
  by_cases hpi : ∃ t1 b, v = .forallE t1 b
  · obtain ⟨t1, b, rfl⟩ := hpi
    replace hT8 : BitVec.setWidth 8 (a.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 7#8 := hT8
    have hf := (fields_v har hv).2
    replace hf : a.x.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 b := hf
    obtain ⟨⟨hlt, ht3⟩, hlb, hb3⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hv
    have ht32 : t1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlt
    have hb32 : b < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlb
    have hn64 : n + 1 < 2 ^ 64 := by unfold coreWalkFuel at hnF; omega
    have hb3' := hb3
    simp only [Handle] at hb3'
    have hbF : @LT.lt Nat _ b (3 * F1) := by omega
    have hbc : @LT.lt Nat _ b cur := by omega
    xrun hk
    xcut (.tele i (n + 1) b F1 cv.type)
    case pre =>
      refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, hargsT, haccT, hb, hsi⟩, hr9, hiT, hr8, hcx,
        hmod, ?_, ?_, hlb, hbF, by omega, ⟨cv, caps, hcv, rfl⟩, TDone.pi T hdone hv⟩
      · show (s.regs.rdx.toBitVec + 1#64).toNat = n + 1
        rw [BitVec.toNat_add, hdx]; simp only [BitVec.toNat_ofNat]; omega
      · exact unit32n 2 hax hf hb32
    case mem =>
      rw [show (paramsOkIC32 T nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← hB']
      xsep hm
    case meas =>
      show (a.a.nT - i - 1) * 2 ^ 33 + 2 ^ 17 + 1 + b < (a.a.nT - i - 1) * 2 ^ 33 + 2 ^ 17 + 1 + cur
      omega
  · have hne : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 7 := by
      intro h; apply hpi; cases v <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢
    have hT : BitVec.setWidth 8 (a.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) ≠ 7#8 :=
      ne8 hT8 7 ⟨hne, by cases v <;> simp only [ConLecheX86.Prove.Store.tagOf] <;> omega, by decide⟩
    by_cases hso : ∃ u, v = .sort u
    · obtain ⟨u, rfl⟩ := hso
      replace hT8 : BitVec.setWidth 8 (a.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 3#8 := hT8
      have hpst := TDone.sort T hdone hv
      by_cases hlt : n < a.a.nPd
      · have hult : s.regs.rdx.toBitVec.ult s.regs.rsi.toBitVec = true := by
          simpa [BitVec.ult, hdx, hsi] using hlt
        xrun hk
        case ht.h.h =>
          xend
          refine ret_ok T nd false (MAt.ty_no T hmod hcv hpst hlt) ?_ hdf ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept
            rfl hrep hka hroom ?_
          · rw [hsp]
          · have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
            rw [hsp] at hm'
            simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
            rw [← hB']
            xsep hm'
        case ht.h.hf.h.hf.h.h =>
          have hx := ‹s.regs.rdx.toBitVec.ult s.regs.rsi.toBitVec = false›
          rw [hult] at hx; cases hx
      · have hult : s.regs.rdx.toBitVec.ult s.regs.rsi.toBitVec = false := by
          simpa [BitVec.ult, hdx, hsi] using hlt
        xrun hk
        case ht.h.h =>
          have hx := ‹s.regs.rdx.toBitVec.ult s.regs.rsi.toBitVec = true›
          rw [hult] at hx; cases hx
        xcut (.types (i + 1))
        case pre =>
          refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, hargsT, haccT, hb, hsi⟩, hr9, by omega, ?_, ?_,
            MAt.ty_some T hmod hcv hpst (by omega)⟩
          · show (s.regs.r8.toBitVec + 32#64).toNat = a.a.b.bb.toNat + 8 * (a.a.o + 1 + 4 * (i + 1))
            rw [BitVec.toNat_add, hr8]; simp only [BitVec.toNat_ofNat]; omega
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat = a.a.nT - (i + 1)
            simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        case mem =>
          rw [show (paramsOkIC32 T nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
            IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
            memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
          simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← hB']
          xsep hm
        case meas =>
          show (a.a.nT - (i + 1)) * 2 ^ 33 + 2 ^ 17 < (a.a.nT - i - 1) * 2 ^ 33 + 2 ^ 17 + 1 + cur
          omega
    · have hne3 : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 3 := by
        intro h; apply hso; cases v <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢
      have hT3 : BitVec.setWidth 8 (a.x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) ≠ 3#8 :=
        ne8 hT8 3 ⟨hne3, by cases v <;> simp only [ConLecheX86.Prove.Store.tagOf] <;> omega, by decide⟩
      have hpst := TDone.other T hdone hv hne hne3
      xrun hk
      xcut (.types (i + 1))
      case pre =>
        refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, hargsT, haccT, hb, hsi⟩, hr9, by omega, ?_, ?_,
          MAt.ty_none T hmod hcv hpst⟩
        · show (s.regs.r8.toBitVec + 32#64).toNat = a.a.b.bb.toNat + 8 * (a.a.o + 1 + 4 * (i + 1))
          rw [BitVec.toNat_add, hr8]; simp only [BitVec.toNat_ofNat]; omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat = a.a.nT - (i + 1)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      case mem =>
        rw [show (paramsOkIC32 T nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
          IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) ∗ ((a.a.S + 1112#64) ↦₆₄ᵣ a.a.b.bb)) ∗
          memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
        simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [← hB']
        xsep hm
      case meas =>
        show (a.a.nT - (i + 1)) * 2 ^ 33 + 2 ^ 17 < (a.a.nT - i - 1) * 2 ^ 33 + 2 ^ 17 + 1 + cur
        omega

end ConLecheX86.F2.Prove.F11.Iota.ParamsOkI
