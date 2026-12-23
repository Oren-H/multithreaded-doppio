import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.OpenPisCut
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G0.OpenCallees
import ConLecheX86.F2.Prove.F11.G0.OpenModel
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Link2WF2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc IbList round8)
open ConLecheX86.F2.Prove.F11.G0.OpenModel
open ConLecheX86.Prove.F11.G0.OpenModel (run_bind tag_run view_run mapM_some lt32_of_view view_of_decode)
open ConLecheX86.F2.Prove.F11.G0.OpenPisCut
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)
open ConLecheX86.F2.Prove.F11.G0.Strip (none_mem room_ge split4 cells32_length iblist_snoc low32_toNat nat_le3)

namespace ConLecheX86.F2.Prove.F11.G0.OpenPisLoop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

open ConLecheX86.F2.Prove.F11.G0.OpenPisCode (code)

variable [XHost]

/-! ## Small facts -/

omit [XHost] in
theorem tag8 {n : Nat} (w : BitVec n) : (BitVec.setWidth 8 w).toNat = w.toNat % 256 := by
  simp only [BitVec.toNat_setWidth, Nat.reducePow]

omit [XHost] in
theorem pi_of_tag7 {v : NodeE} (h : ConLecheX86.Prove.Store.tagOf (.e v) = 7) : ∃ ty b, v = .forallE ty b := by
  cases v with
  | forallE ty b => exact ⟨ty, b, rfl⟩
  | _ => cases h

omit [XHost] in
theorem tagV_ne {v : NodeE} (h : ∀ ty b, v ≠ .forallE ty b) : Link.Ind.Facts.ExprOpsAux.tagV v ≠ .forallE := by
  cases v with
  | forallE ty b => exact absurd rfl (h ty b)
  | _ => intro he; cases he

omit [XHost] in
/-- An expression node takes 3 units or more. -/
theorem units_e_ge (v : NodeE) : 3 ≤ (Node.e v).units :=
  Nat.le_trans (ConLecheX86.Prove.F11.words_e_ge v) (Node.words_le_units _)

omit [XHost] in
/-- The domain unit `h + 1` (`movl 4(%r15,%rbx,4), %edi`), zero-extended. -/
theorem lo32 {us : List (BitVec 32)} {h a : Nat} (hf : us.getD (h + 1) 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    BitVec.setWidth 32 (us.getD (h + 1) 0#32 >>> 0) = BitVec.ofNat 32 a := by
  rw [show (0#32 : BitVec 32) = 0 from rfl, hf]
  simp

omit [XHost] in
/-- The body unit `h + 2` (`movl 8(%r15,%rbx,4), %ebx`), zero-extended. -/
theorem hi32 {us : List (BitVec 32)} {h b : Nat} (hf : us.getD (h + 2) 0 = BitVec.ofNat 32 b) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (us.getD (h + 2) 0#32 >>> 0))).toNat = b := by
  rw [show (0#32 : BitVec 32) = 0 from rfl, hf]
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem w64_of32 {a : Nat} (ha : a < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat = a := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]

omit [XHost] in
theorem ofNat32_toNat (r : BitVec 64) : BitVec.ofNat 32 r.toNat = BitVec.setWidth 32 r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

section Forms

variable {σ : Type} [IndCtx σ] {W : SView}

omit [XHost] in
theorem lmem_eq (x : OArgs σ W) (t : MachineData) (wi : W.Img) (as : List Handle) (r : BitVec 64) :
    LMem x t wi as r =
      ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (W.arena wi)) ∗ W.rest t.regs.r15.toBitVec t.regs.r14.toBitVec wi ∗
        ((t.regs.r14.toBitVec + 936#64) ↦₆₄ x.base) ∗ ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗
        ((t.regs.r14.toBitVec + 952#64) ↦₆₄ x.lim) ∗ IbList x.top (cells32 as) ∗
        memRegion (x.top + BitVec.ofNat 64 (4 * as.length))
          (x.lim.toNat - (x.top + BitVec.ofNat 64 (4 * as.length)).toNat) ∗
        memRegion x.lo (r.toNat - x.lo.toNat)) := rfl

theorem il_pre (x : ILArgs σ W) (t : MachineData) : (instListWC σ W).pre x t =
    W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.wi ∗ IbList x.p x.vs ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) := rfl

theorem fv_pre (x : WArgs σ W) (t : MachineData) : (mkFVarWC σ W).pre x t =
    W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.wi ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) :=
  rfl

end Forms

/-! ## `Store.WF2` through the two callees' model steps -/

/-- `inst_list`'s model step keeps `Store.WF2`. -/
def IlWF2 (σ : Type) [IndCtx σ] : Prop :=
  ∀ {s s' : σ} {x r : Handle} {as : List Handle}, (IndCtx.store s).WF2 → ((IndCtx.store s).viewE? x).isSome →
    (∀ a ∈ as, ((IndCtx.store s).decodeE a).isSome) →
    (instantiateListFastShF2 coreWalkFuel x as.toArray 0 : AM σ Handle) s = .ok (r, s') → (IndCtx.store s').WF2

/-- `st_mk_fvar`'s model step keeps `Store.WF2`: an fvar node is of a fixed kind (`internC2_fixed`), and its intern
keeps `WF2` (`mkFVar2_spec_WF2`). -/
theorem fv_wf2 {σ : Type} [IndCtx σ] [Link.Ind.IndLaw σ] {s s' : σ} {k ty h : Nat}
    (hwf : (IndCtx.store s).WF2) (hty : ((IndCtx.store s).viewE? ty).isSome)
    (hrun : (internFVarEF2 k ty : AM σ Handle) s = .ok (h, s')) : (IndCtx.store s').WF2 := by
  obtain ⟨st', hi, rfl⟩ := ConLecheX86.Link.Ind.Facts.ExprOpsAux.intern_okF2 (v := .e (.fvar k ty)) hrun
  rw [(ConLecheX86.Link.Ind.hI (σ := σ)).store_set]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hty
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 (Link.decodeE_isSome_of_view hwf.toWF hv)
  exact (ConLecheX86.Link.mkFVar2_spec_WF2 hwf hT hi).1

/-! ## The loop region -/

set_option maxHeartbeats 16000000 in
theorem r_loop (σ : Type) [IndCtx σ] [Link.Ind.IndLaw σ] (W : SView) (hIL : IlWF2 σ) : LoopRegion σ W := by
  intro k hk hil hfv x R ra t sm wi as
  xenter hk
  obtain ⟨hT, hal, h14, h15, hdf, hkept, hbp, h12, h13, hv, hmod, hok, hwf, hWa, hlok, has, hidx, htl, hrok,
    hrA, hacc, hsa, hneed, hr48, hw48⟩ := hpre
  have hacc0 := hacc
  have hrA0 := hrA
  obtain ⟨hr936, hw944, hr952, hwroom⟩ := hacc
  rw [lmem_eq] at hmem ⊢
  rw [← h14, ← h15]
  rw [← h15] at hrA
  rw [← h14] at hr936 hw944 hr952
  have har := W.ok_arena _ _ hok
  obtain ⟨v, hvv⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨h1, hspan⟩ := F2.Prove.F11.viewE_span hwf har hvv
  have htag := F2.Prove.F11.viewE_tag har hvv
  have hw3 := units_e_ge v
  have hj : s.regs.rbx.toBitVec.toNat + 2 < (W.arena wi).length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide) hw3) _) hspan
  have hj0 : s.regs.rbx.toBitVec.toNat < (W.arena wi).length := by omega
  have hrB : RdOK s.regs.r15.toBitVec (4 * (W.arena wi).length) := hrA
  have hh32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := lt32_of_view hwf.toWF hv
  have hL := x.lim.isLt
  have hTl := s.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have e := congrArg BitVec.toNat hT
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    omega
  have hidx' : as.length = 0 ∨ t.regs.rdx.toBitVec.toNat + as.length ≤ 2 ^ 32 :=
    hidx.imp (fun h => by rw [h]; rfl) id
  have hrdxL := t.regs.rdx.toBitVec.isLt
  have hpp : (x.top + BitVec.ofNat 64 (4 * as.length)).toNat = x.top.toNat + 4 * as.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hret : RdOK (s.regs.rsp.toBitVec + 40#64) 8 :=
    RdOK.within_wr hsa.2.2 (by rw [← hT, BitVec.toNat_sub]; have := hsa.1; omega)
  rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega)]
  xrun hk
  ·
    have h0 : s.regs.rbp.toBitVec = 0#64 := by assumption
    xcut (.done sm wi as)
    · exact ⟨⟨hT, hal, h14, h15, hdf, hkept, hbp, h12, h13, hv, hmod, hok, hwf, hWa, hlok, has, hidx, htl, hrok,
        hrA0, hacc0, hsa, hneed, hr48, hw48⟩, h0⟩
    · rw [lmem_eq, split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega), ← h14, ← h15]
      xsep hm
    · omega
  ·
    have hn0 : (s.regs.rbp.toBitVec == 0#64) = false := by assumption
    have hrbp : s.regs.rbp.toBitVec.toNat ≠ 0 := by
      have : s.regs.rbp.toBitVec ≠ 0#64 := by simpa using hn0
      intro h; apply this; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hb7 : BitVec.setWidth 8 ((W.arena wi).getD s.regs.rbx.toBitVec.toNat 0#32) = 7#8 := by assumption
    have h7 : ConLecheX86.Prove.Store.tagOf (.e v) = 7 := by
      have := congrArg BitVec.toNat hb7
      rw [tag8] at this
      rw [← htag]
      exact this
    obtain ⟨dom, body, rfl⟩ := pi_of_tag7 h7
    obtain ⟨hfl1, hfl2⟩ : (W.arena wi).getD (s.regs.rbx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 dom ∧
        (W.arena wi).getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 body :=
      F2.Prove.F11.viewE_fields har hvv
    obtain ⟨hdv, hbv, hd3, hb3⟩ := ConLecheX86.Prove.F11.echild2 hwf.toWF hvv (Or.inr (Or.inr rfl))
    have hd3' := nat_le3 hd3
    have hb3' := nat_le3 hb3
    have hd32 : @LT.lt Nat _ dom (2 ^ 32) := by omega
    have hb32 : @LT.lt Nat _ body (2 ^ 32) := by omega
    have hlo := lo32 hfl1 hd32
    have hall32 : ∀ a ∈ as, a < 2 ^ 32 := fun a ha => (has a ha).2
    obtain ⟨kk, hkk⟩ : ∃ kk, s.regs.rbp.toBitVec.toNat = kk + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hrbp).symm⟩
    have hpq : s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64 = x.top + BitVec.ofNat 64 (4 * as.length) := by
      rw [h12]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, h13, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    xcallHe hil with (⟨sm, wi, x.top, cells32 as, x.lo⟩ : ILArgs σ W) (frame := F1)
    case hd => decide
    case hmem =>
      rw [il_pre]
      simp only [callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero]
      rw [cells_eq]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hok, hwf, ⟨?_, ?_, ?_⟩, hlok, ?_, ?_, ?_, ?_, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32
          ((W.arena wi).getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 >>> 0))).toNat < 2 ^ 32
        rw [hlo, w64_of32 hd32]; exact hd32
      · show ((IndCtx.store sm).viewE? (BitVec.setWidth 64 (BitVec.setWidth 32
          ((W.arena wi).getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 >>> 0))).toNat).isSome
        rw [hlo, w64_of32 hd32]; exact hdv
      · intro c hc
        obtain ⟨a, ha, rfl⟩ := cells32_mem hc
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hall32 a ha)]
        exact (has a ha).1
      · show x.lo.toNat + W.need ≤ (s.regs.rsp.toBitVec - 8#64).toNat
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      · show s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64 = x.top + BitVec.ofNat 64 (4 * (cells32 as).length)
        rw [cells32_length]; exact hpq
      · show s.regs.r13.toBitVec.toNat = (cells32 as).length
        rw [cells32_length, h13]
      · first | rfl | simp
      · show x.top.toNat + 4 * (cells32 as).length < 2 ^ 64
        rw [cells32_length]; omega
    case hacc =>
      refine ⟨?_, ?_, ?_⟩
      · show W.acc s.regs.r15.toBitVec s.regs.r14.toBitVec wi
        rw [h14, h15]; exact hWa
      · rw [cells32_length]
        exact RdOK.within_wr hwroom (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
      · show StackArea x.lo (s.regs.rsp.toBitVec - 8)
        have := StackArea.below (n := 48) hsa (by omega)
        rw [hT, sub_48] at this
        exact this
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        hw48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro q1 _
      refine wpS_open2 (fun m1 w1 hφ => ?_)
      obtain ⟨hrun1, hok1, hWa1, hlok1⟩ := hφ
      have hrun1' : (instantiateListFastShF2 coreWalkFuel dom as.toArray 0 : AM σ Handle) sm =
          .ok (q1.regs.rax.toBitVec.toNat, m1) := by
        have e : (BitVec.setWidth 64 (BitVec.setWidth 32
            ((W.arena wi).getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 >>> 0))).toNat = dom := by
          rw [hlo, w64_of32 hd32]
        have hrun1 : (instantiateListFastShF2 coreWalkFuel (BitVec.setWidth 64 (BitVec.setWidth 32
            ((W.arena wi).getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 >>> 0))).toNat
            ((cells32 as).map BitVec.toNat).toArray 0 : AM σ Handle) sm = .ok (q1.regs.rax.toBitVec.toNat, m1) :=
          hrun1
        rw [e, cells32_toNat as hall32] at hrun1
        exact hrun1
      obtain ⟨-, hX1, hdec1⟩ := il_facts hwf.toWF hdv (fun a ha => (has a ha).1) hrun1'
      have hwf1 := hIL hwf hdv (fun a ha => (has a ha).1) hrun1'
      have hdv1 : ((IndCtx.store m1).viewE? q1.regs.rax.toBitVec.toNat).isSome := view_of_decode hdec1
      have hd1 : q1.regs.rax.toBitVec.toNat < 2 ^ 32 := lt32_of_view hwf1.toWF hdv1
      have hWa1' : W.acc s.regs.r15.toBitVec s.regs.r14.toBitVec w1 := hWa1
      xrun hk
      xcallHe hfv with (⟨m1, w1, x.lo⟩ : WArgs σ W) (frame := F2)
      case hd => decide
      case hmem =>
        rw [fv_pre]
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, stackmem_eq]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨hok1, hwf1, ⟨?_, ?_⟩, hlok1, ?_⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 q1.regs.rax.toBitVec)).toNat < 2 ^ 32
          rw [low32_toNat hd1]; exact hd1
        · show ((IndCtx.store m1).viewE? (BitVec.setWidth 64 (BitVec.setWidth 32 q1.regs.rax.toBitVec)).toNat).isSome
          rw [low32_toNat hd1]; exact hdv1
        · show x.lo.toNat + W.need ≤ (s.regs.rsp.toBitVec - 8#64).toNat
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      case hacc =>
        refine ⟨hWa1', ?_⟩
        show StackArea x.lo (s.regs.rsp.toBitVec - 8)
        have := StackArea.below (n := 48) hsa (by omega)
        rw [hT, sub_48] at this
        exact this
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        exact ⟨hr48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
          hw48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          any_of (by xent) hm'⟩))
      case hret =>
        intro q2 _
        refine wpS_open2 (fun m2 w2 hφ2 => ?_)
        obtain ⟨hrun2, hok2, hWa2, hlok2⟩ := hφ2
        have hrdi2 : (s.regs.r13.toBitVec + t.regs.rdx.toBitVec).toNat = t.regs.rdx.toBitVec.toNat + as.length := by
          rw [BitVec.toNat_add, h13]; omega
        have hrun2' : (internEF2 (.fvar (t.regs.rdx.toBitVec.toNat + as.length) q1.regs.rax.toBitVec.toNat) :
            AM σ Handle) m1 = .ok (q2.regs.rax.toBitVec.toNat, m2) := by
          have hrun2 : (internFVarEF2 (s.regs.r13.toBitVec + t.regs.rdx.toBitVec).toNat
              (BitVec.setWidth 64 (BitVec.setWidth 32 q1.regs.rax.toBitVec)).toNat : AM σ Handle) m1 =
              .ok (q2.regs.rax.toBitVec.toNat, m2) := hrun2
          rw [hrdi2, low32_toNat hd1] at hrun2
          exact hrun2
        obtain ⟨-, hX2, hdec2, hk32, hfv32⟩ := fv_facts (hrun := hrun2') hwf1.toWF hdv1
        have hwf2 := fv_wf2 hwf1 hdv1 hrun2'
        have hWa2' : W.acc s.regs.r15.toBitVec s.regs.r14.toBitVec w2 := hWa2
        have hX12 := hX1.trans hX2
        have har2 := W.ok_arena _ _ hok2
        have hvv2 := hX12.viewE? hvv
        have hlen2 : (W.arena w2).length = (W.arena wi).length := har2.len.trans (hX12.cap.trans har.len.symm)
        obtain ⟨-, hfl2⟩ : (W.arena w2).getD (s.regs.rbx.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 dom ∧
            (W.arena w2).getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 body :=
          F2.Prove.F11.viewE_fields har2 hvv2
        have hhi := hi32 hfl2 hb32
        have hrB2 : RdOK s.regs.r15.toBitVec (4 * (W.arena w2).length) := by rw [hlen2]; exact hrB
        have hj2 : s.regs.rbx.toBitVec.toNat + 2 < (W.arena w2).length := by rw [hlen2]; exact hj
        dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [cells_eq, stackmem_eq]
        xrun hk
        ·
          xend
          exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, rfl, hkept⟩, any_of (by xent) hm⟩
        ·
          have hu : BitVec.ult (x.lim - (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64)) 4#64 = false := by
            assumption
          rw [hpq] at hu
          have hroom := room_ge (by rw [hpp]; omega) hu
          rw [hpp] at hroom
          have hrdiL := t.regs.rdi.toBitVec.isLt
          have hrbpL := s.regs.rbp.toBitVec.isLt
          have e5 : (s.regs.rbp.toBitVec - 1#64).toNat = kk := by
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          rw [← hpq, split4 (a := s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64)
            (n := x.lim.toNat - (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64).toNat)
            (by rw [hpq, hpp]; omega) (by omega)]
          have hw4 : WrOK (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64) 4 := by
            rw [hpq]
            refine WrOK.within hwroom ?_
            rw [BitVec.toNat_sub, hpp]; omega
          xrun hk
          xcut (.loop m2 w2 (as ++ [q2.regs.rax.toBitVec.toNat]))
          · refine ⟨hT, hal, h14, h15, rfl, hkept, ?_, h12, ?_, ?_, ?_, hok2, hwf2, ?_, hlok2, ?_, ?_, ?_, hrok, ?_,
              hacc0, hsa, hneed, hr48, hw48⟩
            · show (s.regs.rbp.toBitVec - 1#64).toNat + (as ++ [_]).length = _
              rw [e5, List.length_append, List.length_singleton]; omega
            · show (s.regs.r13.toBitVec + 1#64).toNat = (as ++ [_]).length
              rw [BitVec.toNat_add, h13, List.length_append, List.length_singleton, BitVec.toNat_ofNat]; omega
            · show ((IndCtx.store m2).viewE? (BitVec.setWidth 64 (BitVec.setWidth 32
                ((W.arena w2).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 >>> 0))).toNat).isSome
              rw [hhi]
              obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.1 hbv
              rw [hX12.viewE? hvb]; rfl
            · show _ = openTail (as ++ [_]).toArray (s.regs.rbp.toBitVec - 1#64).toNat
                (BitVec.setWidth 64 (BitVec.setWidth 32
                  ((W.arena w2).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 >>> 0))).toNat
                (t.regs.rdx.toBitVec.toNat + (as ++ [_]).length) m2
              rw [hmod, hkk, tail_pi hvv hrun1' hrun2', hhi, e5, ← List.push_toArray, List.length_append,
                List.length_singleton, Nat.add_assoc]
            · rw [← h14, ← h15]; exact hWa2'
            · intro a ha
              rcases List.mem_append.1 ha with ha | ha
              · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (has a ha).1
                exact ⟨by rw [Link.decodeE_ext hX12 he]; rfl, (has a ha).2⟩
              · rw [List.mem_singleton] at ha
                subst ha
                exact ⟨hdec2, hfv32⟩
            · exact Or.inr (by rw [List.length_append, List.length_singleton]; omega)
            · rw [List.length_append, List.length_singleton]; omega
            · rw [hlen2]; exact hrA0
          · have e3 : x.top + BitVec.ofNat 64 (4 * (as ++ [q2.regs.rax.toBitVec.toNat]).length) =
                s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64 + 4#64 := by
              rw [hpq]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append, List.length_singleton]
              omega
            have e4 : (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64 + 4#64).toNat =
                (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64).toNat + 4 := by
              rw [hpq, BitVec.toNat_add, hpp, BitVec.toNat_ofNat]; omega
            rw [lmem_eq, iblist_snoc, ofNat32_toNat, e3, ← hpq, e4, Nat.sub_add_eq, ← h14, ← h15,
              split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega)]
            xsep hm
          · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  ·
    have hne : (BitVec.setWidth 8 ((W.arena wi).getD s.regs.rbx.toBitVec.toNat 0#32) == 7#8) = false := by
      assumption
    have hn0 : (s.regs.rbp.toBitVec == 0#64) = false := by assumption
    have hrbp : s.regs.rbp.toBitVec.toNat ≠ 0 := by
      have : s.regs.rbp.toBitVec ≠ 0#64 := by simpa using hn0
      intro h; apply this; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hnp : ∀ ty b, v ≠ .forallE ty b := by
      rintro ty b rfl
      have h8 : BitVec.setWidth 8 ((W.arena wi).getD s.regs.rbx.toBitVec.toNat 0#32) = 7#8 := by
        apply BitVec.eq_of_toNat_eq
        rw [tag8]
        exact htag
      rw [h8] at hne
      exact absurd hne (by decide)
    obtain ⟨kk, hkk⟩ : ∃ kk, s.regs.rbp.toBitVec.toNat = kk + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hrbp).symm⟩
    have hres : openPisAtFvarsFF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat x.s =
        .ok (none, sm) := by
      rw [hmod, hkk]
      exact tail_not_pi hvv (tagV_ne hnp)
    xend
    refine ret_out (by rw [hT]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept none sm wi hres hok hWa hlok
      (by rw [bodyOr0_none]; first | rfl | simp) h12 ?_
    rw [memRegion_zero, cells_eq, openout_none, ibroom_eq, stackmem_eq, hT, ← h14, ← h15,
      split40s (S := s.regs.rsp.toBitVec) (lo := x.lo) (by omega)
        (by have := t.regs.rsp.toBitVec.isLt; omega)]
    have hm2 : m ⊨ (IbList x.top (cells32 as) ∗ memRegion (x.top + BitVec.ofNat 64 (4 * as.length))
          (x.lim.toNat - (x.top + BitVec.ofNat 64 (4 * as.length)).toNat)) ∗
        (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rdx.toBitVec) ∗
          (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec (W.arena wi)) ∗ W.rest s.regs.r15.toBitVec s.regs.r14.toBitVec wi ∗
          ((s.regs.r14.toBitVec + 936#64) ↦₆₄ x.base) ∗ ((s.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗
          ((s.regs.r14.toBitVec + 952#64) ↦₆₄ x.lim) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ R) := by
      xsep hm
    have hm3 := Satisfies.mono (sepConj_mono_left (none_mem hpp htl)) hm2
    xsep hm3

end ConLecheX86.F2.Prove.F11.G0.OpenPisLoop
