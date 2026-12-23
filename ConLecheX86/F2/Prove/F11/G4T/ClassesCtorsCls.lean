import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsCuts
import ConLecheX86.F2.Prove.F11.G4Callees
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Mech.CallRoom
import Kraken.X64.Parser
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.ClassesCtorsCls

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors (code code_eq_text)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO)

variable [XHost] (T : TierI)

/-! ## Helpers -/

omit [XHost] in
/-- A CCTL's facts hold over a larger list of records. -/
theorem cls_cctlOK_mono {rs rs' : Recs} {ys : List ClassCtor} {lw : List (BitVec 64)}
    (hsub : ∀ r ∈ rs, r ∈ rs') (h : CctlOK rs ys lw) : CctlOK rs' ys lw := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun j hj => ?_⟩
  obtain ⟨ka, k1, k2, k3, k4⟩ := h3 j hj
  exact ⟨ka, k1, hsub _ k2, k3, k4⟩

omit [XHost] in
/-- At the return: the CTORS record at `rt` (the words `cw`, every class done) and the records after it are
`ctorsOut`. -/
theorem cls_ctorsOut {rt e : BitVec 64} {rs : Recs} {yss : List (List ClassCtor)} {cw : List (BitVec 64)} {n : Nat}
    {st : MachineData} (hst : st.regs.rax.toBitVec = rt) (hcn : cw.length = n) (hdone : CtorsDone rs yss cw)
    (hle : rt.toNat + 8 * n ≤ e.toNat) :
    (rt ↦₆₄* cw) ∗ RoomRecs (rt + BitVec.ofNat 64 (8 * n)) e rs ⊢ ctorsOut yss st rt e := by
  intro hp hh
  have hge : ∀ r ∈ rs, (rt + BitVec.ofNat 64 (8 * n)).toNat ≤ r.1.toNat := by
    obtain ⟨_, _, _, _, _, hrr⟩ := hh
    exact roomRecs_holds_ge hrr
  have hnd : (rt :: cw).Nodup := List.nodup_cons.mpr ⟨hdone.rt_not_mem hcn hle hge, hdone.2.2⟩
  revert hp hh
  show (rt ↦₆₄* cw) ∗ RoomRecs (rt + BitVec.ofNat 64 (8 * n)) e rs ⊢ ctorsOut yss st rt e
  unfold ctorsOut
  refine entails_trans ?_ (sepExists_intro (P := fun rs' => ⌜CtorsAt rs' yss st.regs.rax.toBitVec⌝ ∗
    RoomRecs rt e rs') ((rt, cw) :: rs))
  have hat : CtorsAt ((rt, cw) :: rs) yss st.regs.rax.toBitVec := by
    rw [hst]
    refine ⟨cw, List.mem_cons_self, hdone.1, fun c hc => ?_, hnd⟩
    obtain ⟨lw, hm, hok⟩ := hdone.2.1 c hc
    exact ⟨lw, List.mem_cons_of_mem _ hm, cls_cctlOK_mono (fun r hr => List.mem_cons_of_mem _ hr) hok⟩
  show _ ⊢ ⌜CtorsAt ((rt, cw) :: rs) yss st.regs.rax.toBitVec⌝ ∗ RoomRecs rt e ((rt, cw) :: rs)
  rw [pure_sepConj_of_true hat]
  simp only [RoomRecs]
  rw [pure_sepConj_of_true ⟨Nat.le_refl _, by omega⟩, Nat.sub_self, memRegion_zero, emp_sepConj, hcn]
  exact entails_refl _

omit [XHost] in
/-- The stack area of the entry: the area below the frame, then the 152 bytes of the frame. -/
theorem cls_stack_split {lo b r : BitVec 64} (hb : b.toNat + 152 = r.toNat) (hlo : lo.toNat ≤ b.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo (b.toNat - lo.toNat) ∗ (memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗
        memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 72 ∗
        memRegion (b + 120#64) 8 ∗ memRegion (b + 128#64) 8 ∗ memRegion (b + 136#64) 8 ∗
        memRegion (b + 144#64) 8) := by
  rw [← cc_region_join hlo (show b.toNat ≤ r.toNat by omega)]
  congr 1
  have hr := r.isLt
  rw [show r.toNat - b.toNat = 8 + (8 + (8 + (8 + (8 + (8 + (72 + (8 + (8 + (8 + 8))))))))) by omega]
  rw [cls_mr8 _ _ (by omega), cls_mr8 _ _ (by omega), cls_mr8 _ _ (by omega), cls_mr8 _ _ (by omega),
    cls_mr8 _ _ (by omega), cls_mr8 _ _ (by omega)]
  rw [memRegion_split _ 72 _ (by omega)]
  rw [cls_mr8 _ _ (by omega), cls_mr8 _ _ (by omega), cls_mr8 _ _ (by omega)]
  have e2 : b + 8#64 + 8#64 = b + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : b + 16#64 + 8#64 = b + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e4 : b + 24#64 + 8#64 = b + 32#64 := by rw [BitVec.add_assoc]; rfl
  have e5 : b + 32#64 + 8#64 = b + 40#64 := by rw [BitVec.add_assoc]; rfl
  have e6 : b + 40#64 + 8#64 = b + 48#64 := by rw [BitVec.add_assoc]; rfl
  have e7 : b + 48#64 + BitVec.ofNat 64 72 = b + 120#64 := by rw [BitVec.add_assoc]; rfl
  have e8 : b + 120#64 + 8#64 = b + 128#64 := by rw [BitVec.add_assoc]; rfl
  have e9 : b + 128#64 + 8#64 = b + 136#64 := by rw [BitVec.add_assoc]; rfl
  have e10 : b + 136#64 + 8#64 = b + 144#64 := by rw [BitVec.add_assoc]; rfl
  rw [e2, e3, e4, e5, e6, e7, e8, e9, e10]

omit [XHost] in
/-- The CCTL's size: `TMAJ_NCTORS * 24 + 8`, as the text computes it. -/
theorem cls_cctl_size {w : BitVec 64} {nc : Nat} (h : (BitVec.setWidth 32 w).toNat = nc) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0)) * 24#64 + 8#64 = BitVec.ofNat 64 (8 + 24 * nc) ∧
      (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0)) * 24#64 + 8#64).toNat = 8 + 24 * nc ∧ nc < 2 ^ 32 := by
  have hlt : nc < 2 ^ 32 := h ▸ (BitVec.setWidth 32 w).isLt
  have e : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0)) * 24#64 + 8#64).toNat = 8 + 24 * nc := by
    rw [BitVec.ushiftRight_zero, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, h]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨BitVec.eq_of_toNat_eq ?_, e, hlt⟩
  rw [e, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The room after an allocation of `n` bytes (`n ≤ lim - top`, a multiple of 8) (MajorNfs's `roomOK_alloc`). -/
theorem cls_roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; omega
  · have := h.le2; omega
  · have := h.al_top; omega

omit [XHost] in
/-- The CCTL's count word, as the text writes it (`movl 56(%r12), %ecx; movq %rcx, (%rax)`). -/
theorem cls_count_word {w : BitVec 64} {nc : Nat} (h : (BitVec.setWidth 32 w).toNat = nc) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0)) = BitVec.ofNat 64 nc := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]

theorem cls_done_mem (a : IArgs T Cc) (R : SepProp) (ra : Int64) (t : MachineData) (G : Gc T) (b : BitVec 64)
    (st : MachineData) (hb : b.toNat + 152 = t.regs.rsp.toBitVec.toNat) (hbt : t.regs.rsp.toBitVec = b + 152#64)
    (hlo : a.lo.toNat ≤ b.toNat) (hcn : G.cw.length = a.a.ms.length) (hdone : ConLecheX86.Prove.F11.G4T.ClassesCtors.CtorsDone G.rs G.yss G.cw)
    (hrax : st.regs.rax.toBitVec = a.rt) (hrt : a.rt.toNat + 8 * a.a.ms.length ≤ G.g.rt.toNat) :
    ClsMem T a R ra t G b ⊢ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells T.V a.S a.B G.g.x ∗ KnotWords a.S a.lim G.g.φ false ∗ IbRoom a.S a.rb G.g.rt a.rl ∗ a.a.cells ∗
        ctorsOut G.yss st a.rt G.g.rt ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R) := by
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (cls_ctorsOut hrax hcn hdone hrt))))))))
  rw [cls_stack_split hb hlo, hbt]
  unfold ClsMem ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC Slots0 ConLecheX86.Prove.F11.G4T.ClassesCtors.CtorsPart CcKnot
  rw [hcn, Nat.sub_self, Nat.mul_zero, memRegion_zero, sepConj_emp]
  xent

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem cls_region {k : Nat} (hk : XInfixAt code k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (hnd : 160 ≤ nd)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) : ClsRegion T L nd := by
  intro a R ra t G
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hcw, hcn, hdone, hrc, hrt, hmod, hlive⟩ :=
    hpre
  obtain ⟨⟨h14a, h15a, hregs, hrep0, hφt, hlim, hneed, hroom0⟩, -⟩ := id hargs
  obtain ⟨hka0, hra0, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hb152 : s.regs.rsp.toBitVec.toNat + 152 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := harea.2.1
    omega
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 152 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 152) (by omega)
  rw [hts] at hsr hsw
  simp only [ClsMem, ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC, Slots0, ConLecheX86.Prove.F11.G4T.ClassesCtors.CtorsPart, CcKnot] at hmem ⊢
  xrun hk
  ·
    rename_i hne _ _ _ _
    have hn32 : a.a.ms.length < 2 ^ 32 := hregs.2.2.2.2.2.1
    have hc : G.cw.length < a.a.ms.length := by
      have h1 := beq_eq_false_iff_ne.1 hne
      have : G.cw.length ≠ a.a.ms.length := fun h =>
        h1 (BitVec.eq_of_toNat_eq (by rw [hcw, h, BitVec.toNat_ofNat]; omega))
      omega
    have hM : a.a.ms[G.cw.length]? = some a.a.ms[G.cw.length] := List.getElem?_eq_getElem hc
    rw [cells_open_eq hM]
    refine ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_wpS_sat_ex (by
      conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
      exact entails_refl _) (fun tm => ?_)
    refine ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_wpS_sat_ex (entails_refl _) (fun as => ?_)
    rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_open_eq]
    refine ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_wpS_sat_pure (by
      conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hpure => ?_)
    obtain ⟨⟨hrd16, hrdSA⟩, ⟨htm, hrdT⟩, ⟨has, hrdN⟩⟩ := id hpure
    simp only [ConLecheX86.Prove.F11.G4T.ClassesCtors.clsOpenBody]
    have haddr : s.regs.rbx.toBitVec * 64#64 = BitVec.ofNat 64 (64 * G.cw.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hcw]
      omega
    rw [← haddr] at hrdT ⊢
    have html : tm.length = 8 := htm.len
    xrun hk
    obtain ⟨hkr, hig, hka, hext, hφ, hext_pk, hrtle, hroomg, henvg⟩ := id hrc
    have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := s.regs.rsp.toBitVec.toNat - a.lo.toNat)
        (by have := s.regs.rsp.toBitVec.isLt; omega)]
      have := s.regs.rsp.toBitVec.isLt
      omega
    have hraccg : IbRoomAcc a.S G.g.rt a.rl := by
      obtain ⟨r1, r2, r3, r4⟩ := hra0
      refine ⟨r1, r2, r3, r4.within ?_⟩
      have := hroomg.le2
      rw [BitVec.toNat_sub_of_le (by omega)]
      omega
    xcallRe halloc with (⟨a.rb, G.g.rt, a.rl⟩ : AllocArgs)
    case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
    case hroom => omega
    case hD => have := s.regs.rsp.toBitVec.isLt; omega
    case hmem =>
      simp only [Reg64s.get64, ibAllocC, ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_callEntry_r14]
      rw [hlo', h14, hS]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => exact hdf
    case hargs => exact hroomg
    case hacc => show IbRoomAcc _ _ _; rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_callEntry_r14, h14, hS]; exact hraccg
    case hstk =>
      have := (harea.below (n := 160) (by omega)).guard (slack := 0) (by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
      simp only [Reg64s.get64]
      rwa [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 160 by rw [htsp]; bv_omega]
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_end_any hm' (by xent)
    case hret =>
      intro s' hres
      obtain ⟨hrax, -⟩ := hres
      have hrax' : s'.regs.rax.toBitVec = G.g.rt := hrax
      obtain ⟨hv, hvn, hnc32⟩ := cls_cctl_size (w := tm.getD 7 0#64) htm.nctors
      have hr8 : round8 (8 + 24 * a.a.ms[G.cw.length].ctors.length) =
          8 + 24 * a.a.ms[G.cw.length].ctors.length := by unfold round8; omega
      refine ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_wpS_sat_pure (by
        conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hal1 => ?_)
      simp only [Reg64s.get64, ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_callEntry_rdi', ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_callEntry_r14] at hal1 ⊢
      rw [hvn] at hal1
      rw [hvn, hr8]
      rw [hlo', h14, hS]
      obtain ⟨hal1, -⟩ := hal1
      have hgl := hroomg.le2
      have hrl := a.rl.isLt
      have hc32 : G.cw.length < 2 ^ 32 := by omega
      have haddr8 : s.regs.rbx.toBitVec * 8#64 = BitVec.ofNat 64 (8 * G.cw.length) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hcw]
        omega
      rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_mr8 G.g.rt _ (by omega)]
      have hsplitC : memRegion (a.rt + BitVec.ofNat 64 (8 * G.cw.length)) (8 * (a.a.ms.length - G.cw.length)) =
          memRegion (a.rt + s.regs.rbx.toBitVec * 8#64) 8 ∗
            memRegion (a.rt + BitVec.ofNat 64 (8 * (G.cw.length + 1))) (8 * (a.a.ms.length - (G.cw.length + 1))) := by
        rw [show 8 * (a.a.ms.length - G.cw.length) = 8 + 8 * (a.a.ms.length - (G.cw.length + 1)) by omega,
          ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_mr8 _ _ (by omega), haddr8, BitVec.add_assoc]
        congr 3
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]
        congr 1
      rw [hsplitC, ← hrax']
      have hw1 : WrOK s'.regs.rax.toBitVec 8 := by
        rw [hrax']
        exact hraccg.2.2.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
      have hw2 : WrOK (a.rt + s.regs.rbx.toBitVec * 8#64) 8 := by
        refine hra0.2.2.2.within ?_
        rw [BitVec.add_comm, BitVec.add_sub_cancel, haddr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have := hroomg.le2
        omega
      xrun hk
      have hwv := cls_count_word (w := tm.getD 7 0#64) htm.nctors
      obtain ⟨hroom', hrt'⟩ := cls_roomOK_alloc hroomg hal1 (by omega)
      xcut (.ctor { G with g := ⟨G.g.σ, G.g.x, G.g.φ,
          G.g.rt + BitVec.ofNat 64 (8 + 24 * a.a.ms[G.cw.length].ctors.length)⟩ }
        ⟨a.a.ms[G.cw.length], G.g.rt, [BitVec.ofNat 64 a.a.ms[G.cw.length].ctors.length], [], []⟩)
      · refine ⟨⟨htsp, rfl, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, ⟨hc, hM, hdone,
          ⟨rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, Nat.zero_le _,
          ⟨hkr, hig, hka, hext, hφ, hext_pk, by rw [hrt']; omega, hroom', henvg⟩, hrt, hcw, ?_, rfl, ?_, hlive.cons_nil⟩, ?_, ?_⟩
        · show a.a.msa + s.regs.rbx.toBitVec * 64#64 = _
          rw [haddr]
        · show s'.regs.rax.toBitVec + 8#64 = _
          rw [hrax']
          rfl
        · show ccM T a 0 a.a.ms a.σ = _
          rw [hmod, List.drop_eq_getElem_cons hc]
          simp only [ccM, coM, classesCtorsF2, List.length_nil, List.drop_zero, List.nil_append, bind_assoc, pure_bind]
        · show G.g.rt.toNat + 8 + 24 * a.a.ms[G.cw.length].ctors.length ≤
            (G.g.rt + BitVec.ofNat 64 (8 + 24 * a.a.ms[G.cw.length].ctors.length)).toNat
          rw [hrt']
          omega
      · rw [hrax', haddr, haddr8, hwv] at hm
        simp only [CtorMem, CtorRoom, ConLecheX86.Prove.F11.G4T.ClassesCtors.CtorsPart, ConLecheX86.Prove.F11.G4T.ClassesCtors.FrameC, Slots0, CcKnot]
        rw [cells_open_eq hM]
        simp only [sepExists_sepConj, sepConj_sepExists]
        refine SepProp.Satisfies.mono (sepExists_intro tm) ?_
        refine SepProp.Satisfies.mono (sepExists_intro as) ?_
        rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.cls_open_eq, pure_sepConj_of_true hpure]
        simp only [ConLecheX86.Prove.F11.G4T.ClassesCtors.clsOpenBody, ConLecheX86.WordArrays.pointsToWords64_append, pointsToWords64_cons,
          pointsToWords64_nil, sepConj_emp, List.length_append, List.length_cons, List.length_nil, Nat.mul_one,
          Nat.add_sub_cancel_left, RoomRecs, Nat.sub_self, memRegion_zero, Nat.zero_add]
        xsep hm
      · show (a.a.ms.length - G.cw.length - 1) * 2 ^ 80 + (a.a.ms[G.cw.length].ctors.length - 0) * 2 ^ 40 +
          2 ^ 39 < (a.a.ms.length - G.cw.length) * 2 ^ 80
        omega
  ·
    rename_i heq
    have hn32 : a.a.ms.length < 2 ^ 32 := hregs.2.2.2.2.2.1
    have hcn' : G.cw.length = a.a.ms.length := by
      rw [← hcw, heq, BitVec.toNat_ofNat]; omega
    obtain ⟨hkr, hig, hka, hext, hφ, hext_pk, hrtle, hroomg, henvg⟩ := hrc
    have hlo : a.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by omega
    xend
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T G.yss G.g.σ G.g.x G.g.φ G.g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨?_, hlive, hkr, hig, hka, hext, hφ, hext_pk, hrtle, hroomg⟩ henvg ?_
    · show s.regs.rsp.toBitVec + 160#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp, BitVec.add_assoc]; rfl
    · show ccM T a 0 a.a.ms a.σ = _
      rw [hmod, hcn', List.drop_length]
      simp only [ccM, classesCtorsF2]
      rw [pure_bind, List.append_nil]
      rfl
    · exact SepProp.Satisfies.mono (cls_done_mem T a R ra t G s.regs.rsp.toBitVec _ hb152 htsp hlo hcn' hdone rfl hrt) hm

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
