import ConLecheX86.F2.Prove.F11.NestState.TblCuts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.NestState.KeyIn
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.NestSt.Tbl
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NsCells NsAcc NfsChain)
open ConLecheX86.Prove.F11.NestState.Code (code code_eq_text)

variable [XHost]

section ProofK

variable (T : TierI)

/-- **A give-up** of an `ibEC` function. -/
theorem tblK_out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-! ## The entry region -/

set_option maxHeartbeats 4000000 in
theorem r_entryK {k : Nat} (hk : XInfixAt code k) (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T TbArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T a R ra t).Region ((tblKC T).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hnb⟩, hrep, hφ, hlim, -, hroom⟩ := id hargs
  obtain ⟨hka, hra, hna, harea⟩ := id hacc
  refine wpS_sat_ex (by
    conv =>
      lhs
      simp only [tblC, tblSig]
      delta ibC MachineData.noMem
      dsimp only
      simp only [NsCells, sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun kh => ?_)
  refine wpS_sat_ex (entails_refl _) (fun ah => ?_)
  refine wpS_sat_ex (entails_refl _) (fun nh => ?_)
  refine wpS_sat_ex (entails_refl _) (fun nw => ?_)
  refine wpS_sat_pure (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hnn => ?_)
  refine wpS_sat_conv (ent_conv (by xent) (RO.nfsChain_dup nh a.a.ns.ctorNfs.toList.reverse)) ?_
  have hdi' : s.regs.rdi.toBitVec = a.a.C := hdi
  have hna' : WrOK (a.a.C + 88#64) 32 := hna
  have hrsp_t : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  rw [hrsp_t]
  have hS56 : RdOK (s.regs.r14.toBitVec + 56#64) 8 := by
    rw [h14]; exact RdOK.of_wr (hka.1.1.sub 56 8 (by decide))
  have hC112 : RdOK (s.regs.rdi.toBitVec + 112#64) 8 := by
    have := RdOK.of_wr (hna'.sub 24 8 (by decide))
    rwa [show a.a.C + 88#64 + BitVec.ofNat 64 24 = s.regs.rdi.toBitVec + 112#64 by rw [hdi']; bv_omega] at this
  have hC104 : RdOK (s.regs.rdi.toBitVec + 104#64) 8 := by
    have := RdOK.of_wr (hna'.sub 16 8 (by decide))
    rwa [show a.a.C + 88#64 + BitVec.ofNat 64 16 = s.regs.rdi.toBitVec + 104#64 by rw [hdi']; bv_omega] at this
  simp only [KnotWords, LimitCell]
  rw [show a.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [h14],
    show a.a.C + 112#64 = s.regs.rdi.toBitVec + 112#64 by rw [hdi'],
    show a.a.C + 104#64 = s.regs.rdi.toBitVec + 104#64 by rw [hdi']]
  by_cases hg : a.lim.toNat ≤ s.regs.rsp.toBitVec.toNat
  · have h16 : a.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 16) h16
    rw [frame1 (by omega : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)]
    have hr0 := s.regs.rsp.toBitVec.isLt
    have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hlo' : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat) =
        a.lo := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr8]; omega
    have hn8 : (nw <<< 3).toNat = 8 * nn T a := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hnn, show (2 : Nat) ^ 3 = 8 from rfl]
      simp only [nn]
      omega
    have hr8n : round8 (8 * nn T a) = 8 * nn T a := by unfold round8; omega
    xrun hk
    case ht =>
      xend
      exact tblK_out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (end_any' hm (by xent))
    xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
    case room => exact (s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat
    case hroom => rw [hr8]; unfold cStackSlack at hlim; omega
    case hD => omega
    case hmem =>
      simp only [Reg64s.get64, ibAllocC, callEntry_r14']
      rw [hlo', h14]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; rw [hr8]; omega
    case hdf => exact hdf
    case hargs => exact hroom
    case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14']; exact h14 ▸ hra
    case hstk =>
      have := (harea.below (n := 16) (by omega)).guard (slack := 0) (by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlim; omega)
      simp only [Reg64s.get64]
      rwa [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by bv_omega]
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      · exact end_any' hm' (by xent)
    case hret =>
      intro s' hres
      obtain ⟨hrax, -⟩ := hres
      have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
      refine wpS_sat_pure (by
        conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hal1 => ?_)
      simp only [Reg64s.get64, F7.callEntry_r14, callEntry_rdi, callEntry_r14', callEntry_rdi', hn8, hr8n]
        at hal1 ⊢
      rw [hlo', h14]
      xrun hk
      obtain ⟨hroom8, ht8⟩ := roomOK_alloc hroom hal1.1 (by omega)
      have hes : (es T a).take (nn T a) = es T a := List.take_of_length_le (by simp)
      xcut (.loop (nn T a) [])
      · refine ⟨?_, hdi', hrax', hnn, Nat.le_refl _, by simp, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1,
          hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept, by rw [← hsaved.2.2.2.2.1]; exact h14,
          by rw [← hsaved.2.2.2.2.2]; exact h15, hnb, hrep, hka, hna', by have := hroom.le2; omega, hroom8, ?_,
          by rw [hrsp_t]; exact harea, hlim, by rw [hrsp_t]; exact hg⟩
        · rw [hrsp_t]; exact (BitVec.sub_add_cancel _ _).symm
        · have := hra.2.2.2.sub 0 (8 * nn T a) (by omega)
          simpa using this
      · rw [hsaved.1, hdi'] at hm
        have h1 := sat_conv hm (by xent) (close_ns hnn)
        simp only [loopMem, KnotWords, LimitCell, pointsToWords64_nil, nfsCellsRO_nil, emp_sepConj, hes, top8]
        xnormt
        xsep h1
      · show nn T a < nn T a + 1
        omega
  · xrun hk
    case ht =>
      xend
      exact tblK_out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (end_any' hm (by xent))
    exfalso
    have hf : s.regs.rsp.toBitVec.ult a.lim = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hf
    exact hg hf

/-! ## The loop region -/

set_option maxHeartbeats 4000000 in
theorem r_loopK {k : Nat} (hk : XInfixAt code k) (a : IArgs T TbArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (as : List (BitVec 64)) :
    (cuts T a R ra t).Region ((tblKC T).Outcome 0 a R ra t) (.loop j as) := by
  xenter hk
  obtain ⟨htsp, hrbx, hrax, hrcx, hj, has, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hnb, hrep, hka, hna,
    hrl, hroom8, hwt, harea, hlim, hlimr⟩ := hpre
  have hlim' : a.lo.toNat + 1048576 ≤ a.lim.toNat := hlim
  have hs8 : s.regs.rsp.toBitVec.toNat + 8 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 8) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := harea.2.1
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) (by omega)
  rw [hts] at hsr hsw
  have hrl64 : a.rt.toNat + 8 * nn T a < 2 ^ 64 := Nat.lt_of_le_of_lt hrl a.rl.isLt
  simp only [loopMem] at hmem ⊢
  rcases Nat.eq_zero_or_pos j with hj0 | hpos
  ·
    subst hj0
    refine wpS_sat_ex (by
      conv => lhs; simp only [NsCells, sepExists_sepConj, sepConj_sepExists]
      exact entails_refl _) (fun kh => ?_)
    refine wpS_sat_ex (entails_refl _) (fun ah => ?_)
    refine wpS_sat_ex (entails_refl _) (fun nh => ?_)
    refine wpS_sat_ex (entails_refl _) (fun nnw => ?_)
    refine wpS_sat_pure (by
      conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hnn => ?_)
    refine wpS_sat_pure (by
      conv => lhs; simp only [List.take_zero, List.reverse_nil, NfsChain, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun _ => ?_)
    simp only [Nat.mul_zero, memRegion_zero, emp_sepConj, List.drop_zero, BitVec.add_zero]
    have hna' : WrOK (a.a.C + 88#64) 32 := hna
    have hC112 : RdOK (s.regs.rbx.toBitVec + 112#64) 8 := by
      have := RdOK.of_wr (hna'.sub 24 8 (by decide))
      rwa [show a.a.C + 88#64 + BitVec.ofNat 64 24 = s.regs.rbx.toBitVec + 112#64 by rw [hrbx]; bv_omega] at this
    rw [show a.a.C + 112#64 = s.regs.rbx.toBitVec + 112#64 by rw [hrbx]]
    xstep 4
    case h.hf.h =>
      exfalso
      have hne : (s.regs.rcx.toBitVec == 0#64) = false := by assumption
      exact (beq_eq_false_iff_ne.1 hne) (BitVec.eq_of_toNat_eq (by rw [hrcx]; rfl))
    case ht =>
      xrun hk
      xend
      have ht8 : (top8 T a).toNat = a.rt.toNat + 8 * nn T a := by
        show (a.rt + BitVec.ofNat 64 (8 * nn T a)).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * nn T a) (by omega),
          Nat.mod_eq_of_lt hrl64]
      have hY : ∀ X : MachineData, X.regs.rax.toBitVec = a.rt →
          X.regs.rdx.toBitVec = BitVec.ofNat 64 a.a.ns.ctorNfs.size →
          ((a.rt ↦₆₄* as) ∗ nfsCellsRO as (es T a)) ⊢ tblSig.out a.a () X a.rt (top8 T a) := by
        intro X hXa hXd
        show _ ⊢ (∃∗ as' : List (BitVec 64), ⌜as'.length = a.a.ns.ctorNfs.size ∧ X.regs.rax.toBitVec = a.rt ∧
          X.regs.rdx.toBitVec = BitVec.ofNat 64 a.a.ns.ctorNfs.size ∧
          (top8 T a).toNat = a.rt.toNat + 8 * as'.length⌝ ∗ (a.rt ↦₆₄* as') ∗ nfsCellsRO as' a.a.ns.ctorNfs.toList)
        refine entails_trans ?_ (sepExists_intro as)
        have hl : as.length = a.a.ns.ctorNfs.size := has
        rw [pure_sepConj_of_true ⟨hl, hXa, hXd, by rw [ht8, hl]⟩]
        exact entails_refl _
      refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T () a.σ a.x a.φ (top8 T a) ?_ hdf ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept
        ⟨rfl, trivial, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, by omega,
          hroom8⟩ rfl ?_
      · show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64
        rw [htsp, BitVec.add_assoc]; rfl
      · refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (hY _ ?_ ?_)))))))) ?_
        · exact hrax
        · show nnw = _
          apply BitVec.eq_of_toNat_eq
          rw [hnn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [nn] at hnb; omega)]
        · rw [frame1 (lo := a.lo) (r := t.regs.rsp.toBitVec) (by omega), hts, htsp]
          rw [hrbx] at hm
          have h1 := sat_conv hm (by xent) (close_ns hnn)
          have h3 := sat_pts_mr (s.regs.rsp.toBitVec + 8#64) ra.toBitVec h1 (by xent)
          have h4 := sat_pts_mr s.regs.rsp.toBitVec t.regs.rbx.toBitVec h3 (by xent)
          rw [show tblSig.xcells a.a = NsCells a.a.C a.a.ns from rfl]
          xsep h4
  ·
    have hrc1 : (s.regs.rcx.toBitVec - 1#64).toNat = j - 1 := by
      rw [BitVec.toNat_sub, hrcx]; simp only [BitVec.toNat_ofNat]; omega
    have hj' : j ≤ a.a.ns.ctorNfs.size := hj
    have hjl : j - 1 < (es T a).length := by simp only [es, Array.length_toList]; omega
    have hrev : ((es T a).take j).reverse = (es T a)[j - 1] :: ((es T a).take (j - 1)).reverse := by
      have := take_rev_succ (es T a) (j - 1) hjl
      rwa [show j - 1 + 1 = j by omega] at this
    rw [hrev]
    refine wpS_sat_ex (by
      conv => lhs; simp only [NfsChain, sepExists_sepConj, sepConj_sepExists]
      exact entails_refl _) (fun nw => ?_)
    refine wpS_sat_pure (by
      conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hnw => ?_)
    obtain ⟨-, hok, hrd⟩ := hnw
    obtain ⟨w0, nw', rfl⟩ : ∃ w0 nw', nw = w0 :: nw' := by
      cases nw with
      | nil => have := hok.len; simp at this
      | cons w0 nw' => exact ⟨w0, nw', rfl⟩
    have ha : a.rt + BitVec.ofNat 64 (8 * (j - 1)) = s.regs.rax.toBitVec + (s.regs.rcx.toBitVec - 1#64) * 8#64 := by
      rw [hrax]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, hrc1]; simp only [BitVec.toNat_ofNat]; omega
    have hsplit : memRegion a.rt (8 * j) = memRegion a.rt (8 * (j - 1)) ∗
        memRegion (s.regs.rax.toBitVec + (s.regs.rcx.toBitVec - 1#64) * 8#64) 8 := by
      have := memRegion_split a.rt (8 * (j - 1)) 8 (by omega)
      rwa [show 8 * (j - 1) + 8 = 8 * j by omega, ha] at this
    have hw : WrOK (s.regs.rax.toBitVec + (s.regs.rcx.toBitVec - 1#64) * 8#64) 8 := by
      have := hwt.sub (8 * (j - 1)) 8 (by omega)
      rwa [ha] at this
    have hrd8 : RdOK s.regs.rdx.toBitVec 8 := by
      have := hrd.sub 0 8 (by omega)
      simpa using this
    rw [hsplit, pointsToWords64RO_cons, List.getD_cons_zero]
    xstep 4
    case ht =>
      exfalso
      have hz' : s.regs.rcx.toBitVec = 0#64 := by assumption
      have : j = 0 := by rw [← hrcx, hz']; rfl
      omega
    case h.hf.h =>
      xrun hk
      have hdrop : (es T a).drop (j - 1) = (es T a)[j - 1] :: (es T a).drop j := by
        rw [List.drop_eq_getElem_cons hjl, show j - 1 + 1 = j by omega]
      xcut (.loop (j - 1) (s.regs.rdx.toBitVec :: as))
      · exact ⟨htsp, hrbx, hrax, hrc1, by omega, by simp only [List.length_cons, has]; omega, hbp, h12, h13, h14,
          h15, hdf, hkept, hS, hB, hnb, hrep, hka, hna, hrl, hroom8, hwt, harea, hlim, hlimr⟩
      · have hcl := close_cell (c := s.regs.rdx.toBitVec) hok hrd
        rw [pointsToWords64RO_cons] at hcl
        have h1 := sat_conv hm (by xent) hcl
        simp only [loopMem, pointsToWords64_cons, hdrop]
        rw [ha, show s.regs.rax.toBitVec + (s.regs.rcx.toBitVec - 1#64) * 8#64 + 8#64 =
          a.rt + BitVec.ofNat 64 (8 * j) by
            rw [← ha, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
        show m ⊨ _
        rw [show nfsCellsRO (s.regs.rdx.toBitVec :: as) ((es T a)[j - 1] :: (es T a).drop j) =
          (NfsRO s.regs.rdx.toBitVec (es T a)[j - 1] ∗ nfsCellsRO as ((es T a).drop j)) from rfl]
        xsep h1
      · show j - 1 < j
        omega

/-! ## The result -/

theorem tblK_meets_code {k : Nat} (hk : XInfixAt code k)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T x R ra t).runs_label
    (fun | .entry => r_entryK T hk hal0 x R ra t | .loop j as => r_loopK T hk x R ra t j as)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ProofK

/-- The same at the reader's reading of the pinned text. -/
theorem ib_nest_tbl_meets_keep_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) (T : TierI) :
    (tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl") :=
  tblK_meets_code T (ConLecheX86.F2.Prove.F11.NestSt.code_eq_f2 ▸ hk) halloc

end ConLecheX86.F2.Prove.F11.NestSt.Tbl
