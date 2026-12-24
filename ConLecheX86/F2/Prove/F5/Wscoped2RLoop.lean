import ConLecheX86.F2.Prove.F5.Wscoped2Cuts
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.Wscoped2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.Wscoped2

variable [XHost]

omit [XHost] in
/-- The tag byte of the header word is the tag byte of the header unit (`cmpb $2, %al` after
`movl 0(%r15,%rdi,4), %eax`). -/
theorem rl_tag8 (us : List (BitVec 32)) (j : Nat) :
    BitVec.setWidth 8 (hdrAt us j) = BitVec.setWidth 8 (us.getD j 0#32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [hdrAt, BitVec.toNat_setWidth]
  have := (us.getD j 0#32).isLt
  show (us.getD j 0#32).toNat % 2 ^ 64 % 2 ^ 8 = (us.getD j 0#32).toNat % 2 ^ 8
  omega

theorem af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : WsArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((goCn (n + 1)).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hsi, hE, hrS⟩ := hpre
  obtain ⟨⟨⟨hok, hlim, hdec, hfv, hlen, hnw, hwl, hwok⟩, hlt⟩, hacc, hal⟩ := id hE
  obtain ⟨hr15, hr56, hw532, hr928, hwA, harea, hwT⟩ := id hacc
  rw [← hsaved.2.2.2.2.1] at hr56
  simp only [TopMem, wscopedGoC, WsCells, WscCells, LiftCells, MachineData.noMem]
  rw [← hsaved.2.2.2.2.2, ← hsaved.2.2.2.2.1, ← hsp]
  xrun hk
  case ht =>
    xend
    exact Or.inr ⟨⟨GiveUp.exhausted, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩,
      Satisfies.mono (af_cons (sepConj_mono_left (entails_anyHeap _))) hm⟩
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    xcut (.loop (c0 t) (e0 t))
    case pre =>
      exact ⟨⟨hsp, hsaved, hdf, hkept⟩, by rw [hdi], by rw [hsi], ⟨hdec, hfv, by show t.regs.rdi.toBitVec.toNat ≤ n; omega, rfl⟩, hE, hge, hrS⟩
    case mem =>
      simp only [TopMem, wscopedGoC, WsCells, WscCells, LiftCells, MachineData.noMem, BitVec.sub_zero,
        memRegion_zero, SepProp.emp_sepConj]
      rw [← hsaved.2.2.2.2.2, ← hsaved.2.2.2.2.1, ← hsp]
      exact hm
    case meas => show t.regs.rdi.toBitVec.toNat + 10 < n + 11; omega

/-- **A return before the frame** (the hit, the fvar and proj arms' leaves, a named variable, an fvar out of scope): the table as at
the entry, the answer `b` of the model. -/
theorem top_ret {N : Nat} {x : WsArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (b : Bool)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hwl : x.wsc.length = wscWords) (hwok : ConLecheX86.Hand.WscTab.WscOK x.st x.wsc)
    (hres : wscopedBW x.st (c0 t) (e0 t) = some b) (hrax : st.regs.rax.toBitVec.toNat = b.toNat)
    (hm : st.dmem ⊨ TopMem x R ra t) :
    (goCn N).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hres, hrax⟩⟩
  apply sysv_ret_mem (by omega)
  simp only [TopMem, wscopedGoC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj] at hm
  simp only [goCn, wscopedGoC, WsCells, MachineData.noMem, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right x.wsc (SepProp.pure_intro ⟨hwl, hwok⟩)

/-- The memory at a cut before the frame, from its form in the current state. -/
theorem top_mem {x : WsArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (hsp : s.regs.rsp = t.regs.rsp) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
      (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
        ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws)) ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ ((s.regs.r14.toBitVec + 37748736#64) ↦₆₄* x.wsc)) ∗
      R)) :
    m ⊨ TopMem x R ra t := by
  simp only [TopMem, wscopedGoC, WsCells, WscCells, LiftCells, MachineData.noMem, BitVec.sub_zero, memRegion_zero,
    SepProp.emp_sepConj]
  rw [← h15, ← h14, ← hsp]
  exact hm

set_option maxHeartbeats 8000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : WsArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (c cur : Nat) :
    (cuts n x R ra t).Region ((goCn (n + 1)).Outcome 0 x R ra t) (.loop c cur) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hsi, hinv, hE, hge, hrS⟩ := hpre
  obtain ⟨hdc, hfvc, hcn, hW⟩ := id hinv
  obtain ⟨⟨⟨hok, hlim, hdec, hfv, hlen, hnw, hwl, hwok⟩, hlt⟩, hacc, hal⟩ := id hE
  obtain ⟨hr15, hr56, hw532, hr928, hwA, harea, hwT⟩ := id hacc
  rw [← hsaved.2.2.2.2.1] at hr56 hw532 hr928 hwT
  rw [← hsaved.2.2.2.2.2] at hr15
  simp only [TopMem, wscopedGoC, WsCells, WscCells, LiftCells, MachineData.noMem, BitVec.sub_zero, memRegion_zero,
    SepProp.emp_sepConj]
  rw [← hsaved.2.2.2.2.2, ← hsaved.2.2.2.2.1, ← hsp]
  obtain ⟨v, hv⟩ := Wscoped.viewE_of_dE hdc
  obtain ⟨htag, hfl, h1c, hlenc, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hn := ConLecheX86.F2.Prove.F5.Spine.node_of_viewE hv
  have hcur32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by omega
  have hcl : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  xrun hk
  ·
    as_aux_lemma =>
      have hn2 : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 2#8) = false := by
        assumption
      have hn11 : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 11#8) = false := by
        assumption
      rw [← rl_tag8, hdi] at hn2 hn11
      have htags : ∀ w, x.st.viewE? cur = some w → tagOf (.e w) ≠ 2 ∧ tagOf (.e w) ≠ 11 := by
        intro w hw; rw [hv] at hw; cases hw
        exact ⟨Wscoped.tag_ne_of (ConLecheX86.F2.Prove.F5.Wscoped.rd_tag hok.arena hn) hn2, Wscoped.tag_ne_of (ConLecheX86.F2.Prove.F5.Wscoped.rd_tag hok.arena hn) hn11⟩
      have hoff := probe_off s.regs.rdi.toBitVec
      rw [hdi] at hoff
      have hsl := slotIx_lt cur
      have hofe : ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 40 &&& 18446744073709551608#64) =
          BitVec.ofNat 64 (8 * slotIx cur) := by
        apply BitVec.eq_of_toNat_eq; rw [hoff, BitVec.toNat_ofNat]; unfold wscWords at hsl; omega
      have hrcA : s.regs.r14.toBitVec + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 40 &&&
          18446744073709551608#64) + 37748736#64 = slotAddr t.regs.r14.toBitVec cur := by
        rw [hofe, ← hsaved.2.2.2.2.1]; unfold slotAddr; ac_rfl
      have ho0 : (s.regs.r14.toBitVec + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 40 &&&
          18446744073709551608#64) + 37748736#64 - (s.regs.r14.toBitVec + 37748736#64)).toNat = 8 * slotIx cur := by
        rw [hrcA, ← hsaved.2.2.2.2.1]; exact slotAddr_off _ _
      generalize (s.regs.r14.toBitVec + ((11400714819323198485#64 * s.regs.rdi.toBitVec) >>> 40 &&&
        18446744073709551608#64) + 37748736#64) = rc at hrcA ho0 ⊢
      generalize hj : slotIx cur = j at ho0 hsl
      unfold wscWords at hsl hwl
      have hrd8 : RdOK rc 8 := RdOK.within_wr hwT (by unfold wscWords; omega)
      have hrax : BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = hdrAt x.img.us cur := by
        rw [hdi]; rfl
      have hmiss : ∀ (s' : MachineData) (m' : DataMem), s'.regs.rsp = s.regs.rsp → s'.regs.rbx = s.regs.rbx →
          s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
          s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df → Kept s s' →
          s'.regs.rdi = s.regs.rdi → s'.regs.rsi = s.regs.rsi →
          s'.regs.rax.toBitVec = hdrAt x.img.us cur → s'.regs.rcx.toBitVec = rc →
          (m' ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
            (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
              ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws)) ∗
            memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
            ((s.regs.r14.toBitVec + 37748736#64) ↦₆₄* x.wsc)) ∗ R)) →
          (cuts n x R ra t).pre (.miss c cur) s' ∧ (cuts n x R ra t).mem (.miss c cur) s' m' ∧
            (cuts n x R ra t).meas (.miss c cur) s' < cur + 10 := by
        intro s' m' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e14 hm'
        refine ⟨⟨⟨e1.trans hsp, ⟨e2.trans hsaved.1, e3.trans hsaved.2.1, e4.trans hsaved.2.2.1,
          e5.trans hsaved.2.2.2.1, e6.trans hsaved.2.2.2.2.1, e7.trans hsaved.2.2.2.2.2⟩, e8.trans hdf,
          kept_trans hkept e9⟩, by rw [e10]; exact hdi, by rw [e11]; exact hsi, hinv, hE, hge, by rw [e1]; exact hrS,
          e12, e14.trans hrcA, htags⟩, top_mem (e1.trans hsp) (e6.trans hsaved.2.2.2.2.1)
          (e7.trans hsaved.2.2.2.2.2) (by rw [e1, e6, e7]; exact hm'),
          Nat.lt_of_lt_of_le (by decide : 9 < 10) (Nat.le_add_left 10 cur)⟩
      as_aux_lemma =>
       xrun hk
       ·
         as_aux_lemma =>
           exact exit_cut (Cut.miss c cur) rfl fun m' hm' =>
             hmiss _ m' (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
               (by exact ⟨rfl, rfl, rfl, rfl⟩) (by rfl) (by rfl) (by exact hrax) (by rfl) hm'
       ·
         as_aux_lemma =>
           exact exit_cut (Cut.miss c cur) rfl fun m' hm' =>
             hmiss _ m' (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
               (by exact ⟨rfl, rfl, rfl, rfl⟩) (by rfl) (by rfl) (by exact hrax) (by rfl) hm'
       ·
         have hlo : BitVec.setWidth 32 (x.wsc.getD ((rc - (s.regs.r14.toBitVec + 37748736#64)).toNat / 8) 0#64) =
             BitVec.setWidth 32 s.regs.rdi.toBitVec := by assumption
         have hle : s.regs.rsi.toBitVec.ult
             (x.wsc.getD ((rc - (s.regs.r14.toBitVec + 37748736#64)).toNat / 8) 0#64 >>> 32) = false := by
           assumption
         rw [ho0, show 8 * j / 8 = j by omega] at hlo hle
         have hlo32 : ConLecheX86.Prove.Lvl.LvlC.lo32 (x.wsc.getD j 0#64) = cur := by
           have e := congrArg BitVec.toNat hlo
           simp only [BitVec.toNat_setWidth] at e
           unfold ConLecheX86.Prove.Lvl.LvlC.lo32
           rw [e, hdi]; omega
         have hhi : ConLecheX86.Prove.Lvl.LvlC.hi32 (x.wsc.getD j 0#64) ≤ c := by
           simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hle
           rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsi] at hle
           unfold ConLecheX86.Prove.Lvl.LvlC.hi32; exact hle
         have hw := hwok.getD j (by rw [hlo32]; omega)
         have hwc := ConLecheX86.Hand.WscTab.WscOK.hit hw hlo32 hhi
         as_aux_lemma =>
           xend
           exact top_ret true (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hwl hwok
             (hW.trans hwc) rfl (top_mem hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hm)
  ·
    as_aux_lemma =>
      have h2 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := by
        assumption
      have hnm' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).ult 536870912#64 = true := by
        assumption
      have hlt' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).ult
          s.regs.rsi.toBitVec = true := by
        assumption
      rw [← rl_tag8, hdi] at h2
      obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by
        have ht := Wscoped.tag_eq_of (ConLecheX86.F2.Prove.F5.Wscoped.rd_tag hok.arena hn) h2 (by decide)
        cases v <;> simp [tagOf] at ht ⊢
      obtain ⟨hty, dty⟩ := Wscoped.kids_fvar hdc hv
      have hi32 := Wscoped.fvar_idx_lt hok.wf hn
      have hty32 : @LT.lt Nat instLTNat ty (2 ^ 32) := Nat.lt_trans hty h32
      obtain ⟨hu2, hu3⟩ := ConLecheX86.Prove.Store.u64At_pack
        (show u64At x.img.us (cur + 2) = pack i ty from hfl) hi32 hty32
      have hrsi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = i := by
        rw [hdi]; exact ConLecheX86.Prove.Store.unit_val hu2 hi32
      have hnm : ¬ 2 ^ 29 ≤ i := by
        simp only [BitVec.ult, decide_eq_true_eq] at hnm'; rw [hrsi] at hnm'; exact Nat.not_le.mpr hnm'
      have hic : i < c := by
        simp only [BitVec.ult, decide_eq_true_eq] at hlt'; rw [hrsi, hsi] at hlt'; exact hlt'
      have htyl : ty + 3 ≤ x.img.us.length := ConLecheX86.F2.Prove.F5.Wscoped.kid_len hok dty
      have hnl := ConLecheX86.F2.Prove.F5.Wscoped.node_len hok hn
      simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hnl
      have hc3 : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by omega
      have hrt0 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = ty := by
        rw [hdi]; exact ConLecheX86.Prove.Store.unit_val hu3 hty32
      have hrtl : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat <
          x.img.us.length := by omega
      obtain ⟨vt, hvt⟩ := Wscoped.viewE_of_dE dty
      have hnt := ConLecheX86.F2.Prove.F5.Spine.node_of_viewE hvt
      as_aux_lemma =>
       xrun hk
       ·
         have hb : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat
             0#32 &&& 256#32 == 0#32) = false := by
           assumption
         rw [hrt0, ← ConLecheX86.F2.Prove.F5.Wscoped.lo32_hdrAt] at hb
         have hfty := ConLecheX86.F2.Prove.F5.Wscoped.fv_on hok.arena hnt hb
         as_aux_lemma =>
           xcut (.loop i ty)
           case pre =>
             exact ⟨⟨hsp, hsaved, hdf, hkept⟩, hrt0, hrsi, ⟨dty, hfty, by omega,
               hW.trans (by rw [Wscoped.ws_fvar hfvc hv hty, if_neg hnm, if_pos hic])⟩, hE, hge, hrS⟩
           case mem => exact top_mem hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hm
           case meas => exact Nat.add_lt_add_right hty 10
       ·
         have hb : x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat
             0#32 &&& 256#32 = 0#32 := by
           assumption
         rw [hrt0, ← ConLecheX86.F2.Prove.F5.Wscoped.lo32_hdrAt] at hb
         have hnf := (ConLecheX86.F2.Prove.F5.Wscoped.rd_fv hok.arena hnt).1 hb
         as_aux_lemma =>
           xend
           exact top_ret true (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hwl hwok
             (hW.trans (by rw [Wscoped.ws_fvar hfvc hv hty, if_neg hnm, if_pos hic, Wscoped.ws_nofv hnf])) rfl
             (top_mem hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hm)
  ·
    as_aux_lemma =>
      have h2 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := by
        assumption
      have hnm' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).ult 536870912#64 = false := by
        assumption
      rw [← rl_tag8, hdi] at h2
      obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by
        have ht := Wscoped.tag_eq_of (ConLecheX86.F2.Prove.F5.Wscoped.rd_tag hok.arena hn) h2 (by decide)
        cases v <;> simp [tagOf] at ht ⊢
      obtain ⟨hty, dty⟩ := Wscoped.kids_fvar hdc hv
      have hi32 := Wscoped.fvar_idx_lt hok.wf hn
      have hty32 : @LT.lt Nat instLTNat ty (2 ^ 32) := Nat.lt_trans hty h32
      obtain ⟨hu2, -⟩ := ConLecheX86.Prove.Store.u64At_pack
        (show u64At x.img.us (cur + 2) = pack i ty from hfl) hi32 hty32
      have hrsi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = i := by
        rw [hdi]; exact ConLecheX86.Prove.Store.unit_val hu2 hi32
      have hnm : 2 ^ 29 ≤ i := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hnm'; rw [hrsi] at hnm'; exact Nat.not_lt.mp hnm'
      xend
      exact top_ret true (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hwl hwok
        (hW.trans (by rw [Wscoped.ws_fvar hfvc hv hty, if_pos hnm])) rfl
        (top_mem hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hm)
  ·
    as_aux_lemma =>
      have h2 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := by
        assumption
      have hnm' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).ult 536870912#64 = true := by
        assumption
      have hge' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).ult
          s.regs.rsi.toBitVec = false := by
        assumption
      rw [← rl_tag8, hdi] at h2
      obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by
        have ht := Wscoped.tag_eq_of (ConLecheX86.F2.Prove.F5.Wscoped.rd_tag hok.arena hn) h2 (by decide)
        cases v <;> simp [tagOf] at ht ⊢
      obtain ⟨hty, dty⟩ := Wscoped.kids_fvar hdc hv
      have hi32 := Wscoped.fvar_idx_lt hok.wf hn
      have hty32 : @LT.lt Nat instLTNat ty (2 ^ 32) := Nat.lt_trans hty h32
      obtain ⟨hu2, -⟩ := ConLecheX86.Prove.Store.u64At_pack
        (show u64At x.img.us (cur + 2) = pack i ty from hfl) hi32 hty32
      have hrsi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = i := by
        rw [hdi]; exact ConLecheX86.Prove.Store.unit_val hu2 hi32
      have hnm : ¬ 2 ^ 29 ≤ i := by
        simp only [BitVec.ult, decide_eq_true_eq] at hnm'; rw [hrsi] at hnm'; exact Nat.not_le.mpr hnm'
      have hic : ¬ i < c := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hge'; rw [hrsi, hsi] at hge'; exact hge'
      xend
      exact top_ret false (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hwl hwok
        (hW.trans (by rw [Wscoped.ws_fvar hfvc hv hty, if_neg hnm, if_neg hic])) rfl
        (top_mem hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hm)
  ·
    as_aux_lemma =>
      have h11 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 11#8 := by
        assumption
      rw [← rl_tag8, hdi] at h11
      obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := by
        have ht := Wscoped.tag_eq_of (ConLecheX86.F2.Prove.F5.Wscoped.rd_tag hok.arena hn) h11 (by decide)
        cases v <;> simp [tagOf] at ht ⊢
      obtain ⟨hsn, he, de⟩ := Wscoped.kids_proj hdc hv
      obtain ⟨hw1, -⟩ : u64At x.img.us (cur + 2) = pack sn e ∧ u64At x.img.us (cur + 6) = BitVec.ofNat 64 i :=
        hfl
      have hsn32 : @LT.lt Nat instLTNat sn (2 ^ 32) := Nat.lt_trans hsn h32
      have he32 : @LT.lt Nat instLTNat e (2 ^ 32) := Nat.lt_trans he h32
      obtain ⟨-, hu3⟩ := ConLecheX86.Prove.Store.u64At_pack hw1 hsn32 he32
      have hel : e + 3 ≤ x.img.us.length := ConLecheX86.F2.Prove.F5.Wscoped.kid_len hok de
      have hnl := ConLecheX86.F2.Prove.F5.Wscoped.node_len hok hn
      simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hnl
      have hc3 : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by omega
      have hE0 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = e := by
        rw [hdi]; exact ConLecheX86.Prove.Store.unit_val hu3 he32
      have hEl : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat <
          x.img.us.length := by omega
      obtain ⟨ve, hve⟩ := Wscoped.viewE_of_dE de
      have hne := ConLecheX86.F2.Prove.F5.Spine.node_of_viewE hve
      xrun hk
      ·
        have hb : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat
            0#32 &&& 256#32 == 0#32) = false := by
          assumption
        rw [hE0, ← ConLecheX86.F2.Prove.F5.Wscoped.lo32_hdrAt] at hb
        have hfe := ConLecheX86.F2.Prove.F5.Wscoped.fv_on hok.arena hne hb
        as_aux_lemma =>
          xcut (.loop c e)
          case pre =>
            exact ⟨⟨hsp, hsaved, hdf, hkept⟩, hE0, hsi, ⟨de, hfe, by omega,
              hW.trans (Wscoped.ws_proj hfvc hv he)⟩, hE, hge, hrS⟩
          case mem => exact top_mem hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hm
          case meas => exact Nat.add_lt_add_right he 10
      ·
        have hb : x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat
            0#32 &&& 256#32 = 0#32 := by
          assumption
        rw [hE0, ← ConLecheX86.F2.Prove.F5.Wscoped.lo32_hdrAt] at hb
        have hnf := (ConLecheX86.F2.Prove.F5.Wscoped.rd_fv hok.arena hne).1 hb
        as_aux_lemma =>
          xend
          exact top_ret true (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hwl hwok
            (hW.trans (by rw [Wscoped.ws_proj hfvc hv he, Wscoped.ws_nofv hnf])) rfl
            (top_mem hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hm)

end ConLecheX86.F2.Prove.F5.Wscoped2
