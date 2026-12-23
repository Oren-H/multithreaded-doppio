import ConLecheX86.F2.Prove.F9.PinListPass2Base
import ConLecheX86.Prove.F9.BasisHitAt
import ConLecheX86.Prove.F9.BlkMember
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinListPass2L

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl
open_if_ns ConLecheX86.F2.Prove.F9.PinsB

namespace ConLecheX86.F2.Prove.F9.PinList
open_if_ns ConLecheX86.Prove.F9.PinList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinList

/-! ## Small word facts -/

/-! ## The member walk of PASS 2 -/

/-- Member `i + 1` of a TYPE or CTOR member is four words on. -/
theorem l_memb_succ {x : LArgs} {i : Nat} (hi : i < ntcv x) : memb x (i + 1) = memb x i + 4 := by
  simp only [memb, memW, hi, ↓reduceIte, Nat.add_zero]

/-! ## `lps_eq`'s answer on the two slices is the equality of `lpsL` -/

variable [XHost]

/-- **What `Facts2`'s BLOCK view gives the member walk**: the block has `n` members, member `i` is at
`memb x i`, it decodes, and its four words are inside BLOCK. -/
theorem l_blk {x : LArgs} {t s : MachineData} (h : Facts2 x t s) :
    x.block.length = x.n ∧
      (∀ i, i ≤ x.n → memb x i = x.o + 1 + membersWords (x.block.take i)) ∧
      (∀ i (hi : i < x.block.length), MemberAt x.d.bw x.d.top (memb x i) x.block[i]) ∧
      (∀ i, i < x.n → memb x i + 4 ≤ x.d.top) := by
  obtain ⟨nT, nC, nR, hT16, hC16, hR16, hlen, hhdr, hkind, htop, hms⟩ := h.blockAt
  have eC : ntcv x = nT + nC := by
    simp only [ntcv, hw, cntT, cntC, hdrW]; rw [hhdr]; omega
  have eR : cntR (hw x) = nR := by
    simp only [cntR, hw, hdrW]; rw [hhdr]; omega
  have hcnt := h.cnt
  rw [eC, eR] at hcnt
  have hlen' : x.block.length = x.n := by omega
  have hmw : ∀ i, i ≤ x.block.length → memb x i = x.o + 1 + membersWords (x.block.take i) := by
    intro i hi
    simp only [memb, eC]
    exact memW_eq (by omega) hms (fun i hi => hkind i hi) i hi
  refine ⟨hlen', fun i hi => hmw i (by omega), fun i hi => ?_, fun i hi => ?_⟩
  · have hg := MembersAt.get hms i hi
    rw [← hmw i (Nat.le_of_lt hi)] at hg
    exact hg
  · have hib : i < x.block.length := by omega
    rw [hmw i (by omega)]
    have h1 := membersWords_take_succ hib
    have h2 := ConLecheX86.Prove.F9.PinList.l_mw_take_le x.block (i + 1)
    have h3 := ConLecheX86.Prove.F9.PinList.l_ciWords_ge x.block[i]
    omega

/-! ## A member's level-parameter list, inside BLOCK -/

/-- **Member `i`'s level-parameter list is inside BLOCK**, read as u32 cells of `halves`. -/
theorem l_lps_rd {x : LArgs} {t s : MachineData} (h : Facts2 x t s) {i : Nat} (hi : i < x.n) :
    2 * Lv x i + 1 + u32At x.d.bw (Lv x i) 0 ≤ 2 * x.d.bw.length := by
  obtain ⟨hlen, -, hmem, -⟩ := l_blk h
  have hib : i < x.block.length := by omega
  have hl := ConLecheX86.Prove.F9.PinList.l_lps_of_member (hmem i hib)
  obtain ⟨h1, h2, -⟩ := hl
  have htle := h.tle
  show 2 * hi32 x.d.bw (memb x i + 1) + 1 +
    u32At x.d.bw (hi32 x.d.bw (memb x i + 1)) 0 ≤ 2 * x.d.bw.length
  rw [h2]
  simp only [lpsWords] at h1
  omega

/-! ## The existentials of the cuts' memory, inside a `wpS` -/

theorem l_wpS3 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {x : LArgs} {R : SepProp} {ra : Int64} {t : MachineData} {rsp : BitVec 64}
    (h : ∀ j lp0 tt : BitVec 64, wpS p Q E s (SepProp.Satisfies (M2 x R ra t rsp j lp0 tt))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ j : BitVec 64, ∃∗ lp0 : BitVec 64, ∃∗ tt : BitVec 64,
      M2 x R ra t rsp j lp0 tt)) := by
  intro m hm
  obtain ⟨j, lp0, tt, hm'⟩ := m2_elim3 hm
  exact h j lp0 tt m hm'

theorem l_wpS2 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {x : LArgs} {R : SepProp} {ra : Int64} {t : MachineData} {rsp lp0 : BitVec 64}
    (h : ∀ j tt : BitVec 64, wpS p Q E s (SepProp.Satisfies (M2 x R ra t rsp j lp0 tt))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ j : BitVec 64, ∃∗ tt : BitVec 64,
      M2 x R ra t rsp j lp0 tt)) := by
  intro m hm
  obtain ⟨j, tt, hm'⟩ := m2_elim2 hm
  exact h j tt m hm'

/-! ## The frame may be read and written -/

theorem l_wrF {x : LArgs} {t s : MachineData} (h : Facts2 x t s) :
    X86WP.WrOK s.regs.rsp.toBitVec 128 := by
  refine (h.area.guard (slack := 128) h.stk).2.within ?_
  rw [h.rsp]
  bv_omega

theorem l_rdF {x : LArgs} {t s : MachineData} (h : Facts2 x t s) :
    X86WP.RdOK s.regs.rsp.toBitVec 128 := X86WP.RdOK.of_wr (l_wrF h)

theorem l_r14 {x : LArgs} {t s : MachineData} (h : Facts2 x t s) (hS : t.regs.r14.toBitVec = x.S) :
    s.regs.r14 = t.regs.r14 := UInt64.toBitVec_inj.mp (h.r14.trans hS.symm)

theorem l_r15 {x : LArgs} {t s : MachineData} (h : Facts2 x t s) (hS : t.regs.r15.toBitVec = x.B) :
    s.regs.r15 = t.regs.r15 := UInt64.toBitVec_inj.mp (h.r15.trans hS.symm)

/-- The facts travel to every state with the same frame pointer, `r14`, `r15`, flag and `Kept`. -/
theorem l_facts2 {x : LArgs} {t s s' : MachineData} (h : Facts2 x t s)
    (hsp : s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120#64)
    (h14 : s'.regs.r14.toBitVec = x.S) (h15 : s'.regs.r15.toBitVec = x.B)
    (hdf : s'.df = false) (hkept : Kept t s') : Facts2 x t s' :=
  { h with rsp := hsp, r14 := h14, r15 := h15, df := hdf, kept := hkept }

/-- **Member `i`'s four words are inside BLOCK's word list** (`l_blk` and `Facts2.tle`). -/
theorem l_memb_lt {x : LArgs} {t s : MachineData} (h : Facts2 x t s) {i : Nat} (hi : i < x.n) :
    memb x i + 4 ≤ x.d.bw.length := by
  have h4 := (l_blk h).2.2.2 i hi
  have := h.tle
  omega

/-- **The end of the function in the X form** (`pl_ret` through `l_outX`). -/
theorem l_pl_retX {x : LArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {j lp0 tt : BitVec 64}
    (hlo : x.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if pinListOk x.blk x.pins then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      Frame x (t.regs.rsp.toBitVec - 120#64) t j lp0 tt ∗ (LCells x (t.regs.rsp.toBitVec - 120#64) ∗ R)) :
    pinListX.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.Prove.F9.PinList.l_outX ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [pinListC, BitVec.sub_zero] at hm ⊢
  have hm' : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((Frame x (t.regs.rsp.toBitVec - 120#64) t j lp0 tt ∗ LCells x (t.regs.rsp.toBitVec - 120#64)) ∗ R) := by
    rw [memRegion_zero, emp_sepConj]
    refine Satisfies.mono ?_ hm
    xent
  refine Satisfies.mono ?_ hm'
  exact sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (entails_refl _) (sepConj_mono_left (lcells_close j lp0 tt hlo)))

set_option maxHeartbeats 1000000 in
theorem r_links {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k)
    (h1 : lpsEq1C.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 x R ra t).Region (pinListX.Outcome 0 x R ra t) .links := by
  rw [code_in_text] at hk
  replace hk := X86WP.infix_append_left hk
  xenter hk
  clear hmem
  have hF : Facts2 x t s := hpre
  have hwrF : X86WP.WrOK s.regs.rsp.toBitVec 128 := l_wrF hF
  have hrdF : X86WP.RdOK s.regs.rsp.toBitVec 128 := l_rdF hF
  have hr14 : s.regs.r14.toBitVec = x.S := hF.r14
  have haccBB : X86WP.RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by rw [hr14]; exact hF.accBB
  have haccBlk : X86WP.RdOK x.d.bb (8 * x.d.bw.length) := hF.accBlk
  have hblen : x.d.bw.length < 2 ^ 58 := hF.blen
  have htle : x.d.top ≤ x.d.bw.length := hF.tle
  have hn16 : x.n < 2 ^ 16 := hF.n16
  refine l_wpS3 fun j lp0 tt => ?_
  simp only [M2, Frame, lcells_def, DeclCells, Hb, Pb]
  rw [← hr14]
  rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; bv_omega]
  xrun hk
  ·
    have hne : (BitVec.ofNat 64 x.n == 0#64) = false := by assumption
    have hn0 : x.n ≠ 0 := by
      intro e
      rw [e] at hne
      simp at hne
    have hmb0 : memb x 0 = x.o + 1 := rfl
    have hm1 : memb x 0 + 1 = x.o + 2 := by omega
    have hbnd : x.o + 2 < x.d.bw.length := by
      have h4 := (l_blk hF).2.2.2 0 (by omega)
      omega
    have hLv0 : Lv x 0 = hi32 x.d.bw (x.o + 2) := by rw [Lv, hm1]
    have ho64 : 8 * x.o + 20 < 2 ^ 64 := by omega
    xrun hk
    xcut .l
    · refine ⟨_, l_facts2 hF hF.rsp hF.r14 hF.r15 hF.df hF.kept, rfl, ?_, ?_, ?_, ?_⟩
      · show x.d.bb + BitVec.ofNat 64 (8 * x.o) + 8#64 =
          x.d.bb + BitVec.ofNat 64 (8 * memb x ((0#64 : BitVec 64)).toNat)
        rw [ConLecheX86.Prove.F9.PinList.l_add8, show ((0#64 : BitVec 64)).toNat = 0 from rfl, hmb0,
          show 8 * (x.o + 1) = 8 * x.o + 8 from by omega]
      · show s.regs.r14.toBitVec + BitVec.ofNat 64 (8192 + 4 * recBase x.r0) =
          Pb x + BitVec.ofNat 64 (128 * ((0#64 : BitVec 64)).toNat)
        rw [Pb, hr14, show ((0#64 : BitVec 64)).toNat = 0 from rfl]
        simp
      · show ((0#64 : BitVec 64)).toNat ≤ x.n
        simp
      · intro i hi
        rw [show ((0#64 : BitVec 64)).toNat = 0 from rfl] at hi
        omega
    · rw [ConLecheX86.Prove.F9.PinList.l_lp0 x.d.bb x.d.bw x.o (x.o + 2) ho64 rfl] at hm
      refine m2_intro2 (j := j) (tt := tt) ?_
      simp only [M2, Frame, lcells_def, DeclCells, Hb, Pb, hLv0]
      rw [← hr14, show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; bv_omega]
      xsep hm
    · show (x.n - ((0#64 : BitVec 64)).toNat) * 2 ^ 70 < 2 ^ 90
      rw [show ((0#64 : BitVec 64)).toNat = 0 from rfl]
      omega
  ·
    have hz : BitVec.ofNat 64 x.n = 0#64 := by assumption
    have hn0 : x.n = 0 := by
      have h := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at h
      omega
    xend
    refine l_pl_retX (j := j) (lp0 := lp0) (tt := tt) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := hF.stk; omega
    · show s.regs.rsp.toBitVec + 128#64 = _
      rw [hF.rsp]; bv_omega
    · exact hF.df
    · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · show s.regs.r14 = t.regs.r14
        exact l_r14 hF hF.t14
      · show s.regs.r15 = t.regs.r15
        exact l_r15 hF hF.t15
    · exact hF.kept
    · show (1#64 : BitVec 64) = _
      rw [pass2_answer hF, pass2M_def]
      simp [hn0]
    · simp only [Frame, lcells_def, DeclCells, Hb, Pb]
      rw [← hr14, show t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec from hF.rsp.symm,
        show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; bv_omega]
      xsep hm

/-! ## The region of the cut `pin_list_ok__l` (the member loop) -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem r_l {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k)
    (h1 : lpsEq1C.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 x R ra t).Region (pinListX.Outcome 0 x R ra t) .l := by
  rw [code_in_text] at hk
  have hc : XInfixAt code k := hk.append_left
  xenter hc
  obtain ⟨lp0, hF, hlp0, hbx, h12, hbpn, hlink⟩ := hpre
  subst hlp0
  refine l_wpS2 fun j tt => ?_
  have hrdF : X86WP.RdOK s.regs.rsp.toBitVec 128 := l_rdF hF
  have hwrF : X86WP.WrOK s.regs.rsp.toBitVec 128 := l_wrF hF
  have hn16 := hF.n16
  have rN : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec j
      (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)) (s.regs.rsp.toBitVec + 40#64) .W64
      (BitVec.ofNat 64 x.n) := ConLecheX86.Prove.F9.PinList.l_rd64 ⟨_, by simp only [M2, Frame]; xent⟩
  have rT : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec j
      (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)) (s.regs.rsp.toBitVec + 48#64) .W64
      (BitVec.ofNat 64 (nTv x)) := ConLecheX86.Prove.F9.PinList.l_rd64 ⟨_, by simp only [M2, Frame]; xent⟩
  have rTC : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec j
      (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)) (s.regs.rsp.toBitVec + 56#64) .W64
      (BitVec.ofNat 64 (ntcv x)) := ConLecheX86.Prove.F9.PinList.l_rd64 ⟨_, by simp only [M2, Frame]; xent⟩
  have hntcle : ntcv x ≤ x.n := by have := hF.cnt; omega
  have hTle : nTv x ≤ ntcv x := by simp only [nTv, ntcv]; omega
  have hne' : True := trivial
  xrun hc
  ·
    have hne : (s.regs.rbp.toBitVec == BitVec.ofNat 64 x.n) = false := by assumption
    have hge2 : s.regs.rbp.toBitVec.ult (BitVec.ofNat 64 (ntcv x)) = false := by assumption
    have hlt : s.regs.rbp.toBitVec.toNat < x.n := by
      rw [beq_eq_false_iff_ne, ne_eq] at hne
      have := ConLecheX86.Prove.F9.PinList.l_ne_ofNat (n := x.n) (by omega) hne
      omega
    have hntc : ntcv x ≤ s.regs.rbp.toBitVec.toNat := by
      rw [ConLecheX86.Prove.F9.PinList.l_ult_ofNat _ (by omega)] at hge2
      simp only [decide_eq_false_iff_not, Nat.not_lt] at hge2
      exact hge2
    have hnr : nRv x s.regs.rbp.toBitVec.toNat < 2 ^ 32 :=
      sl_lt x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 9)
    simp only [M2, Frame]
    xrun hc
    xcut (.lr 0)
    · exact ⟨x.d.bb + BitVec.ofNat 64 (8 * Lv x 0),
        ⟨l_facts2 hF hF.rsp hF.r14 hF.r15 hF.df hF.kept, rfl, hbx, h12, hbpn, hlink⟩,
        hlt, hntc, (by omega), (by intro q hq; omega)⟩
    · refine m2_intro1 (tt := tt) ?_
      simp only [M2, Frame]
      xsep hm
    · show (x.n - s.regs.rbp.toBitVec.toNat - 1) * 2 ^ 70 +
        (nRv x s.regs.rbp.toBitVec.toNat - 0) * 2 ^ 35 + 2 ^ 35 <
        (x.n - s.regs.rbp.toBitVec.toNat) * 2 ^ 70
      omega
  ·
    have heq : s.regs.rbp.toBitVec = BitVec.ofNat 64 x.n := by assumption
    have hieq : s.regs.rbp.toBitVec.toNat = x.n := ConLecheX86.Prove.F9.PinList.l_eq_ofNat (by omega) heq
    have hall : pass2M x.st x.d.bw x.o x.hs x.r0 x.n = true :=
      pass2_true (fun i hi => hlink i (by omega))
    simp only [M2, Frame, lcells_def, DeclCells, Hb, Pb]
    rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; bv_omega]
    xrun hc
    xend
    refine l_pl_retX (j := j) (lp0 := x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) (tt := tt) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := hF.stk; omega
    · show s.regs.rsp.toBitVec + 128#64 = _
      rw [hF.rsp]; bv_omega
    · exact hF.df
    · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · show s.regs.r14 = t.regs.r14
        exact l_r14 hF hF.t14
      · show s.regs.r15 = t.regs.r15
        exact l_r15 hF hF.t15
    · exact hF.kept
    · show (1#64 : BitVec 64) = _
      rw [pass2_answer hF, hall]
      simp
    · simp only [Frame, lcells_def, DeclCells, Hb, Pb]
      rw [show t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec from hF.rsp.symm,
        show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; bv_omega]
      xsep hm
  ·
    have hlt : s.regs.rbp.toBitVec.ult (BitVec.ofNat 64 (nTv x)) = true := by assumption
    have hltT : s.regs.rbp.toBitVec.toNat < nTv x := by
      rw [ConLecheX86.Prove.F9.PinList.l_ult_ofNat _ (by omega)] at hlt
      simp only [decide_eq_true_eq] at hlt
      exact hlt
    have hi1 : (s.regs.rbp.toBitVec + 1#64).toNat = s.regs.rbp.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hlinki : linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x)
        s.regs.rbp.toBitVec.toNat = true := linkOkM_type hltT
    xcut .l
    · refine ⟨x.d.bb + BitVec.ofNat 64 (8 * Lv x 0),
        l_facts2 hF hF.rsp hF.r14 hF.r15 hF.df hF.kept, rfl, ?_, ?_, ?_, ?_⟩
      · show s.regs.rbx.toBitVec + 32#64 =
          x.d.bb + BitVec.ofNat 64 (8 * memb x (s.regs.rbp.toBitVec + 1#64).toNat)
        rw [hi1, hbx, l_memb_succ (by omega), ConLecheX86.Prove.F9.PinList.l_addk _ _ 32 (by omega),
          show 8 * memb x s.regs.rbp.toBitVec.toNat + 32 =
            8 * (memb x s.regs.rbp.toBitVec.toNat + 4) from by omega]
      · show s.regs.r12.toBitVec + 128#64 =
          Pb x + BitVec.ofNat 64 (128 * (s.regs.rbp.toBitVec + 1#64).toNat)
        rw [hi1, h12, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · show (s.regs.rbp.toBitVec + 1#64).toNat ≤ x.n
        omega
      · show ∀ i, i < (s.regs.rbp.toBitVec + 1#64).toNat →
          linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x) i = true
        rw [hi1]
        intro q hq
        rcases Nat.lt_or_ge q s.regs.rbp.toBitVec.toNat with h | h
        · exact hlink q h
        · rw [show q = s.regs.rbp.toBitVec.toNat by omega]; exact hlinki
    · exact m2_intro2 hm
    · show (x.n - (s.regs.rbp.toBitVec + 1#64).toNat) * 2 ^ 70 <
        (x.n - s.regs.rbp.toBitVec.toNat) * 2 ^ 70
      rw [hi1]
      omega
  ·
    have hge1 : s.regs.rbp.toBitVec.ult (BitVec.ofNat 64 (nTv x)) = false := by assumption
    have hlt2 : s.regs.rbp.toBitVec.ult (BitVec.ofNat 64 (ntcv x)) = true := by assumption
    have hgeT : ¬ s.regs.rbp.toBitVec.toNat < nTv x := by
      rw [ConLecheX86.Prove.F9.PinList.l_ult_ofNat _ (by omega)] at hge1
      simp only [decide_eq_false_iff_not] at hge1
      exact hge1
    have hltC : s.regs.rbp.toBitVec.toNat < ntcv x := by
      rw [ConLecheX86.Prove.F9.PinList.l_ult_ofNat _ (by omega)] at hlt2
      simp only [decide_eq_true_eq] at hlt2
      exact hlt2
    have hltN : s.regs.rbp.toBitVec.toNat < x.n := by omega
    have hmbl := l_memb_lt hF hltN
    have hmb0 := l_memb_lt hF (show 0 < x.n by omega)
    have hA := l_lps_rd hF hltN
    have hB := l_lps_rd hF (show 0 < x.n by omega)
    have hblen := hF.blen
    have htle := hF.tle
    have hr14 : s.regs.r14.toBitVec = x.S := hF.r14
    have haccBB : X86WP.RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by rw [hr14]; exact hF.accBB
    have haccBlk : X86WP.RdOK x.d.bb (8 * x.d.bw.length) := hF.accBlk
    have hLvlt : Lv x s.regs.rbp.toBitVec.toNat < 2 ^ 32 := by
      rw [Lv, hi32_eq]
      have := (x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 1) 0#64).isLt
      omega
    have hLvi : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 1) 0#64 >>> 32))).toNat
        = Lv x s.regs.rbp.toBitVec.toNat := by
      rw [ConLecheX86.Prove.F9.PinList.l_hi_toNat, Lv, hi32_eq]
    have hAddrI : x.d.bb + BitVec.setWidth 64 (BitVec.setWidth 32
          (x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 1) 0#64 >>> 32)) * 8#64
        = x.d.bb + BitVec.ofNat 64 (8 * Lv x s.regs.rbp.toBitVec.toNat) :=
      ConLecheX86.Prove.F9.PinList.l_scale8 _ _ _ hLvi hLvlt
    have accBX : X86WP.RdOK s.regs.rbx.toBitVec 16 := by
      rw [hbx]; exact haccBlk.sub _ _ (by omega)
    have accI : X86WP.RdOK (x.d.bb + BitVec.setWidth 64 (BitVec.setWidth 32
        (x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 1) 0#64 >>> 32)) * 8#64) 8 := by
      rw [hAddrI]; exact haccBlk.sub _ _ (by omega)
    have acc0 : X86WP.RdOK (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) 8 :=
      haccBlk.sub _ _ (by omega)
    have rHI : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec j
        (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)) (s.regs.rbx.toBitVec + 12#64) .W32
        ((x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 1) 0#64 >>> 32).setWidth 32) :=
      ConLecheX86.Prove.F9.PinList.l_rd_hi (a := x.d.bb) (ws := x.d.bw) (q := memb x s.regs.rbp.toBitVec.toNat + 1)
        ⟨_, by simp only [M2, Frame, lcells_def, DeclCells]; xent⟩
        (by rw [hbx]; exact ConLecheX86.Prove.F9.PinList.l_addr_hi1 x.d.bb (memb x s.regs.rbp.toBitVec.toNat))
        (by omega)
    have rBB : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec j
        (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)) (s.regs.r14.toBitVec + 1112#64) .W64 x.d.bb :=
      ConLecheX86.Prove.F9.PinList.l_rd64 ⟨_, by rw [hr14]; simp only [M2, Frame, lcells_def, DeclCells]; xent⟩
    have rLP : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec j
        (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)) (s.regs.rsp.toBitVec + 72#64) .W64
        (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) :=
      ConLecheX86.Prove.F9.PinList.l_rd64 ⟨_, by simp only [M2, Frame]; xent⟩
    have rCI : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec j
        (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt))
        (x.d.bb + BitVec.setWidth 64 (BitVec.setWidth 32
          (x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 1) 0#64 >>> 32)) * 8#64) .W32
        ((halves x.d.bw).getD (2 * Lv x s.regs.rbp.toBitVec.toNat) 0#32) :=
      ConLecheX86.Prove.F9.PinList.l_rd_slot (a := x.d.bb) (vs := halves x.d.bw)
        (q := 2 * Lv x s.regs.rbp.toBitVec.toNat)
        ⟨_, by simp only [M2, Frame, lcells_def, DeclCells]; rw [← words64_halves x.d.bb x.d.bw]; xent⟩
        (by rw [show 4 * (2 * Lv x s.regs.rbp.toBitVec.toNat) =
              8 * Lv x s.regs.rbp.toBitVec.toNat from by omega]
            exact hAddrI)
        (by rw [halves_length]; omega)
    have rC0 : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec j
        (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt))
        (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) .W32
        ((halves x.d.bw).getD (2 * Lv x 0) 0#32) :=
      ConLecheX86.Prove.F9.PinList.l_rd_slot (a := x.d.bb) (vs := halves x.d.bw) (q := 2 * Lv x 0)
        ⟨_, by simp only [M2, Frame, lcells_def, DeclCells]; rw [← words64_halves x.d.bb x.d.bw]; xent⟩
        (by rw [show 4 * (2 * Lv x 0) = 8 * Lv x 0 from by omega])
        (by rw [halves_length]; omega)
    have hstkA := hF.stk
    have hsp120 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 120 := by
      rw [hF.rsp]
      have h1 := t.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
    have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by
      rw [hF.rsp, show t.regs.rsp.toBitVec - 120#64 - 8#64 = t.regs.rsp.toBitVec - 128#64 from by
        bv_omega]
      refine (hF.area.below (n := 128) (by omega)).guard (slack := 0) ?_
      have h1 := t.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    xrun hc
    xcallHe h1 with (⟨x.d.bb, halves x.d.bw, 2 * Lv x s.regs.rbp.toBitVec.toNat + 1,
      u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0, 2 * Lv x 0 + 1,
      u32At x.d.bw (Lv x 0) 0⟩ : ConLecheX86.Prove.F9.PinList.Args1) (frame := fr)
    case hd => omega
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      exact facts2_align hF
    case hdf => exact hF.df
    case hend => intro _ _ _ h; exact h.elim
    case hstk => exact hstk0
    case hacc =>
      refine ⟨haccBlk.sub (4 * (2 * Lv x s.regs.rbp.toBitVec.toNat + 1))
          (4 * u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0) (by omega),
        haccBlk.sub (4 * (2 * Lv x 0 + 1)) (4 * u32At x.d.bw (Lv x 0) 0) (by omega)⟩
    case hmem =>
      simp only [ConLecheX86.Prove.F9.PinList.lpsEq1C, M2, Frame, lcells_def, DeclCells, BitVec.sub_zero, memRegion_zero,
        emp_sepConj]
      rw [memRegion_split_below (n := 8) hlo8, ← words64_halves x.d.bb x.d.bw]
      xent
    case hargs =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show x.d.bb + BitVec.setWidth 64 (BitVec.setWidth 32
            (x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 1) 0#64 >>> 32)) * 8#64 + 4#64 =
          x.d.bb + BitVec.ofNat 64 (4 * (2 * Lv x s.regs.rbp.toBitVec.toNat + 1))
        rw [hAddrI, ConLecheX86.Prove.F9.PinList.l_addk _ _ 4 (by omega),
          show 8 * Lv x s.regs.rbp.toBitVec.toNat + 4 =
            4 * (2 * Lv x s.regs.rbp.toBitVec.toNat + 1) from by omega]
      · show BitVec.setWidth 64 ((halves x.d.bw).getD (2 * Lv x s.regs.rbp.toBitVec.toNat) 0#32) =
          BitVec.ofNat 64 (u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0)
        have e := halves_getD x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0
        rw [Nat.add_zero] at e
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, e]
      · show x.d.bb + BitVec.ofNat 64 (8 * Lv x 0) + 4#64 =
          x.d.bb + BitVec.ofNat 64 (4 * (2 * Lv x 0 + 1))
        rw [ConLecheX86.Prove.F9.PinList.l_addk _ _ 4 (by omega), show 8 * Lv x 0 + 4 = 4 * (2 * Lv x 0 + 1) from by omega]
      · show BitVec.setWidth 64 ((halves x.d.bw).getD (2 * Lv x 0) 0#32) =
          BitVec.ofNat 64 (u32At x.d.bw (Lv x 0) 0)
        have e := halves_getD x.d.bw (Lv x 0) 0
        rw [Nat.add_zero] at e
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, e]
      · show 2 * Lv x s.regs.rbp.toBitVec.toNat + 1 +
          u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0 ≤ (halves x.d.bw).length
        rw [halves_length]; omega
      · show 2 * Lv x 0 + 1 + u32At x.d.bw (Lv x 0) 0 ≤ (halves x.d.bw).length
        rw [halves_length]; omega
      · show u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0 < 2 ^ 60
        rw [u32At_def]; omega
      · show u32At x.d.bw (Lv x 0) 0 < 2 ^ 60
        rw [u32At_def]; omega
    case hret =>
      intro s' hres
      obtain ⟨hax, -⟩ := hres
      have hax' : s'.regs.rax.toBitVec =
          (if LpsEqRW.sl (halves x.d.bw) (2 * Lv x s.regs.rbp.toBitVec.toNat + 1)
                (u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0) =
              LpsEqRW.sl (halves x.d.bw) (2 * Lv x 0 + 1) (u32At x.d.bw (Lv x 0) 0)
            then 1#64 else 0#64) := hax
      have hi1 : (s.regs.rbp.toBitVec + 1#64).toNat = s.regs.rbp.toBitVec.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; bv_omega]
      xrun hc
      ·
        have hz : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
        have hq : ¬ (LpsEqRW.sl (halves x.d.bw) (2 * Lv x s.regs.rbp.toBitVec.toNat + 1)
              (u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0) =
            LpsEqRW.sl (halves x.d.bw) (2 * Lv x 0 + 1) (u32At x.d.bw (Lv x 0) 0)) := by
          intro he
          simp only [he, ↓reduceIte] at hax'
          rw [hax'] at hz
          simp at hz
        have hlinki : linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x)
            s.regs.rbp.toBitVec.toNat = false := by
          rw [linkOkM_ctor hgeT hltC]
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro he
          exact hq ((ConLecheX86.Prove.F9.PinList.l_slices_iff x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) (Lv x 0) hA hB).mpr he)
        have hfalse : pass2M x.st x.d.bw x.o x.hs x.r0 x.n = false := pass2_false hltN hlinki
        xend
        refine l_pl_retX (j := j) (lp0 := x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) (tt := tt)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · omega
        · show s.regs.rsp.toBitVec + 128#64 = _
          rw [hF.rsp]; bv_omega
        · rfl
        · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
          · show s.regs.r14 = t.regs.r14
            exact l_r14 hF hF.t14
          · show s.regs.r15 = t.regs.r15
            exact l_r15 hF hF.t15
        · exact hF.kept
        · show (0#64 : BitVec 64) = _
          rw [pass2_answer hF, hfalse]
          simp
        · simp only [Frame, lcells_def, DeclCells, Hb, Pb]
          rw [show t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec from hF.rsp.symm,
            show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; bv_omega,
            memRegion_split_below (n := 8) hlo8, words64_halves x.d.bb x.d.bw]
          simp only [ConLecheX86.Prove.F9.PinList.lpsEq1C, Hb, Pb, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hm
          xsep hm
      ·
        have hz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
        have hq : LpsEqRW.sl (halves x.d.bw) (2 * Lv x s.regs.rbp.toBitVec.toNat + 1)
              (u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0) =
            LpsEqRW.sl (halves x.d.bw) (2 * Lv x 0 + 1) (u32At x.d.bw (Lv x 0) 0) := by
          by_cases he : LpsEqRW.sl (halves x.d.bw) (2 * Lv x s.regs.rbp.toBitVec.toNat + 1)
              (u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0) =
            LpsEqRW.sl (halves x.d.bw) (2 * Lv x 0 + 1) (u32At x.d.bw (Lv x 0) 0)
          · exact he
          · exfalso
            simp only [he, ↓reduceIte] at hax'
            rw [hax'] at hz
            simp at hz
        have hlinki : linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x)
            s.regs.rbp.toBitVec.toNat = true := by
          rw [linkOkM_ctor hgeT hltC, beq_iff_eq]
          exact (ConLecheX86.Prove.F9.PinList.l_slices_iff x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) (Lv x 0) hA hB).mp hq
        xcut .l
        · refine ⟨x.d.bb + BitVec.ofNat 64 (8 * Lv x 0),
            l_facts2 hF hF.rsp hF.r14 hF.r15 rfl hF.kept, rfl, ?_, ?_, ?_, ?_⟩
          · show s.regs.rbx.toBitVec + 32#64 =
              x.d.bb + BitVec.ofNat 64 (8 * memb x (s.regs.rbp.toBitVec + 1#64).toNat)
            rw [hi1, hbx, l_memb_succ (by omega), ConLecheX86.Prove.F9.PinList.l_addk _ _ 32 (by omega),
              show 8 * memb x s.regs.rbp.toBitVec.toNat + 32 =
                8 * (memb x s.regs.rbp.toBitVec.toNat + 4) from by omega]
          · show s.regs.r12.toBitVec + 128#64 =
              Pb x + BitVec.ofNat 64 (128 * (s.regs.rbp.toBitVec + 1#64).toNat)
            rw [hi1, h12, BitVec.add_assoc]
            congr 1
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          · show (s.regs.rbp.toBitVec + 1#64).toNat ≤ x.n
            omega
          · show ∀ i, i < (s.regs.rbp.toBitVec + 1#64).toNat →
              linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x) i = true
            rw [hi1]
            intro q hq'
            rcases Nat.lt_or_ge q s.regs.rbp.toBitVec.toNat with h | h
            · exact hlink q h
            · rw [show q = s.regs.rbp.toBitVec.toNat by omega]; exact hlinki
        · refine m2_intro2 (j := j) (tt := tt) ?_
          simp only [M2, Frame, lcells_def, DeclCells, Hb, Pb]
          rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; bv_omega,
            memRegion_split_below (n := 8) hlo8, words64_halves x.d.bb x.d.bw]
          simp only [ConLecheX86.Prove.F9.PinList.lpsEq1C, Hb, Pb, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hm
          xsep hm
        · show (x.n - (s.regs.rbp.toBitVec + 1#64).toNat) * 2 ^ 70 <
            (x.n - s.regs.rbp.toBitVec.toNat) * 2 ^ 70
          rw [hi1]
          omega

end ConLecheX86.F2.Prove.F9.PinList
