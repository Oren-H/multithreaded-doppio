import ConLecheX86.F2.Prove.F9.PinListPass2L
import ConLecheX86.Prove.F9.PinListSpecText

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
variable [XHost]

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
  rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xrun hk
  ·
    have hne : (BitVec.ofNat 64 x.n == 0#64) = false := by assumption
    have hn0 : x.n ≠ 0 := by
      intro e
      rw [e] at hne
      simp at hne
    have hmb0 : memb x 0 = x.o + 1 := rfl
    have hm1 : memb x 0 + 1 = x.o + 2 := by lia
    have hbnd : x.o + 2 < x.d.bw.length := by
      have h4 := (l_blk hF).2.2.2 0 (by lia)
      lia
    have hLv0 : Lv x 0 = hi32 x.d.bw (x.o + 2) := by rw [Lv, hm1]
    have ho64 : 8 * x.o + 20 < 2 ^ 64 := by lia
    xrun hk
    xcut .l
    · refine ⟨_, l_facts2 hF hF.rsp hF.r14 hF.r15 hF.df hF.kept, rfl, ?_, ?_, ?_, ?_⟩
      · show x.d.bb + BitVec.ofNat 64 (8 * x.o) + 8#64 =
          x.d.bb + BitVec.ofNat 64 (8 * memb x ((0#64 : BitVec 64)).toNat)
        rw [ConLecheX86.Prove.F9.PinList.l_add8, show ((0#64 : BitVec 64)).toNat = 0 from rfl, hmb0,
          show 8 * (x.o + 1) = 8 * x.o + 8 from by lia]
      · show s.regs.r14.toBitVec + BitVec.ofNat 64 (8192 + 4 * recBase x.r0) =
          Pb x + BitVec.ofNat 64 (128 * ((0#64 : BitVec 64)).toNat)
        rw [Pb, hr14, show ((0#64 : BitVec 64)).toNat = 0 from rfl]
        simp
      · show ((0#64 : BitVec 64)).toNat ≤ x.n
        simp
      · intro i hi
        rw [show ((0#64 : BitVec 64)).toNat = 0 from rfl] at hi
        lia
    · rw [ConLecheX86.Prove.F9.PinList.l_lp0 x.d.bb x.d.bw x.o (x.o + 2) ho64 rfl] at hm
      refine m2_intro2 (j := j) (tt := tt) ?_
      simp only [M2, Frame, lcells_def, DeclCells, Hb, Pb, hLv0]
      rw [← hr14, show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm
    · show (x.n - ((0#64 : BitVec 64)).toNat) * 2 ^ 70 < 2 ^ 90
      rw [show ((0#64 : BitVec 64)).toNat = 0 from rfl]
      lia
  ·
    have hz : BitVec.ofNat 64 x.n = 0#64 := by assumption
    have hn0 : x.n = 0 := by
      have h := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at h
      lia
    xend
    refine l_pl_retX (j := j) (lp0 := lp0) (tt := tt) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := hF.stk; lia
    · show s.regs.rsp.toBitVec + 128#64 = _
      rw [hF.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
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
        show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm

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
  have hntcle : ntcv x ≤ x.n := by have := hF.cnt; lia
  have hTle : nTv x ≤ ntcv x := by simp only [nTv, ntcv]; lia
  have hne' : True := trivial
  xrun hc
  ·
    have hne : (s.regs.rbp.toBitVec == BitVec.ofNat 64 x.n) = false := by assumption
    have hge2 : s.regs.rbp.toBitVec.ult (BitVec.ofNat 64 (ntcv x)) = false := by assumption
    have hlt : s.regs.rbp.toBitVec.toNat < x.n := by
      rw [beq_eq_false_iff_ne, ne_eq] at hne
      have := ConLecheX86.Prove.F9.PinList.l_ne_ofNat (n := x.n) (by lia) hne
      lia
    have hntc : ntcv x ≤ s.regs.rbp.toBitVec.toNat := by
      rw [ConLecheX86.Prove.F9.PinList.l_ult_ofNat _ (by lia)] at hge2
      simp only [decide_eq_false_iff_not, Nat.not_lt] at hge2
      exact hge2
    have hnr : nRv x s.regs.rbp.toBitVec.toNat < 2 ^ 32 :=
      sl_lt x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 9)
    simp only [M2, Frame]
    xrun hc
    xcut (.lr 0)
    · exact ⟨x.d.bb + BitVec.ofNat 64 (8 * Lv x 0),
        ⟨l_facts2 hF hF.rsp hF.r14 hF.r15 hF.df hF.kept, rfl, hbx, h12, hbpn, hlink⟩,
        hlt, hntc, (by lia), (by intro q hq; lia)⟩
    · refine m2_intro1 (tt := tt) ?_
      simp only [M2, Frame]
      xsep hm
    · show (x.n - s.regs.rbp.toBitVec.toNat - 1) * 2 ^ 70 +
        (nRv x s.regs.rbp.toBitVec.toNat - 0) * 2 ^ 35 + 2 ^ 35 <
        (x.n - s.regs.rbp.toBitVec.toNat) * 2 ^ 70
      lia
  ·
    have heq : s.regs.rbp.toBitVec = BitVec.ofNat 64 x.n := by assumption
    have hieq : s.regs.rbp.toBitVec.toNat = x.n := ConLecheX86.Prove.F9.PinList.l_eq_ofNat (by lia) heq
    have hall : pass2M x.st x.d.bw x.o x.hs x.r0 x.n = true :=
      pass2_true (fun i hi => hlink i (by lia))
    simp only [M2, Frame, lcells_def, DeclCells, Hb, Pb]
    rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xrun hc
    xend
    refine l_pl_retX (j := j) (lp0 := x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) (tt := tt) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := hF.stk; lia
    · show s.regs.rsp.toBitVec + 128#64 = _
      rw [hF.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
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
        show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm
  ·
    have hlt : s.regs.rbp.toBitVec.ult (BitVec.ofNat 64 (nTv x)) = true := by assumption
    have hltT : s.regs.rbp.toBitVec.toNat < nTv x := by
      rw [ConLecheX86.Prove.F9.PinList.l_ult_ofNat _ (by lia)] at hlt
      simp only [decide_eq_true_eq] at hlt
      exact hlt
    have hi1 : (s.regs.rbp.toBitVec + 1#64).toNat = s.regs.rbp.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hlinki : linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x)
        s.regs.rbp.toBitVec.toNat = true := linkOkM_type hltT
    xcut .l
    · refine ⟨x.d.bb + BitVec.ofNat 64 (8 * Lv x 0),
        l_facts2 hF hF.rsp hF.r14 hF.r15 hF.df hF.kept, rfl, ?_, ?_, ?_, ?_⟩
      · show s.regs.rbx.toBitVec + 32#64 =
          x.d.bb + BitVec.ofNat 64 (8 * memb x (s.regs.rbp.toBitVec + 1#64).toNat)
        rw [hi1, hbx, l_memb_succ (by lia), ConLecheX86.Prove.F9.PinList.l_addk _ _ 32 (by lia),
          show 8 * memb x s.regs.rbp.toBitVec.toNat + 32 =
            8 * (memb x s.regs.rbp.toBitVec.toNat + 4) from by lia]
      · show s.regs.r12.toBitVec + 128#64 =
          Pb x + BitVec.ofNat 64 (128 * (s.regs.rbp.toBitVec + 1#64).toNat)
        rw [hi1, h12, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      · show (s.regs.rbp.toBitVec + 1#64).toNat ≤ x.n
        lia
      · show ∀ i, i < (s.regs.rbp.toBitVec + 1#64).toNat →
          linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x) i = true
        rw [hi1]
        intro q hq
        rcases Nat.lt_or_ge q s.regs.rbp.toBitVec.toNat with h | h
        · exact hlink q h
        · rw [show q = s.regs.rbp.toBitVec.toNat by lia]; exact hlinki
    · exact m2_intro2 hm
    · show (x.n - (s.regs.rbp.toBitVec + 1#64).toNat) * 2 ^ 70 <
        (x.n - s.regs.rbp.toBitVec.toNat) * 2 ^ 70
      rw [hi1]
      lia
  ·
    have hge1 : s.regs.rbp.toBitVec.ult (BitVec.ofNat 64 (nTv x)) = false := by assumption
    have hlt2 : s.regs.rbp.toBitVec.ult (BitVec.ofNat 64 (ntcv x)) = true := by assumption
    have hgeT : ¬ s.regs.rbp.toBitVec.toNat < nTv x := by
      rw [ConLecheX86.Prove.F9.PinList.l_ult_ofNat _ (by lia)] at hge1
      simp only [decide_eq_false_iff_not] at hge1
      exact hge1
    have hltC : s.regs.rbp.toBitVec.toNat < ntcv x := by
      rw [ConLecheX86.Prove.F9.PinList.l_ult_ofNat _ (by lia)] at hlt2
      simp only [decide_eq_true_eq] at hlt2
      exact hlt2
    have hltN : s.regs.rbp.toBitVec.toNat < x.n := by lia
    have hmbl := l_memb_lt hF hltN
    have hmb0 := l_memb_lt hF (show 0 < x.n by lia)
    have hA := l_lps_rd hF hltN
    have hB := l_lps_rd hF (show 0 < x.n by lia)
    have hblen := hF.blen
    have htle := hF.tle
    have hr14 : s.regs.r14.toBitVec = x.S := hF.r14
    have haccBB : X86WP.RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by rw [hr14]; exact hF.accBB
    have haccBlk : X86WP.RdOK x.d.bb (8 * x.d.bw.length) := hF.accBlk
    have hLvlt : Lv x s.regs.rbp.toBitVec.toNat < 2 ^ 32 := by
      rw [Lv, hi32_eq]
      have := (x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 1) 0#64).isLt
      lia
    have hLvi : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 1) 0#64 >>> 32))).toNat
        = Lv x s.regs.rbp.toBitVec.toNat := by
      rw [ConLecheX86.Prove.F9.PinList.l_hi_toNat, Lv, hi32_eq]
    have hAddrI : x.d.bb + BitVec.setWidth 64 (BitVec.setWidth 32
          (x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 1) 0#64 >>> 32)) * 8#64
        = x.d.bb + BitVec.ofNat 64 (8 * Lv x s.regs.rbp.toBitVec.toNat) :=
      ConLecheX86.Prove.F9.PinList.l_scale8 _ _ _ hLvi hLvlt
    have accBX : X86WP.RdOK s.regs.rbx.toBitVec 16 := by
      rw [hbx]; exact haccBlk.sub _ _ (by lia)
    have accI : X86WP.RdOK (x.d.bb + BitVec.setWidth 64 (BitVec.setWidth 32
        (x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 1) 0#64 >>> 32)) * 8#64) 8 := by
      rw [hAddrI]; exact haccBlk.sub _ _ (by lia)
    have acc0 : X86WP.RdOK (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) 8 :=
      haccBlk.sub _ _ (by lia)
    have rHI : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec j
        (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)) (s.regs.rbx.toBitVec + 12#64) .W32
        ((x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 1) 0#64 >>> 32).setWidth 32) :=
      ConLecheX86.Prove.F9.PinList.l_rd_hi (a := x.d.bb) (ws := x.d.bw) (q := memb x s.regs.rbp.toBitVec.toNat + 1)
        ⟨_, by simp only [M2, Frame, lcells_def, DeclCells]; xent⟩
        (by rw [hbx]; exact ConLecheX86.Prove.F9.PinList.l_addr_hi1 x.d.bb (memb x s.regs.rbp.toBitVec.toNat))
        (by lia)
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
              8 * Lv x s.regs.rbp.toBitVec.toNat from by lia]
            exact hAddrI)
        (by rw [halves_length]; lia)
    have rC0 : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec j
        (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt))
        (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) .W32
        ((halves x.d.bw).getD (2 * Lv x 0) 0#32) :=
      ConLecheX86.Prove.F9.PinList.l_rd_slot (a := x.d.bb) (vs := halves x.d.bw) (q := 2 * Lv x 0)
        ⟨_, by simp only [M2, Frame, lcells_def, DeclCells]; rw [← words64_halves x.d.bb x.d.bw]; xent⟩
        (by rw [show 4 * (2 * Lv x 0) = 8 * Lv x 0 from by lia])
        (by rw [halves_length]; lia)
    have hstkA := hF.stk
    have hsp120 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 120 := by
      rw [hF.rsp]
      have h1 := t.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
    have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by
      rw [hF.rsp, show t.regs.rsp.toBitVec - 120#64 - 8#64 = t.regs.rsp.toBitVec - 128#64 from by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      refine (hF.area.below (n := 128) (by lia)).guard (slack := 0) ?_
      have h1 := t.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    xrun hc
    xcallHe h1 with (⟨x.d.bb, halves x.d.bw, 2 * Lv x s.regs.rbp.toBitVec.toNat + 1,
      u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0, 2 * Lv x 0 + 1,
      u32At x.d.bw (Lv x 0) 0⟩ : ConLecheX86.Prove.F9.PinList.Args1) (frame := fr)
    case hd => lia
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      exact facts2_align hF
    case hdf => exact hF.df
    case hend => intro _ _ _ h; exact h.elim
    case hstk => exact hstk0
    case hacc =>
      refine ⟨haccBlk.sub (4 * (2 * Lv x s.regs.rbp.toBitVec.toNat + 1))
          (4 * u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0) (by lia),
        haccBlk.sub (4 * (2 * Lv x 0 + 1)) (4 * u32At x.d.bw (Lv x 0) 0) (by lia)⟩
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
        rw [hAddrI, ConLecheX86.Prove.F9.PinList.l_addk _ _ 4 (by lia),
          show 8 * Lv x s.regs.rbp.toBitVec.toNat + 4 =
            4 * (2 * Lv x s.regs.rbp.toBitVec.toNat + 1) from by lia]
      · show BitVec.setWidth 64 ((halves x.d.bw).getD (2 * Lv x s.regs.rbp.toBitVec.toNat) 0#32) =
          BitVec.ofNat 64 (u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0)
        have e := halves_getD x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0
        rw [Nat.add_zero] at e
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, e]
      · show x.d.bb + BitVec.ofNat 64 (8 * Lv x 0) + 4#64 =
          x.d.bb + BitVec.ofNat 64 (4 * (2 * Lv x 0 + 1))
        rw [ConLecheX86.Prove.F9.PinList.l_addk _ _ 4 (by lia), show 8 * Lv x 0 + 4 = 4 * (2 * Lv x 0 + 1) from by lia]
      · show BitVec.setWidth 64 ((halves x.d.bw).getD (2 * Lv x 0) 0#32) =
          BitVec.ofNat 64 (u32At x.d.bw (Lv x 0) 0)
        have e := halves_getD x.d.bw (Lv x 0) 0
        rw [Nat.add_zero] at e
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, e]
      · show 2 * Lv x s.regs.rbp.toBitVec.toNat + 1 +
          u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0 ≤ (halves x.d.bw).length
        rw [halves_length]; lia
      · show 2 * Lv x 0 + 1 + u32At x.d.bw (Lv x 0) 0 ≤ (halves x.d.bw).length
        rw [halves_length]; lia
      · show u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0 < 2 ^ 60
        rw [u32At_def]; lia
      · show u32At x.d.bw (Lv x 0) 0 < 2 ^ 60
        rw [u32At_def]; lia
    case hret =>
      intro s' hres
      obtain ⟨hax, -⟩ := hres
      have hax' : s'.regs.rax.toBitVec =
          (if LpsEqRW.sl (halves x.d.bw) (2 * Lv x s.regs.rbp.toBitVec.toNat + 1)
                (u32At x.d.bw (Lv x s.regs.rbp.toBitVec.toNat) 0) =
              LpsEqRW.sl (halves x.d.bw) (2 * Lv x 0 + 1) (u32At x.d.bw (Lv x 0) 0)
            then 1#64 else 0#64) := hax
      have hi1 : (s.regs.rbp.toBitVec + 1#64).toNat = s.regs.rbp.toBitVec.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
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
        · lia
        · show s.regs.rsp.toBitVec + 128#64 = _
          rw [hF.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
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
            show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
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
            rw [hi1, hbx, l_memb_succ (by lia), ConLecheX86.Prove.F9.PinList.l_addk _ _ 32 (by lia),
              show 8 * memb x s.regs.rbp.toBitVec.toNat + 32 =
                8 * (memb x s.regs.rbp.toBitVec.toNat + 4) from by lia]
          · show s.regs.r12.toBitVec + 128#64 =
              Pb x + BitVec.ofNat 64 (128 * (s.regs.rbp.toBitVec + 1#64).toNat)
            rw [hi1, h12, BitVec.add_assoc]
            congr 1
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            lia
          · show (s.regs.rbp.toBitVec + 1#64).toNat ≤ x.n
            lia
          · show ∀ i, i < (s.regs.rbp.toBitVec + 1#64).toNat →
              linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x) i = true
            rw [hi1]
            intro q hq'
            rcases Nat.lt_or_ge q s.regs.rbp.toBitVec.toNat with h | h
            · exact hlink q h
            · rw [show q = s.regs.rbp.toBitVec.toNat by lia]; exact hlinki
        · refine m2_intro2 (j := j) (tt := tt) ?_
          simp only [M2, Frame, lcells_def, DeclCells, Hb, Pb]
          rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 from by rw [hF.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
            memRegion_split_below (n := 8) hlo8, words64_halves x.d.bb x.d.bw]
          simp only [ConLecheX86.Prove.F9.PinList.lpsEq1C, Hb, Pb, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hm
          xsep hm
        · show (x.n - (s.regs.rbp.toBitVec + 1#64).toNat) * 2 ^ 70 <
            (x.n - s.regs.rbp.toBitVec.toNat) * 2 ^ 70
          rw [hi1]
          lia

end ConLecheX86.F2.Prove.F9.PinList
