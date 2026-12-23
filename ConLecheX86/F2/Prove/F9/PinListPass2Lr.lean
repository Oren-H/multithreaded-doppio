import ConLecheX86.F2.Prove.F9.PinListPass2Base
import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.Prove.F9.BasisHitAt
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinListPass2Lr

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

/-! ## Opening the ghost value of a cut's memory under a `wpS` -/

/-! ## The slots of a pinned recursor record are inside the H area -/

/-- **Under `Facts2`, the pin record of member `i ≥ nT + nC` is a recursor record**, so the rule count slot and
every rule's first slot are inside the H area. -/
theorem lr_slots {x : LArgs} {t s : MachineData} (h : Facts2 x t s) {i : Nat} (hi : i < x.n)
    (hntc : ntcv x ≤ i) :
    recBase (x.r0 + i) + 9 < x.hs.length ∧
      ∀ q, q < nRv x i → recBase (x.r0 + i) + 10 + 8 * q < x.hs.length := by
  have hlp : x.pins.length = x.n := recsG_length h.recs
  have hip : i < x.pins.length := by omega
  have hg : recG gH (recBase (x.r0 + i)) = some x.pins[i] :=
    recsG_get h.recs (List.getElem?_eq_getElem hip)
  have hpi : PinAt x.st x.hs (recBase (x.r0 + i)) x.pins[i] := pinAt_of h.pins hg
  have e1 : pass1M x.st x.d.bw x.o x.hs x.r0 x.n =
      (ntcv x + cntR (hw x) == x.n && (List.range x.n).all fun q =>
        memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) q) (memb x q) (recBase (x.r0 + q))) := rfl
  have h1 := h.pass1
  rw [e1] at h1
  simp only [Bool.and_eq_true, beq_iff_eq, all_range_iff] at h1
  have hTle : nTv x ≤ ntcv x := by simp only [nTv, ntcv]; omega
  have hcls : clsOf (nTv x) (ntcv x) i = 3 := by
    simp only [clsOf, show ¬ i < nTv x by omega, show ¬ i < ntcv x by omega, ↓reduceIte]
  have hk3 : kindCode x.pins[i] = 3 := by
    rw [← hpi.kind, ← (memberOkM_true (h1.2 i hi)).1]; exact hcls
  have hhs : x.hs.length = cBIH := h.pins.1
  obtain ⟨cv, mI, rP, isK, rules, hpc⟩ :
      ∃ cv mI rP isK rules, x.pins[i] = .recInfo cv mI rP isK rules := by
    cases hcc : x.pins[i] with
    | recInfo cv mI rP isK rules => exact ⟨cv, mI, rP, isK, rules, rfl⟩
    | _ => rw [hcc] at hk3; simp [kindCode] at hk3
  rw [hpc] at hpi hg
  obtain ⟨-, -, -, -, -, hf⟩ := hpi
  obtain ⟨-, -, -, h9, -⟩ := hf
  obtain ⟨hgr, hru⟩ := ConLecheX86.Prove.F9.PinList.lr_recG_rec hg
  refine ⟨by rw [hhs]; exact ConLecheX86.Prove.F9.PinList.lr_gR_lt hgr, fun q hq => ?_⟩
  rw [hhs]
  have hnr : nRv x i = rules.length := h9
  exact ConLecheX86.Prove.F9.PinList.lr_ruleG_lt (hru q (by omega))

/-- **Member `i`'s four words are inside BLOCK** (the block view's `top`, which is inside the word list). -/
theorem lr_memb_lt {x : LArgs} {t s : MachineData} (h : Facts2 x t s) {i : Nat} (hi : i < x.n) :
    memb x i + 4 ≤ x.d.bw.length := by
  obtain ⟨nT, nC, nR, hT, hC, hR, hlen, hhdr, hkind, htop, hms⟩ := h.blockAt
  have eTC : ntcv x = nT + nC := by
    show cntT (hdrW x.d.bw x.o) + cntC (hdrW x.d.bw x.o) = nT + nC
    unfold cntT cntC hdrW; rw [hhdr]; omega
  have eR : cntR (hw x) = nR := by
    show cntR (hdrW x.d.bw x.o) = nR
    unfold cntR hdrW; rw [hhdr]; omega
  have hcnt := h.cnt
  have hil : i < x.block.length := by omega
  have hmw : memb x i = x.o + 1 + membersWords (x.block.take i) := by
    show memW x.d.bw x.o (ntcv x) i = _
    rw [eTC]
    exact memW_eq (by omega) hms (fun q hq => hkind q hq) i (by omega)
  have h1 := membersWords_take_succ (ms := x.block) (i := i) hil
  have h2 := BlkMember.membersWords_take_le x.block (i + 1)
  have h3 := BlkMember.ciWords_ge x.block[i]
  have h4 := h.tle
  omega

/-! ## The addresses -/

/-! ## The reads, with the rest of the assertion left to the cancellation -/

/-- `Facts2` reads only `rsp`, `r14`, `r15`, the direction flag and the `Kept` fields of the state. -/
theorem lr_facts2 {x : LArgs} {t s s' : MachineData} (h : Facts2 x t s)
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hkept : Kept t s') :
    Facts2 x t s' :=
  ⟨by rw [hrsp]; exact h.rsp, by rw [h14]; exact h.r14, by rw [h15]; exact h.r15,
   by rw [hdf]; exact h.df, hkept,
   h.cnt, h.pass1, h.blockAt, h.dec, h.recs, h.wf, h.pins, h.tle, h.blen, h.n16, h.stk, h.slack,
   h.area, h.al, h.t14, h.t15, h.accB, h.accBB, h.accBlk, h.accH, h.accLim⟩

/-! ## The region -/

set_option maxRecDepth 8192 in
/-- **The region of the cut `pin_list_ok__lr`.** -/
theorem r_lr {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k)
    (_hL : LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (_hE : (Exh.exh ConLecheX86.F2.Prove.F9.PinEq.eqeC).Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts2 x R ra t).Region (pinListX.Outcome 0 x R ra t) (.lr j) := by
  rw [code_in_text] at hk
  have hc : XInfixAt code k := hk.append_left
  xenter hc
  obtain ⟨lp0, ⟨hF, hlp0, hbx, h12, hbpn, hlink⟩, hbp, hntc, hjle, hrule⟩ := hpre
  refine ConLecheX86.Prove.F9.PinList.lr_wpS_open1 (fun tt => ?_)
  obtain ⟨hs9, hsq⟩ := lr_slots hF hbp hntc
  have hmb := lr_memb_lt hF hbp
  have hs9' : recBase x.r0 + 32 * s.regs.rbp.toBitVec.toNat + 9 < x.hs.length := by
    rwa [BasisHitAt.recBase_add] at hs9
  have haccH := hF.accH
  have haccB := hF.accBlk
  have arsp : X86WP.RdOK s.regs.rsp.toBitVec 128 := by
    rw [hF.rsp]
    exact (hF.area.guard (slack := 120) (by have := hF.stk; omega)).1
  have a12 : X86WP.RdOK s.regs.r12.toBitVec 40 := by
    rw [h12]; simp only [Pb]; rw [ConLecheX86.Prove.F9.PinList.lr_addr_rec]
    exact haccH.sub _ _ (by omega)
  have abx : X86WP.RdOK s.regs.rbx.toBitVec 24 := by
    rw [hbx]; exact haccB.sub _ _ (by omega)
  have rJ : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 j)
      (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)) (s.regs.rsp.toBitVec + 64#64) .W64
      (BitVec.ofNat 64 j) :=
    ConLecheX86.Prove.F9.PinList.lr_rd64 ⟨_, by simp only [M2, Frame]; xent⟩
  have rP : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 j)
      (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)) (s.regs.rsp.toBitVec + 32#64) .W64 (Pb x) :=
    ConLecheX86.Prove.F9.PinList.lr_rd64 ⟨_, by simp only [M2, Frame]; xent⟩
  have rNR : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 j)
      (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)) (s.regs.r12.toBitVec + 36#64) .W32
      (x.hs.getD (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 9) 0#32) :=
    ConLecheX86.Prove.F9.PinList.lr_rd_slot (a := x.S + 8192#64) (vs := x.hs)
      (q := recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 9)
      ⟨_, by simp only [M2, Frame, LCells, HCells]; xent⟩
      (by rw [h12]; simp only [Pb]; rw [BasisHitAt.recBase_add]; exact ConLecheX86.Prove.F9.PinList.lr_addr_nr x.S (recBase x.r0) _)
      hs9
  have rHI : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 j)
      (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt)) (s.regs.rbx.toBitVec + 20#64) .W32
      ((x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 2) 0#64 >>> 32).setWidth 32) :=
    ConLecheX86.Prove.F9.PinList.lr_rd_hi (a := x.d.bb) (ws := x.d.bw) (q := memb x s.regs.rbp.toBitVec.toNat + 2)
      ⟨_, by simp only [M2, Frame, LCells, DeclCells]; xent⟩
      (by rw [hbx]; exact BlkMember.addr_hi x.d.bb (memb x s.regs.rbp.toBitVec.toNat))
      (by omega)
  have hnr : nRv x s.regs.rbp.toBitVec.toNat
      = sl x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 9) := rfl
  have hsl : sl x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 9)
      = (x.hs.getD (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 9) 0#32).toNat := rfl
  have h32 : j < 2 ^ 32 := by
    have := sl_lt x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 9); omega
  have h16 := hF.n16
  have hi1 : (s.regs.rbp.toBitVec + 1#64).toNat = s.regs.rbp.toBitVec.toNat + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  xrun hc
  ·
    have hne : (BitVec.setWidth 32 (BitVec.ofNat 64 j) ==
        x.hs.getD (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 9) 0#32) = false := by assumption
    have hjlt : j < nRv x s.regs.rbp.toBitVec.toNat := by
      rw [beq_eq_false_iff_ne, ne_eq, ConLecheX86.Prove.F9.PinList.lr_cmp_eq _ h32] at hne
      omega
    have hbnd : recBase x.r0 + 32 * s.regs.rbp.toBitVec.toNat + 10 + 8 * j < x.hs.length := by
      have := hsq j hjlt; rwa [BasisHitAt.recBase_add] at this
    have aRule : X86WP.RdOK (s.regs.r12.toBitVec + BitVec.ofNat 64 j * 32#64 + 40#64) 4 := by
      rw [h12]; simp only [Pb]; rw [ConLecheX86.Prove.F9.PinList.lr_addr_rule]
      exact haccH.sub _ _ (by omega)
    have rRule : MemRd (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 j)
        (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt))
        (s.regs.r12.toBitVec + BitVec.ofNat 64 j * 32#64 + 40#64) .W32
        (x.hs.getD (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j) 0#32) :=
      ConLecheX86.Prove.F9.PinList.lr_rd_slot (a := x.S + 8192#64) (vs := x.hs)
        (q := recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j)
        ⟨_, by simp only [M2, Frame, LCells, HCells]; xent⟩
        (by rw [h12]; simp only [Pb]; rw [BasisHitAt.recBase_add]
            exact ConLecheX86.Prove.F9.PinList.lr_addr_rule x.S (recBase x.r0) _ _)
        (by rw [BasisHitAt.recBase_add]; exact hbnd)
    xrun hc
    xcut (.lt j)
    · refine ⟨x.d.bb + BitVec.ofNat 64 (8 * Lv x 0),
        ⟨lr_facts2 hF rfl rfl rfl rfl hF.kept, rfl, hbx, h12, hbpn, hlink⟩,
        hbp, hntc, hjlt, hrule, ?_, ?_, ?_, ?_⟩
      ·
        show BitVec.setWidth 64
            (x.hs.getD (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j) 0#32) =
          BitVec.ofNat 64
            (x.hs.getD (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j) 0#32).toNat
        generalize x.hs.getD (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j) 0#32 = v
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        all_goals (have := v.isLt; omega)
      ·
        rfl
      ·
        first | simp | (simp; omega)
      · intro q hq; exact absurd hq (by simp)
    · exact m2_intro1 hm
    · first | omega | (simp only [meas2]; omega)
  ·
    have heq : BitVec.setWidth 32 (BitVec.ofNat 64 j) =
        x.hs.getD (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 9) 0#32 := by assumption
    have hjeq : j = nRv x s.regs.rbp.toBitVec.toNat := by
      rw [hnr, hsl]; exact (ConLecheX86.Prove.F9.PinList.lr_cmp_eq _ h32).1 heq
    have hlinki : linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x)
        s.regs.rbp.toBitVec.toNat = true := by
      rw [linkOkM_rec hntc]
      exact all_range_iff.mpr (fun q hq => hrule q (by omega))
    xcut .l
    · refine ⟨x.d.bb + BitVec.ofNat 64 (8 * Lv x 0),
        lr_facts2 hF rfl rfl rfl rfl hF.kept, rfl, ?_, ?_, ?_, ?_⟩
      ·
        show BitVec.setWidth 64 (BitVec.setWidth 32
            (x.d.bw.getD (memb x s.regs.rbp.toBitVec.toNat + 2) 0#64 >>> 32)) <<< 4 +
            s.regs.rbx.toBitVec + 32#64 =
          x.d.bb + BitVec.ofNat 64 (8 * memb x (s.regs.rbp.toBitVec + 1#64).toNat)
        rw [hi1, hbx]
        simp only [memb, memW, show ¬ s.regs.rbp.toBitVec.toNat < ntcv x by omega,
          ↓reduceIte, hi32_eq]
        generalize x.d.bw.getD
          (memW x.d.bw x.o (ntcv x) s.regs.rbp.toBitVec.toNat + 2) 0#64 = w
        generalize memW x.d.bw x.o (ntcv x) s.regs.rbp.toBitVec.toNat = mi
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
          BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.shiftLeft_eq, Nat.reducePow]
        have := w.isLt
        omega
      ·
        show s.regs.r12.toBitVec + 128#64 =
          Pb x + BitVec.ofNat 64 (128 * (s.regs.rbp.toBitVec + 1#64).toNat)
        rw [hi1, h12, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · show (s.regs.rbp.toBitVec + 1#64).toNat ≤ x.n
        omega
      ·
        show ∀ i, i < (s.regs.rbp.toBitVec + 1#64).toNat →
          linkOkM x.st x.d.bw x.o x.hs x.r0 x.n (nTv x) (ntcv x) i = true
        rw [hi1]
        intro q hq
        rcases Nat.lt_or_ge q s.regs.rbp.toBitVec.toNat with h | h
        · exact hlink q h
        · rw [show q = s.regs.rbp.toBitVec.toNat by omega]; exact hlinki
    · exact m2_intro2 hm
    · show (x.n - (s.regs.rbp.toBitVec + 1#64).toNat) * 2 ^ 70 <
        (x.n - s.regs.rbp.toBitVec.toNat - 1) * 2 ^ 70 +
          (nRv x s.regs.rbp.toBitVec.toNat - j) * 2 ^ 35 + 2 ^ 35
      rw [hi1]
      omega

end ConLecheX86.F2.Prove.F9.PinList
