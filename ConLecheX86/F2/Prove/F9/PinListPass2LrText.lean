import ConLecheX86.F2.Prove.F9.PinListPass2Lr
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
