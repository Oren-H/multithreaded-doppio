import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.F2.Prove.Walk.LiftLooseCuts
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.HotLemmas2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.LiftLoose

open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftLoose ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LiftCode

variable [XHost]

omit [XHost] in
theorem rLoose_lbr32 (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 16 (us.getD j 0#32 >>> 16))).toNat =
      ConLecheX86.Prove.Store.fld (hdrAt us j) 16 16 := by
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  show (us.getD j 0#32).toNat / 2 ^ 16 % 2 ^ 16 % 2 ^ 32 = (us.getD j 0#32).toNat % 2 ^ 64 / 2 ^ 16 % 2 ^ 16
  have := (us.getD j 0#32).isLt
  lia

omit [XHost] in
/-- The same, zero-extended to 64 bits (`cmpq $65535, %r8`, `cmpq %rdx, %r8`). -/
theorem rLoose_lbr2 (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (us.getD j 0#32 >>> 16)))).toNat =
      ConLecheX86.Prove.Store.fld (hdrAt us j) 16 16 := by
  rw [BitVec.toNat_setWidth, rLoose_lbr32]
  have : ConLecheX86.Prove.Store.fld (hdrAt us j) 16 16 < 2 ^ 16 := by
    unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
  lia

set_option maxHeartbeats 1000000 in
/-- **The region of the entry**: `amount = 0` or the cutoff returns `e` with the store unchanged; else on to
`lift_loose__go` with the cutoff false. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (x : LooseArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (looseCuts V mk dd x R ra t).Region ((liftLooseKC V mk dd).Outcome (dd + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE⟩ := hpre
  obtain ⟨⟨⟨hiok, hvok, hrdi, hdec, hlen, hnw, hsl, hlim, hstkb⟩, hr16⟩, ⟨hacc, hvacc, hwA⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have hlbr := LiftGo.range_half hiok hv
  obtain ⟨-, -, hk32, hk32'⟩ := LiftGo.node_words hiok hv
  have hrdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by
    rw [hdi]; have := Node.units_pos (.e v); simp only [Handle] at hk32 ⊢; lia
  have hrdi2 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hk32'
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  have hL : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))).toNat = x.st.lbr t.regs.rdi.toBitVec.toNat := by
    rw [rLoose_lbr2, hdi]; exact hlbr
  have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = t.regs.rdi.toBitVec.toNat := by
    rw [hdi]; simp only [BitVec.toNat_setWidth]; lia
  simp only [LooseMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
  rw [← h14, ← h15, ← hsp]
  as_aux_lemma =>
    xrun hk
    ·
      have hne : t.regs.rsi.toBitVec.toNat ≠ 0 := by rw [← hsi]; exact rLoose_ne0 ‹_›
      have hcut : lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = false :=
        rLoose_cut_sat hL ‹_›
      xcut .go
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hne, hcut⟩
      · simp only [LooseMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
        rw [← h14, ← h15, ← hsp]
        xsep hm
    ·
      have hne : t.regs.rsi.toBitVec.toNat ≠ 0 := by rw [← hsi]; exact rLoose_ne0 ‹_›
      have hcut : lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = false := by
        rw [← hdx]; exact rLoose_cut_gt hL ‹_›
      xcut .go
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hne, hcut⟩
      · simp only [LooseMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
        rw [← h14, ← h15, ← hsp]
        xsep hm
    ·
      have h0 : t.regs.rsi.toBitVec.toNat = 0 := by rw [← hsi]; exact rLoose_eq0 ‹_›
      xend
      refine rLoose_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (rLoose_post_of x.st x.img x.vi x.gen x.ws
          ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
              rw [hrax, h0]; exact rLoose_zero,
            hiok, hvok, hvacc, Grow2.refl _, hlen, hsl, fun k _ _ => LiveKept.refl k x.gen x.ws, Or.inl rfl⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
    ·
      have hcut : lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = true := by
        rw [← hdx]; exact rLoose_cut_le hL ‹_› ‹_›
      xend
      refine rLoose_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (rLoose_post_of x.st x.img x.vi x.gen x.ws
          ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
              rw [hrax]; exact rLoose_cut hcut,
            hiok, hvok, hvacc, Grow2.refl _, hlen, hsl, fun k _ _ => LiveKept.refl k x.gen x.ws, Or.inl rfl⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm

set_option maxHeartbeats 1000000 in
/-- **The region of `lift_loose__go`**: the cursor at the saturation or `amount ≥ 2^32` give up; the bump without
carry goes on to `lift_loose__run` at `gen + 1` (`memo_bump`); the carry calls `walk_wrap` and goes on at the
generation 1 and the area `clearStamps ws` (`memo_wrap`). -/
theorem r_go {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat)
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) (x : LooseArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (looseCuts V mk dd x R ra t).Region ((liftLooseKC V mk dd).Outcome (dd + 16) x R ra t) .go := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hne, hcut⟩ := hpre
  obtain ⟨⟨⟨hiok, hvok, hrdi, hdec, hlen, hnw, hsl, hlim, hstkb⟩, hr16⟩, ⟨hacc, hvacc, hwA⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  simp only [LooseMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
  rw [← h14, ← h15, ← hsp, rLoose_split _ hd64]
  as_aux_lemma =>
    xrun hk
    ·
      xend
      exact rLoose_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
    ·
      xend
      exact rLoose_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
    ·
      have h32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by rw [← hsi]; exact rLoose_lt32 ‹_›
      have hc : t.regs.rdx.toBitVec.toNat < satLbr := by rw [← hdx]; exact rLoose_sat ‹_›
      have hnc := rLoose_nc ‹_›
      have hb := memo_bump hsl hnc
      xcut (.run (x.gen + 1#32) x.ws)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hne, hcut, h32, hc, hlen, hb.1 _ _ (by decide),
          hb.2.1, fun k hk _ => LiveKept.bump hk hsl hnc,
          by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia⟩
      · simp only [LooseMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
        rw [← h14, ← h15, ← hsp, rLoose_split _ hd64]
        xsep hm
    ·
      have h32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by rw [← hsi]; exact rLoose_lt32 ‹_›
      have hc : t.regs.rdx.toBitVec.toNat < satLbr := by rw [← hdx]; exact rLoose_sat ‹_›
      have hwr := memo_wrap hlen
      xcallHe hwrap with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : Wrap.WrapArgs) (frame := Fw)
      case Fw =>
        exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dd) dd ∗
          StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ R
      case hd => lia
      case hmem =>
        simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
          emp_sepConj, StoreCells2, HotCellsApp2, HotCells]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs => exact ⟨hlen, hnw⟩
      case hacc => exact ⟨hwA, hwS.sub 532 4 (by lia), RdOK.of_wr (hwS.sub 928 8 (by lia))⟩
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact rLoose_stk hstk (by lia)
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s' hres
        obtain ⟨-, hdi', hsi', hdx', -, -, -⟩ := hres
        simp only [Wrap.wrapC, memRegion_zero, emp_sepConj]
        xrun hk
        xcut (.run 1#32 (clearStamps x.ws))
        · exact ⟨⟨hsp, hsaved, rfl, hkept, hdi'.trans hdi, hsi'.trans hsi, hdx'.trans hdx⟩, hE, hne, hcut, h32, hc,
            (length_clearStamps _).trans hlen, hwr.1 _ _ (by decide), hwr.2.1, fun k hk _ => LiveKept.wrap hk hlen,
            by decide⟩
        · simp only [LooseMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
          rw [← h14, ← h15, ← hsp, rLoose_split _ hd64]
          simp only [StoreCells2, HotCellsApp2, HotCells] at hm
          xsep hm

set_option maxHeartbeats 1000000 in
/-- **The region of `lift_loose__run`**: `pushq %r13`, `r13` = amount, `rsi` = c, the call of `lift_go` at the
reservation `dd` (the generation `g`, the area `ws`: every slot dead), `popq %r13`, the return with the model's
result (`rLoose_walk`). A give-up of `lift_go` ends the region. -/
theorem r_run {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat)
    (hgo : (liftGoC V mk dd).Meets dd (Kraken.Labels.label! "lift_go")) (x : LooseArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) :
    (looseCuts V mk dd x R ra t).Region ((liftLooseKC V mk dd).Outcome (dd + 16) x R ra t) (.run g ws) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hne, hcut, h32, hc, hwl, hmemo, hsg, hlive, hg1⟩ := hpre
  obtain ⟨⟨⟨hiok, hvok, hrdi, hdec, hlen, hnw, hsl, hlim, hstkb⟩, hr16⟩, ⟨hacc, hvacc, hwA⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  obtain ⟨hr8, hw8⟩ := LiftGo.stack_top hstk (n := 8) (by lia)
  rw [← hsp] at hr8 hw8
  simp only [LooseMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
  rw [← h14, ← h15, ← hsp, rLoose_split _ hd64]
  as_aux_lemma =>
    xrun hk
    xcallHe hgo with (⟨x.st, x.img, x.vi, t.regs.rsi.toBitVec.toNat, ws, x.wbase, g, x.lim⟩ : LiftArgs V)
      (frame := F)
    case F =>
      exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
    case hd => lia
    case hmem =>
      simp only [liftGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LiftCells, StoreCells2,
        HotCellsApp2, HotCells]
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [liftGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hiok, hvok, by rw [hsi], h32, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by rw [hdx]; exact hc,
        by rw [hdi, hdx]; exact hcut, hwl, hnw, hmemo, hsg, hlim, ?_⟩
      intro hl
      have e : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e] at hl ⊢
      have := hstkb (by lia)
      lia
    case hacc =>
      simp only [liftGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ⟨hacc, hvacc, hwA⟩
    case hstk =>
      show StackAt dd (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact rLoose_stk hstk (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (rLoose_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
    case hret =>
      intro s' _
      refine rLoose_openE fun st' => rLoose_openE fun img' => rLoose_openE fun vi' => rLoose_openE fun ws' =>
        rLoose_pure fun hφ => ?_
      obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', -, hsg', hlive'⟩ := hφ
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
      rw [hdi, hdx] at hrun
      rw [h14] at hvacc'
      simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64, Reg64s.set64]
      xrun hk
      xend
      refine rLoose_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (rLoose_post_of st' img' vi' g ws'
          ⟨?_, hok', hvok', hvacc', hgr', hlen', hsg', fun k hk hn => (hlive k hk hn).trans (hlive' k hk hn), Or.inr hg1⟩)))) ?_
      · show _ = some (s'.regs.rax.toBitVec.toNat, st')
        rw [rLoose_walk hiok.wf hdec hne hcut hc]
        exact hrun
      · simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
        rw [← h14, ← h15, ← hsp, rLoose_split _ hd64]
        xsep hm

/-! ## The contract is met -/

/-- **`lift_loose` meets its stronger contract `liftLooseKC`** at the reservation `dd + 16`, for every `dd`, on every host
that holds its code at `k`, when `lift_go` meets `liftGoC V m dd` at the reservation `dd` and `walk_wrap` meets `wrapC` at 0. -/
theorem liftLooseK_meets_code {k : Nat} (hk : XInfixAt code k) {V : Tables2} {m dd : Nat}
    (hgo : (liftGoC V m dd).Meets dd (Kraken.Labels.label! "lift_go"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (liftLooseKC V m dd).Meets (dd + 16) (Kraken.Labels.label! "lift_loose") := by
  rcases Nat.lt_or_ge (dd + 16) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (looseCuts V m dd x R ra t).runs_label (fun
      | .entry => r_entry hk V m dd x R ra t
      | .go => r_go hk V m dd hwrap x R ra t
      | .run g ws => r_run hk V m dd hgo x R ra t g ws) .entry rfl
      ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, hargs, hacc, hstk, hdd, hal⟩
      hmem
  · exact Contract.Meets.of_large hdd _

/-- The old contract from the stronger one. -/
theorem liftLooseC'_of_K {V : Tables2} {m dd d : Nat} {e : Int64} (h : (liftLooseKC V m dd).Meets d e) :
    (liftLooseC' V m dd).Meets d e := by
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res h ?_
  intro x t _m R hargs hacc _hm
  refine ⟨x, emp, ?_, hargs, hacc, ?_, fun _ hr => hr, fun _ _ he => he⟩
  · rw [sepConj_emp]; exact entails_refl _
  · intro s _hres
    rw [sepConj_emp]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => Entails.pure_left fun hp => ?_
    exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
      (Entails.sepExists_right gen' (Entails.sepExists_right ws' (SepProp.pure_intro
        ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
          fun k hk hn => (hp.2.2.2.2.2.2.2.1 k hk hn).live⟩)))))

theorem liftLoose_meets_code {k : Nat} (hk : XInfixAt code k) {V : Tables2} {m dd : Nat}
    (hgo : (liftGoC V m dd).Meets dd (Kraken.Labels.label! "lift_go"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (liftLooseC' V m dd).Meets (dd + 16) (Kraken.Labels.label! "lift_loose") :=
  liftLooseC'_of_K (liftLooseK_meets_code hk hgo hwrap)

end ConLecheX86.F2.Prove.Walk.LiftLoose
