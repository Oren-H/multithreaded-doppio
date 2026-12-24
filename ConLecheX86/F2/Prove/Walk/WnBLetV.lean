import ConLecheX86.F2.Prove.Walk.WnGLetV
import ConLecheX86.F2.Prove.Walk.WnBBase
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.B
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (addr_sub any_absorb any_frame cut_of_jbe cut_of_ne eq_of_range frame2 frame5 kd48_dec kd48_inc nocut_of_eq nocut_of_jbe node_at range_of_eq stack_kid)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_letV {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b k) {V : Tables2}
    {dm dd : Nat}
    (ih : GoBBelow V dm dd)
    (old : Older V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64)
    (hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat) (hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (b : Nat) (c : St V) (ty' v' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.letV b c ty' v') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, h12', hdi', ⟨ty, w, hv⟩, hcont, hdt, hdv, hlb, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA, -⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hfr.1; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hty, hwv, hbb, ⟨et, het⟩, ⟨ev, hev⟩, ⟨eb, heb⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_letE hdec hv
  have hb32 : b < 2 ^ 32 := handle_lt32 hok.wf heb
  have hty'32 : ty' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdt).2.2
  have hv'32 : v' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdv).2.2
  have hdecb : c.st.decodeE b = some eb := decodeE_ext hc.ext heb
  have hdecc := decodeE_ext hc.ext hdec
  obtain ⟨vv, hvv, -, hfl, hspan⟩ := node_at hc.ok hdecc
  rw [hc.ext.viewE? hv] at hvv
  cases hvv
  rw [show (Node.e (.letE ty w b)).units = 8 from rfl] at hspan
  obtain ⟨hu6, -⟩ := GoP.pack_units hfl.2 hb32 (by decide)
  have hu6' : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32 = BitVec.ofNat 32 b := by rw [hbx]; exact hu6
  have hhi : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b :=
    GoP.kid_val hu6' hb32
  have hbw : b + 3 ≤ c.img.us.length := (MkApp.kid_facts2 hc.ok (by rw [hdecb]; rfl)).2.1
  have hw6 : s.regs.rbx.toBitVec.toNat + 6 < c.img.us.length := by rw [hbx]; lia
  have hfw : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat <
      c.img.us.length := by rw [hhi]; lia
  have hdecb' : c.st.decodeE (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat =
      some eb := by rw [hhi]; exact hdecb
  have hsac := hsa.of_grow hc.grow
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsac.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsac.2.1
  have hrp : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbp]
  have hrp1 : (s.regs.rbp.toBitVec + 1#64).toNat = t.regs.rbp.toBitVec.toNat + 1 := by
    have : t.regs.rbp.toBitVec.toNat < 2 ^ 64 - 1 := by unfold satLbr at hsi1; lia
    rw [BitVec.toNat_add, hrp]; simp only [BitVec.toNat_ofNat]; lia
  have hq : (s.regs.r12.toBitVec ||| s.regs.rdi.toBitVec <<< 32) = pack ty' v' := by
    rw [BitVec.or_comm]; exact key_regs h12' hdi' hty'32 hv'32
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
  rw [← h14, ← h15]
  have hcap : c.img.us.length ≤ 2 ^ 32 := by rw [hc.ok.arena.len]; exact hc.ok.wf2.cap_le
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := c.img.us) (by xent) hwB (fun hU => ?_)
  obtain ⟨rk, ak⟩ := hU.unit s.regs.rbx.toBitVec 24 6 rfl hw6
  obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)) hfw
  xrun hk
  ·
    have hj : (BitVec.setWidth 16 (s.regs.rbp.toBitVec + 1#64)).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hct := cut_of_jbe hc.ok hdecb' (by rw [hrp1]; exact hd1) rfl hj
    rw [hhi, hrp1] at hct
    xcut (.letB c ty' v' b)
    · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hq, hhi, ?_, hdt, hdv, by rw [hdecb]; rfl, hc⟩
      intro r st4 hmk
      exact hcont b c.st r st4 (enter_cut hct) hmk
    · rw [h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      xsep hm
  ·
    have hj : (BitVec.setWidth 16 (s.regs.rbp.toBitVec + 1#64)).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; lia
    have hsiP : (s.regs.rbp.toBitVec + 1#64).toNat < satLbr := by rw [hrp1]; exact hd1
    have hnc := nocut_of_jbe hc.ok hdecb' hsiP rfl hj
    rw [hhi] at hnc
    refine kid_callB (x := x) (c := c) (E := eb) (cw := kd48 x.k (t.regs.rbp.toBitVec.toNat + 1))
      (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        R)
      ih (by xtgt) (by lia) hdd (by
        refine ClassRoom.at (hcr.let_b hok hc.grow hv (by lia) ?_) hhi
        show t.regs.rsp.toBitVec.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat + 48
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [afterCall, cellsAtW, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      rw [hsp]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine kid_argsB hargs hc (by have h := hc.noLPb hargs hv (Or.inr (Or.inr rfl)) heb hdecb; exact (congrArg (fun n => Bnd x.r (n + x.b) eb) hrp1).mpr h) ?_ ?_ ?_ ?_ ?_ (key13B hargs (a := s.regs.r13.toBitVec) (by rw [h13]) hrp1 hsiP)
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hb32
      · exact hdecb'
      · exact hsiP
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat
          (s.regs.rbp.toBitVec + 1#64).toNat = false
        rw [hhi]; exact hnc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp; have := hfr
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact kid_accW hacc hc h14 h15
    · exact stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    ·
      intro s' c' hpc h1 h2 h3 hc' hl hm'
      refine Runs.done (Or.inl (go_back5 (c := c') (key := keyOf x t) (sa := slotAddr x t) (bx := t.regs.rbx.toBitVec) (bp := t.regs.rbp.toBitVec) (r12 := t.regs.r12.toBitVec) (by lia) hdd hpc
        (h1.trans h14) (h2.trans h15) h3 (hc.of_kid (E := eb) (by rw [← h14]; exact hc')) ?_ ?_))
      · refine hlb _ (by rw [← hrp1]; exact hnc) ?_
        rw [← hhi, ← hrp1]; exact hl
      · simp only [cellsAtW] at hm'
        rw [hsp, h14, h15] at hm'
        simp only [frame5]
        xsep hm'
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      simp only [afterCall, cellsAtW, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      rw [hhi] at hrun
      obtain ⟨hc1, hen3, ⟨E', hE'⟩, hx3⟩ := hc.kid hkn hsiP hnc hdecb hrun hok' hvok' (by rw [← h14]; exact hva')
        hgr hwl' hm' hsl'
      rw [hrp1] at hen3
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      obtain ⟨E1, hE1⟩ := Option.isSome_iff_exists.1 hdt
      obtain ⟨E2, hE2⟩ := Option.isSome_iff_exists.1 hdv
      xrun hk
      xcut (.letB ⟨st', img', vi', gen', ws'⟩ ty' v' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, h13, h14, h15, rfl, hkept⟩, hg, hq, ?_, ?_, by rw [decodeE_ext hx3 hE1]; rfl,
          by rw [decodeE_ext hx3 hE2]; rfl, by rw [hE']; rfl, hc1⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · intro r st4 hmk
          exact hcont _ st' r st4 hen3 hmk
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open] at hm ⊢
        xsep hm
  ·
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = false := by assumption
    have hsat : t.regs.rbp.toBitVec.toNat + 1 = satLbr := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, hrp1] at hg1
      unfold satLbr at hsi1 ⊢; lia
    have hcb : lbrCut c.st b satLbr = true := by
      refine cut_of_ne hc.ok hdecb (fun h => ?_)
      rw [← hhi] at h
      exact absurd (eq_of_range h) (beq_eq_false_iff_ne.mp (by assumption))
    have hen3 : Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st b c.st := by rw [hsat]; exact enter_cut hcb
    xcut (.letB c ty' v' b)
    · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hq, hhi, ?_, hdt, hdv, by rw [hdecb]; rfl, hc⟩
      intro r st4 hmk
      exact hcont b c.st r st4 hen3 hmk
    · rw [h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      xsep hm
  ·
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = false := by assumption
    have hsat : t.regs.rbp.toBitVec.toNat + 1 = satLbr := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, hrp1] at hg1
      unfold satLbr at hsi1 ⊢; lia
    have hsat' : (s.regs.rbp.toBitVec + 1#64).toNat = satLbr := by rw [hrp1]; exact hsat
    have hnc : lbrCut c.st b satLbr = false := by
      refine nocut_of_eq hc.ok hdecb ?_
      rw [← hhi]
      exact range_of_eq (by assumption)
    have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by have := x.top.isLt; rw [BitVec.toNat_ofNat]; lia
    have hdm := old.dm16
    refine way_call (dd := dd) (dd' := dd - 48) (D := dd - 40) (x := x) (t := t.noMem) (c := c) (j := x.k) (E := eb)
      (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        R)
      old.old (old.goE (dd - 48)) rfl rfl rfl rfl (by xtgt) (fun _ => by xtgt) (by lia) (by lia) (by lia) ?_ ?_ hdf hargs hacc h14 h15 hc hkN
      (by show (s.regs.rbp.toBitVec + 1#64).toNat < 2 ^ 16; rw [hsat']; decide) hkn ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      rw [hsp]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact hdecb'
    · intro r gen ws e1 e2 e3 h13' hl' hsl' hm'
      refine oldG_argsE (s := _) hargs hc ?_ ?_ ?_ ?_ ?_ e1 e2 e3 h13' hl' hsl' hm'
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hb32
      · exact hdecb'
      · exact hsat'
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat satLbr = false
        rw [hhi]; exact hnc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp; have := hfr
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show StackAt (dd - 40 - 8) (s.regs.rsp.toBitVec - 8)
      exact stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · intro a' s' h1 h2 h3 h4 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 Kept.intro
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 r13 st' img' vi' ws' hrun hc1 ⟨E', hE'⟩ hx3
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k b satLbr
          { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hhi, ← hsat']; exact hrun
      have hen3 : Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st s2.regs.rax.toBitVec.toNat st' := by
        rw [hsat, Enter, enter_go hnc]; exact hrun'
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hc1.ok.wf hE'
      obtain ⟨E1, hE1⟩ := Option.isSome_iff_exists.1 hdt
      obtain ⟨E2, hE2⟩ := Option.isSome_iff_exists.1 hdv
      have hr13 := r13_edge (rbp := s.regs.rbp.toBitVec + 1#64) hc1 (d := t.regs.rbp.toBitVec.toNat) (by unfold satLbr at hsi1; lia) hrp1 (by rw [hrp1, hsat]; exact Nat.le_refl _)
      have hrt := key13 hargs (a := t.regs.r13) (b := t.regs.rbp) rfl rfl
      simp only [afterWay, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
      xrun hk
      xcut (.letB ⟨st', img', vi', x.gen, ws'⟩ ty' v' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, UInt64.toBitVec_inj.mp (hr13.trans hrt.symm), h14, h15, rfl, hkept⟩, hg, hq, ?_, ?_, by rw [decodeE_ext hx3 hE1]; rfl,
          by rw [decodeE_ext hx3 hE2]; rfl, by rw [hE']; rfl, hc1⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · intro r st4 hmk
          exact hcont _ st' r st4 hen3 hmk
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.B
