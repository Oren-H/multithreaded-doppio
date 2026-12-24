import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.LnECuts
import ConLecheX86.F2.Prove.Walk.LnREntry
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.Ln.E
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Ln
open ConLecheX86.F2.Prove.Walk.LnCode
open ConLecheX86.Hand.Kept.WkTab (WkSt WkAcc)

def _root_.ConLecheX86.F2.Prove.Walk.LnEArgs.withPl (x : LnEArgs) (i : Wn.Place) (w : WkSt) : LnEArgs := { x with pl := i, nst := { x.nst with wk := w } }

variable [XHost]

theorem outcome_withPl {dd : Nat} {x : LnEArgs} {R : SepProp} {ra : Int64} {t : MachineData} {i : Wn.Place} {w : WkSt} (hw : w.mark = x.nst.wk.mark)
    {st : MachineState} (h : LnEPost dd (x.withPl i w) R ra t st) : LnEPost dd x R ra t st := by
  refine h.elim (fun h => Or.inl ?_) (fun h => Or.inr ?_)
  · have e : (lnGoEC dd).post (x.withPl i w) = (lnGoEC dd).post x := by
      funext a b
      simp only [lnGoEC, LnEArgs.withPl, lnMemo_withWk hw]
    unfold Contract.Outcome at h ⊢
    rw [e] at h
    exact h
  · obtain ⟨h1, h2, h3, h4, nst', hmemo, hm⟩ := h
    exact ⟨h1, h2, h3, h4, nst', (lnMemo_withWk hw).mp hmemo, hm⟩

theorem Ctx.withPl {dd : Nat} {x : LnEArgs} {t : MachineData} (h : Ctx dd x t) {i : Wn.Place} (hi : Wn.IsPlace i) (w : WkSt) : Ctx dd (x.withPl i w) t :=
  ⟨h.img, h.h32, h.dec, hi, h.lim, h.room, h.dd32, h.al, h.acc, h.wr, h.stk, h.d64⟩

def fcuts (dd : Nat) (x : LnEArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FCut where
  lab | .entry => "lift_gn_e" | .over => "lift_gn_e__over"
  pre
    | .entry => fun s => Pre0 t s
    | .over => fun s => Pre0 t s ∧ s.regs.rdx.toBitVec = keyE x t ∧ (∃ i, Wn.IsPlace i ∧ s.regs.rcx.toBitVec = i.off) ∧
        ∀ i, x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) ≠ some (.bvar i)
  mem _ := fun _ => SepProp.Satisfies (Mem0 dd x R ra t)
  meas | .entry => fun _ => 2 | .over => fun _ => 1

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LnEArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ctx dd x t) (hw : WOK x x.nst)
    (hbvar : ∀ (i : Nat) (s : MachineData) (m : DataMem), ((cuts dd x R ra t).pre (.bvar i)) s → (((cuts dd x R ra t).mem (.bvar i)) s) m →
      Runs (Kraken.Labels.label! "lift_gn_e__bvar") { s with dmem := m } (LnEPost dd x R ra t))
    (hmiss : ∀ (i : Wn.Place), Wn.IsPlace i → ∀ (s : MachineData) (m : DataMem), ((cuts dd (x.withPl i x.nst.wk) R ra t).pre .miss) s →
      (((cuts dd (x.withPl i x.nst.wk) R ra t).mem .miss) s) m →
      Runs (Kraken.Labels.label! "lift_gn_e__miss") { s with dmem := m } (LnEPost dd x R ra t)) :
    (fcuts dd x R ra t).Region (LnEPost dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi⟩ := id hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hok := hx.img
  have hmo := hw.memo
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have hwA : Wn.NumAcc s.regs.r14.toBitVec := by rw [h14]; exact hx.wr
  have hh32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hx.h32
  have hrdi : s.regs.rdi.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t := by rw [hdi]
  obtain ⟨v, hv⟩ := view_of_isSome hx.dec
  have hhl : s.regs.rdi.toBitVec.toNat < x.img.us.length := by
    rw [hdi]
    obtain ⟨-, -, hu, -⟩ := node_words hok hv
    have := Node.units_pos (.e v); simp only [Handle] at hu; omega
  have hrs0 : RdOK t.regs.rsp.toBitVec 8 := by
    have := (stack_top hx.stk (n := 0) (Nat.zero_le _)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
    exact this
  simp only [Mem0, Cells, LnCells, StoreCells2, HotCellsApp2, Wn.NumCells]
  rw [← hsp] at hrs0
  rw [← h14, ← h15, ← hsp]
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyE x t := ⟨_, rfl⟩
  xstep 3
  ·
    have h1 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 1#8 := by assumption
    rw [hdi] at h1
    obtain ⟨j, rfl⟩ := (tag1_view hok hv).mp h1
    refine exit_runs (fun m hm => Runs.mono (hbvar j _ m ⟨hpre, hv⟩ ?_) (fun _ h => Or.inl h))
    simp only [cuts, Mem0, Cells, LnCells, StoreCells2, HotCellsApp2, Wn.NumCells]
    rw [← h14, ← h15, ← hsp]
    xsep hm
  have hnb : ∀ i, x.st.viewE? (ConLecheX86.Prove.Walk.LiftGo.hOf t) ≠ some (.bvar i) := by
    intro i hi
    have ht : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 1#8) = false := by assumption
    rw [hdi, (tag1_view hok hi).mpr ⟨i, rfl⟩] at ht
    exact absurd ht (by decide)
  xstep 4
  have hkey : s.regs.rdi.toBitVec + BitVec.setWidth 64 (Wn.numW x.nst.num - 65535#32) <<< 32 = K := by
    rw [hK]
    unfold Wn.numW keyE
    rw [BitVec.add_comm]
    exact Wn.keyP_reg_edge hmo.1.pos hmo.1.lt hx.h32 hrdi
  rw [hkey]
  clear hkey
  refine Wn.Key.wpS_ask (c := x.nst) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmo.1.ok.len hwA.1 ?hF fun j hj => ?_
  case hF => unfold Wn.NumCells; xent
  have hpl : Wn.IsPlace (.own j) := hj
  xstep 1
  ·
    refine exit_runs (fun m hm => Runs.mono (hmiss _ hpl _ m ⟨hpre, hK, rfl, hnb⟩ ?_) (fun _ h => Or.inl h))
    simp only [cuts, Mem0, Cells, LnEArgs.withPl, LnCells, StoreCells2, HotCellsApp2]
    rw [← h14, ← h15, ← hsp]
    xsep hm
  xstep 1
  ·
    xcut .over
    · exact ⟨hpre, hK, ⟨_, hpl, rfl⟩, hnb⟩
    · simp only [Mem0, Cells, LnCells, StoreCells2, HotCellsApp2]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  ·
    have hke : Wn.nKey x.nst.wn j = K := by
      have h1 : (Wn.nKey x.nst.wn j).ult K = false := by assumption
      have h2 : K.ult (Wn.nKey x.nst.wn j) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    have hrun : Stable x.amount x.st (ConLecheX86.Prove.Walk.LiftGo.hOf t) satLbr (Wn.nRes x.nst.wn j).toNat :=
      Wn.Key.Says.get (Wn.Key.Memo.hit hmo.1 hj (hke.trans hK)) hx.h32 (Nat.le_refl _)
    refine Wn.wpS_nload (c := x.nst) (j := j) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmo.1.ok.len hj rfl hwA.1 ?hF ?_
    case hF => xent
    obtain ⟨W, hW⟩ : ∃ W : BitVec 32, W = Wn.nRes x.nst.wn j := ⟨_, rfl⟩
    rw [← hW] at hrun ⊢
    have hself := (edge_self x.amount _ _ _ _ hok.wf hx.dec hrun).1
    have hres : (BitVec.setWidth 64 W).toNat = W.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans W.isLt (by decide))
    rw [hself] at hrun
    xrun hk
    xend
    refine e_ret (nst := x.nst) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (Nat.le_of_lt hx.d64) (BitVec.eq_of_toNat_eq (hres.trans hself)) hrun hw ?_
    simp only [Cells, LnCells, StoreCells2, HotCellsApp2]
    rw [← h14, ← h15, ← hsp]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_over {k : Nat} (hk : XInfixAt code k) {dd : Nat} (look : Wn.Key.KLookRuns) (x : LnEArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ctx dd x t) (hw : WOK x x.nst)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), w.mark = x.nst.wk.mark → Wn.IsPlace i → WOK (x.withPl i w) (x.withPl i w).nst → ∀ (s : MachineData) (m : DataMem),
      ((cuts dd (x.withPl i w) R ra t).pre .miss) s → (((cuts dd (x.withPl i w) R ra t).mem .miss) s) m →
      Runs (Kraken.Labels.label! "lift_gn_e__miss") { s with dmem := m } (LnEPost dd x R ra t)) :
    (fcuts dd x R ra t).Region (LnEPost dd x R ra t) .over := by
  xenter hk
  obtain ⟨⟨hsp0, hsaved, hdf, hkept, hdi⟩, hdx, ⟨i, hi, hcx⟩, hnb⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hok := hx.img
  have hmo := hw.memo
  have hd64 := hx.d64
  have h32 := hx.dd32
  have hstk : StackAt dd t.regs.rsp.toBitVec := hx.stk
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp0]
  have hwS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hwS
  have hwK : WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hx.wr.2.2
  have hus : t.regs.rdi.toBitVec.toNat < x.img.us.length := by
    obtain ⟨v, hv⟩ := view_of_isSome hx.dec
    obtain ⟨-, -, hu, -⟩ := node_words hok hv
    have := Node.units_pos (.e v); simp only [Handle] at hu; omega
  have hst16 : StackAt 16 (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have h := stk_below hstk (d := 16) (f := 16) (by lia) hd64
    rw [← hsp] at h
    rwa [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by bv_omega]
  obtain ⟨hrs0, -⟩ := stack_top hstk (n := 0) (by lia)
  obtain ⟨hrs8, hws8⟩ := stack_top hstk (n := 8) (by lia)
  rw [← hsp] at hrs0 hrs8 hws8
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at hrs0
  simp only [Mem0, Cells, LnCells]
  rw [← h14, ← h15, ← hsp]
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyE x t := ⟨_, rfl⟩
  rw [← hK] at hdx
  have hkey := (Wn.keyP_of hx.h32 (Nat.le_refl 65535) hmo.1.pos hmo.1.lt).1
  change Wn.KeyLe _ (keyE x t) at hkey
  rw [← hK] at hkey
  xstep 2
  refine Wn.Key.wpS_lookK (i := i) (k := K) (c := x.nst) (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 32) ∗ (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim)) ∗ R)
    look hmo.1 hkey hdx hi hcx hwS' hwK hdf hst16 ?_ ?_
  · rw [push_split (by lia) hd64]
    xent
  intro j' hj' s' w hm' hmk' hsp' hsv' hdf' hdi' hdx' hor hmem'
  obtain ⟨gbx, gbp, g12, g13, g14, g15⟩ := id hsv'
  have hrsp' : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by rw [hsp']
  have hrsp2 : s.regs.rsp.toBitVec = s'.regs.rsp.toBitVec + 8#64 := by rw [hrsp']; exact (BitVec.sub_add_cancel _ _).symm
  have hdx2 : s'.regs.rdx.toBitVec = K := by rw [hdx']; exact hdx
  have hdi2 : s'.regs.rdi = t.regs.rdi := hdi'.trans hdi
  have e14 : s'.regs.r14 = s.regs.r14 := g14
  have e15 : s'.regs.r15 = s.regs.r15 := g15
  have hmem2 : s'.dmem ⊨ (s'.regs.rsp.toBitVec ↦₆₄ s.regs.rsi.toBitVec) ∗ ((s'.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
      memRegion (s'.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗ (StoreCells2 s'.regs.r15.toBitVec s'.regs.r14.toBitVec x.img ∗
        LnCells s'.regs.r14.toBitVec x.lim { x.nst with wk := w }) ∗ R := by
    rw [← hrsp2, hrsp', e14, e15, push_split (by lia) hd64]
    refine SepProp.Satisfies.mono (Entails.of_eq ?_) hmem'
    simp only [LnCells]
    show memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24) 24 ∗ (Wn.NumCells s.regs.r14.toBitVec { x.nst with wk := w } ∗ _) = _
    generalize Wn.NumCells s.regs.r14.toBitVec { x.nst with wk := w } = N0
    ac_rfl
  have hrsA : RdOK s'.regs.rsp.toBitVec 8 := by rw [hrsp']; exact hrs8.sub 0 8 (by lia) |> fun h => by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  have hrsB : RdOK (s'.regs.rsp.toBitVec + 8#64) 8 := by rw [← hrsp2]; exact hrs0
  have hreg : memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd = memRegion s'.regs.rsp.toBitVec 8 ∗ memRegion (s'.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 8)) (dd - 8) := by
    rw [← hsp, ln_top8 (by lia) hd64, hrsp']
  have ht : t.regs.rsp.toBitVec = s'.regs.rsp.toBitVec + 8#64 := by rw [← hsp, hrsp2]
  have hwB' : RdOK s'.regs.r15.toBitVec (4 * x.img.us.length) := by rw [e15, h15]; exact hwB
  have hus' : s'.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi2]; exact hus
  have hwS2 : WrOK s'.regs.r14.toBitVec 4096 := by rw [e14]; exact hwS'
  simp only [StoreCells2, LnCells] at hmem2
  clear hmem' hrs0 hrs8 hws8 hst16
  refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj' hmem2 ?_
  xrun hk stops ["lift_gn_e__again"]
  rotate_left
  ·
    have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
    obtain ⟨r, hr, -, hs⟩ : ∃ r : BitVec 32, s'.regs.rax.toBitVec = r.setWidth 64 ∧ r ≠ 0#32 ∧ Wn.Key.Says (2 ^ 32) 65535 x.nst.num (LiftNP x.amount x.st) K r := by
      obtain h | ⟨h, -⟩ := hor
      · exact h
      · rw [h] at hb; exact absurd hb (by decide)
    have hrun : Stable x.amount x.st (ConLecheX86.Prove.Walk.LiftGo.hOf t) satLbr r.toNat := hs _ _ hK hx.h32 (Nat.le_refl _)
    have hself := (edge_self x.amount _ _ _ _ hok.wf hx.dec hrun).1
    have hres : s'.regs.rax.toBitVec.toNat = r.toNat := by
      rw [hr, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans r.isLt (by decide))
    rw [hself] at hrun
    xend
    refine e_ret (nst := { x.nst with wk := w }) (by show s'.regs.rsp.toBitVec + 16#64 = _; rw [ht, BitVec.add_assoc]; rfl) hdf' ⟨gbx.trans hbx, gbp.trans hbp, g12.trans h12, g13.trans h13, g14.trans h14, g15.trans h15⟩
      Kept.intro (Nat.le_of_lt hd64) (BitVec.eq_of_toNat_eq (hres.trans hself)) hrun ⟨⟨hm', rfl, hmk'⟩⟩ ?_
    simp only [Cells]
    rw [hreg, ht, ← h14, ← h15, ← e14, ← e15]
    simp only [StoreCells2, LnCells]
    xsep hm
  ·
    have hb : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
    obtain ⟨-, i', hi', hci⟩ : s'.regs.rax.toBitVec = 0#64 ∧ ∃ i', Wn.IsPlace i' ∧ s'.regs.rcx.toBitVec = i'.off := by
      obtain ⟨r, hr, hr0, -⟩ | h := hor
      · rw [hr] at hb
        exact absurd (by rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq] at hb; exact hb) hr0
      · exact h
    have hspq : (⟨s'.regs.rsp.toBitVec + 8#64⟩ : UInt64) = t.regs.rsp := UInt64.toBitVec_inj.mp ht.symm
    refine exit_runs (fun m1 hm1 => ?_)
    xgoto hk hm1
    xstep 1
    refine Wn.wpS_fullAt (c := { x.nst with wk := w }) (F := ?Ff) (S := s'.regs.r14.toBitVec) rfl hwS2 ?hFf (fun f => ?_) (fun f => ?_)
    case hFf => xent
    ·
      refine exit_runs (fun m hm => ?_)
      refine Runs.done (Or.inl (Or.inr ⟨rfl, g14.trans h14, g15.trans h15, hdf', { x.nst with wk := w }, ⟨hm', rfl, hmk'⟩, ?_⟩))
      show m ⊨ _
      rw [hreg, ht, ← h14, ← h15, ← e14, ← e15]
      simp only [StoreCells2, LnCells]
      xsep hm
    xrun hk stops ["lift_gn_e__miss"]
    refine exit_runs (fun m hm => Runs.mono (hmiss w i' hmk' hi' ⟨⟨hm', rfl, rfl⟩⟩ _ m
      ⟨⟨hspq, ⟨gbx.trans hbx, gbp.trans hbp, g12.trans h12, g13.trans h13, g14.trans h14, g15.trans h15⟩, hdf', Kept.intro, hdi2⟩, hdx2.trans hK, hci, hnb⟩ ?_)
      (fun _ h => Or.inl h))
    show m ⊨ Mem0 dd (x.withPl i' w) R ra t
    simp only [Mem0, Cells, LnEArgs.withPl, StoreCells2]
    rw [hreg, ht, ← h14, ← h15, ← e14, ← e15]
    simp only [LnCells]
    xsep hm

end ConLecheX86.F2.Prove.Walk.Ln.E
