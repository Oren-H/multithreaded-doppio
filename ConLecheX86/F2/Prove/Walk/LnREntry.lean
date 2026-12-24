import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.LnEnds
import ConLecheX86.F2.Prove.Walk.LiftGoREntry
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.WkFullAsk
import ConLecheX86.Prove.F7.WcR4Aux
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.Ln
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LnCode
open ConLecheX86.F2.Prove.Walk.LiftGo (entry_hdr_tag tag_byte2 entry_tag1)
open ConLecheX86.Hand.Kept.WkTab (WkSt WkAcc)

def _root_.ConLecheX86.F2.Prove.Walk.LnArgs.withPl {V : Tables2} (x : LnArgs V) (i : Wn.Place) (w : WkSt) : LnArgs V := { x with pl := i, nst := { x.nst with wk := w } }

theorem lnMemo_withWk {amount : Nat} {st : Store} {c c' : Wn.NumSt} {w : WkSt} (h : w.mark = c.wk.mark) :
    LnMemo amount st { c with wk := w } c' = LnMemo amount st c c' := by simp only [LnMemo, h]

theorem push_split {q : BitVec 64} {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 (dd - 8)) (dd - 8) = memRegion (q - BitVec.ofNat 64 24) 24 ∗ memRegion (q - BitVec.ofNat 64 (dd - 8)) (dd - 32) := by
  have h := memRegion_split_top (n := 24) (d := dd - 8) (r := q) (by lia) (by lia)
  rwa [show dd - 8 - 24 = dd - 32 by lia] at h

theorem ln_top8 {r : BitVec 64} {dd : Nat} (h : 8 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 8) := by
  have e : r - BitVec.ofNat 64 dd = r - 8#64 - BitVec.ofNat 64 (dd - 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [memRegion_split_top (n := 8) h hd, e]

theorem stk_below {D d f : Nat} {r : BitVec 64} [XHost] (h : StackAt D r) (hf : f + d ≤ D) (hD : D < 2 ^ 64) : StackAt d (r - BitVec.ofNat 64 f) := by
  have hr := r.isLt
  have e : ((r - BitVec.ofNat 64 f - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 D)).toNat = D - f - d := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  exact ⟨h.1.within (by rw [e]; lia), h.2.within (by rw [e]; lia)⟩

variable [XHost]

theorem outcome_withPl {V : Tables2} {mk dd : Nat} {x : LnArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {i : Wn.Place} {w : WkSt} (hw : w.mark = x.nst.wk.mark)
    {st : MachineState} (h : LnPost V mk dd (x.withPl i w) R ra t st) : LnPost V mk dd x R ra t st := by
  refine h.elim (fun h => Or.inl ?_) (fun h => Or.inr ?_)
  · have e : (lnGoC V mk dd).post (x.withPl i w) = (lnGoC V mk dd).post x := by
      funext a b
      simp only [lnGoC, LnArgs.withPl, lnMemo_withWk hw]
    unfold Contract.Outcome at h ⊢
    rw [e] at h
    exact h
  · obtain ⟨h1, h2, h3, h4, ls, hok, hl, hm⟩ := h
    exact ⟨h1, h2, h3, h4, ls, ⟨hok.img, hok.vok, hok.vacc, hok.grow, hok.ext, (lnMemo_withWk hw).mp hok.memo⟩, hl, hm⟩

omit [XHost] in
theorem tag1_view {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) :
    BitVec.setWidth 8 (img.us.getD h 0#32) = 1#8 ↔ ∃ i, v = .bvar i := by
  rw [← entry_tag1, ← entry_hdr_tag hok hv, ← tag_byte2]
  constructor
  · intro e; rw [e]; rfl
  · intro e; exact BitVec.eq_of_toNat_eq e

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64) (x : LnArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData)
    (hbvar : ∀ (s : MachineData) (m : DataMem), ((cuts V mk dd x R ra t).pre .bvar) s → (((cuts V mk dd x R ra t).mem .bvar) s) m →
      Runs (Kraken.Labels.label! "lift_gn__bvar") { s with dmem := m } (LnPost V mk dd x R ra t))
    (hmiss : ∀ (i : Wn.Place), Wn.IsPlace i → ∀ (s : MachineData) (m : DataMem), ((cuts V mk dd (x.withPl i x.nst.wk) R ra t).pre .miss) s →
      (((cuts V mk dd (x.withPl i x.nst.wk) R ra t).mem .miss) s) m →
      Runs (Kraken.Labels.label! "lift_gn__miss") { s with dmem := m } (LnPost V mk dd x R ra t)) :
    (fcuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hdf, hal, hargs, hacc0, hstk⟩ := hpre
  subst hst
  obtain ⟨hok, hvok, h13, ham, hh32, hhd, hc, hcut, hnw, hmo, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA⟩ := id hacc0
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hrsi : s.regs.rsi.toBitVec.toNat ≤ 65535 := Nat.le_of_lt hc
  obtain ⟨v, hv⟩ := view_of_isSome hhd
  have hhl : s.regs.rdi.toBitVec.toNat < x.img.us.length := by
    obtain ⟨-, -, hu, -⟩ := node_words hok hv
    have := Node.units_pos (.e v); simp only [Handle] at hu; omega
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
    exact this
  rw [lnGoC_pre]
  simp only [LnCells, StoreCells2, HotCellsApp2, Wn.NumCells]
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyOf x s := ⟨_, rfl⟩
  xstep 3
  ·
    xend
    exact go_end ⟨GiveUp.exhausted, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ hm (by xaf2)
  have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not] at h1; omega
  xstep 3
  ·
    have h1 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 1#8 := by assumption
    obtain ⟨j, rfl⟩ := (tag1_view hok hv).mp h1
    refine exit_runs (fun m hm => Runs.mono (hbvar _ m ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hal, hargs, hacc0, hstk, hge, j, hv⟩ ?_) (fun _ h => Or.inl h))
    simp only [cuts, lnGoC_pre, LnCells, StoreCells2, HotCellsApp2, Wn.NumCells]
    xsep hm
  have hnb : ∀ i, x.st.viewE? (hOf s) ≠ some (.bvar i) := by
    intro i hi
    have ht : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 1#8) = false := by assumption
    rw [(tag1_view hok hi).mpr ⟨i, rfl⟩] at ht
    exact absurd ht (by decide)
  xstep 4
  have hkey : s.regs.rdi.toBitVec + (BitVec.setWidth 64 (Wn.numW x.nst.num) - s.regs.rsi.toBitVec) <<< 32 = K := by
    rw [hK]
    have h := Wn.keyP_reg (N := x.nst.num) (d := s.regs.rsi.toBitVec.toNat) (e := s.regs.rdi.toBitVec.toNat) (r := s.regs.rsi.toBitVec) (rdi := s.regs.rdi.toBitVec) hmo.1.pos hmo.1.lt hrsi hh32 rfl rfl
    unfold Wn.numW
    rw [BitVec.add_comm]
    exact h
  rw [hkey]
  clear hkey
  refine Wn.Key.wpS_ask (c := x.nst) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmo.1.ok.len hwA.1 ?hF fun j hj => ?_
  case hF => unfold Wn.NumCells; xent
  have hpl : Wn.IsPlace (.own j) := hj
  xstep 1
  ·
    refine exit_runs (fun m hm => Runs.mono (hmiss _ hpl _ m ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hal,
      ⟨hok, hvok, h13, ham, hh32, hhd, hc, hcut, hpl, hmo, hlim, hdd⟩, hacc0, hstk, hge, hK, rfl, rfl, hnb⟩ ?_) (fun _ h => Or.inl h))
    simp only [cuts, lnGoC_pre, LnArgs.withPl, LnCells, StoreCells2, HotCellsApp2]
    xsep hm
  xstep 1
  ·
    xcut .over
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hal, hargs, hacc0, hstk, hge, hK, ⟨_, hpl, rfl⟩, hnb⟩
    · rw [lnGoC_pre]
      simp only [LnCells, StoreCells2, HotCellsApp2]
      xsep hm
  ·
    have hke : Wn.nKey x.nst.wn j = K := by
      have h1 : (Wn.nKey x.nst.wn j).ult K = false := by assumption
      have h2 : K.ult (Wn.nKey x.nst.wn j) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    have hst : LiftNP x.amount x.st (hOf s) (cOf s) (Wn.nRes x.nst.wn j) :=
      Wn.Key.Says.get (Wn.Key.Memo.hit hmo.1 hj (hke.trans hK)) hh32 hrsi
    refine Wn.wpS_nload (c := x.nst) (j := j) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmo.1.ok.len hj rfl hwA.1 ?hF ?_
    case hF => xent
    obtain ⟨W, hW⟩ : ∃ W : BitVec 32, W = Wn.nRes x.nst.wn j := ⟨_, rfl⟩
    rw [← hW] at hst ⊢
    have hres : (BitVec.setWidth 64 W).toNat = W.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans W.isLt (by decide))
    xrun hk
    xend
    refine go_ret rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (by omega) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.nst
        ⟨by show _ = some ((BitVec.setWidth 64 W).toNat, _); rw [hres]; exact hst, hok, hvok, hvacc, Grow2.refl _, hmo⟩)))) ?_
    simp only [LnCells, StoreCells2, HotCellsApp2]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_over {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64) (look : Wn.Key.KLookRuns) (x : LnArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), w.mark = x.nst.wk.mark → Wn.IsPlace i → ∀ (s : MachineData) (m : DataMem),
      ((cuts V mk dd (x.withPl i w) R ra t).pre .miss) s → (((cuts V mk dd (x.withPl i w) R ra t).mem .miss) s) m →
      Runs (Kraken.Labels.label! "lift_gn__miss") { s with dmem := m } (LnPost V mk dd x R ra t)) :
    (fcuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) .over := by
  xenter hk
  obtain ⟨hsp0, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hge, hdx, ⟨i, hi, hcx⟩, hnb⟩ := hpre
  obtain ⟨hok, hvok, h13', ham, hh32, hhd, hc, hcut, hnw, hmo, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  have h48 : 48 ≤ dd := by have := hdd hge; omega
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp0]
  have hwS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hwS
  have hwK : WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hwA.2.2
  have hus : t.regs.rdi.toBitVec.toNat < x.img.us.length := by
    obtain ⟨v, hv⟩ := view_of_isSome hhd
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
  rw [lnGoC_pre]
  simp only [LnCells]
  rw [← h14, ← h15, ← hsp]
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyOf x t := ⟨_, rfl⟩
  rw [← hK] at hdx
  have hkey := (Wn.keyP_of hh32 (Nat.le_of_lt hc) hmo.1.pos hmo.1.lt).1
  change Wn.KeyLe _ (keyOf x t) at hkey
  rw [← hK] at hkey
  xstep 2
  refine Wn.Key.wpS_lookK (i := i) (k := K) (c := x.nst) (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 32) ∗ (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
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
      memRegion (s'.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗ (StoreCells2 s'.regs.r15.toBitVec s'.regs.r14.toBitVec x.img ∗ V.cells s'.regs.r14.toBitVec x.vi ∗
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
  xrun hk stops ["lift_gn__again"]
  rotate_left
  ·
    have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
    obtain ⟨r, hr, -, hs⟩ : ∃ r : BitVec 32, s'.regs.rax.toBitVec = r.setWidth 64 ∧ r ≠ 0#32 ∧ Wn.Key.Says (2 ^ 32) 65535 x.nst.num (LiftNP x.amount x.st) K r := by
      obtain h | ⟨h, -⟩ := hor
      · exact h
      · rw [h] at hb; exact absurd hb (by decide)
    have hst : LiftNP x.amount x.st (hOf t) (cOf t) r := hs _ _ hK hh32 (Nat.le_of_lt hc)
    have hres : s'.regs.rax.toBitVec.toNat = r.toNat := by
      rw [hr, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans r.isLt (by decide))
    xend
    refine go_ret (by show s'.regs.rsp.toBitVec + 16#64 = _; rw [ht, BitVec.add_assoc]; rfl) hdf' ⟨gbx.trans hbx, gbp.trans hbp, g12.trans h12, g13.trans h13, g14.trans h14, g15.trans h15⟩
      Kept.intro (by omega) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of x.st x.img x.vi { x.nst with wk := w }
        ⟨by show _ = some (s'.regs.rax.toBitVec.toNat, _); rw [hres]; exact hst, hok, hvok, hvacc, Grow2.refl _, ⟨hm', rfl, hmk'⟩⟩)))) ?_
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
      refine Runs.done (Or.inl (Or.inr ⟨rfl, g14.trans h14, g15.trans h15, hdf', ⟨x.st, x.img, x.vi, { x.nst with wk := w }⟩, ⟨hok, hvok, hvacc, Grow2.refl _, Ext.refl _, ⟨hm', rfl, hmk'⟩⟩,
        LnLeft.refl hok.wf, ?_⟩))
      show m ⊨ _
      simp only [LSCells]
      rw [hreg, ht, ← h14, ← h15, ← e14, ← e15]
      simp only [StoreCells2, LnCells]
      xsep hm
    xrun hk stops ["lift_gn__miss"]
    refine exit_runs (fun m hm => Runs.mono (hmiss w i' hmk' hi' _ m
      ⟨hspq, ⟨gbx.trans hbx, gbp.trans hbp, g12.trans h12, g13.trans h13, g14.trans h14, g15.trans h15⟩, hdf', Kept.intro, hdi2, hsi, ?_, ?_, ?_, ?_, hge, hdx2.trans hK, hci, ?_, hnb⟩ ?_)
      (fun _ h => Or.inl h))
    · show (s'.regs.rsp.toBitVec + 8#64).toNat % 16 = 8
      rw [← ht]; exact hal
    · have h : (lnGoC V mk dd).args (x.withPl i' w) t := ⟨hok, hvok, h13', ham, hh32, hhd, hc, hcut, hi', ⟨hm', rfl, rfl⟩, hlim, hdd⟩
      simp only [lnGoC] at h ⊢
      rw [show s'.regs.r13 = t.regs.r13 from g13.trans h13, hdi2, hsi, ← ht]
      exact h
    · simp only [lnGoC] at hacc0 ⊢
      rw [show s'.regs.r14 = t.regs.r14 from g14.trans h14, show s'.regs.r15 = t.regs.r15 from g15.trans h15]
      exact hacc0
    · show StackAt dd (s'.regs.rsp.toBitVec + 8#64)
      rw [← ht]; exact hstk
    · show BitVec.setWidth 8 (BitVec.setWidth 64 (x.img.us.getD s'.regs.rdi.toBitVec.toNat 0#32)) = _
      rw [hdi2]
      exact BitVec.setWidth_setWidth_of_le _ (by decide)
    · show m ⊨ ((s'.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ memRegion (s'.regs.rsp.toBitVec + 8#64 - BitVec.ofNat 64 dd) dd ∗ ((lnGoC V mk dd).pre (x.withPl i' w) t.noMem ∗ R)
      rw [lnGoC_pre, ← ht]
      simp only [LnArgs.withPl, StoreCells2]
      rw [hreg, ht, ← h14, ← h15, ← e14, ← e15]
      simp only [LnCells]
      xsep hm

end ConLecheX86.F2.Prove.Walk.Ln
