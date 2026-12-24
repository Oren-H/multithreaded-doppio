import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.F2.Prove.Walk.AbsGnHEnds
import ConLecheX86.F2.Prove.Walk.AbsGoREntry
import ConLecheX86.F2.Prove.Walk.AbsGoHREntry
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.Walk.AbsGnHStep
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.F2.Prove.Walk.JmpTail

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.AbsGnH
open ConLecheX86.F2.Prove.Walk.AbsGoH (tcut_iff tcut_false tmask_hi awrE_tcut proj_tcut)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.AbsGnHCode
open ConLecheX86.F2.Prove.Walk.AbsGo (rFvar_lo rEntry_hdr_tag rEntry_tag8 slot_cells_at awrE_cut awrE_go awr_leaf awr_fvar_in awr_fvar_out awr_app_run awr_lam_run awr_forallE_run awr_letE_run awr_proj_run internE2_self awr_app_same awr_lam_same awr_forallE_same awr_letE_same awr_proj_same node_words fv_bit AbsP.mono grow_tr awrE_grows')

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_fvar {k : Nat} (hk : XInfixAt code_gnh k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64)
    (hc : Callees V mk dd) (x : AbnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (fcuts V mk dd x R ra t).Region (OutW V mk dd x R ra t) .fvar := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, i, ty, hv⟩ := hpre
  obtain ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc0, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hv' : x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.fvar i ty) := by rw [hrdi]; exact hv
  have hi32 := rFvar_idx_lt hok.wf hv'
  obtain ⟨-, hfo, hspan, -⟩ := node_words hok hv'
  have hfo' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = pack i ty := hfo
  have hspan' : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by
    simp only [Node.units, Node.small, Node.words] at hspan; simpa using hspan
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
    exact this
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hok hvok hvacc' hlen hmemo hst
  rw [absGnHC_pre]
  simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have hI : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = i := by
    rw [BitVec.toNat_setWidth, rFvar_lo hfo' hi32]; omega
  have hD := rFvar_d h13 hd32
  have hK := rFvar_k h13 hd32
  have hc32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by omega
  have hrsi : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
  have hx32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = hOf t := by
    simp only [BitVec.toNat_setWidth]; rw [← hrdi]; omega
  xnormt
  as_aux_lemma =>
    xrun hk
    ·
      xend
      exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
    ·
      rename_i hult hg
      have hge' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
      have hdd' := hdd hge'
      have hmk : mk ≤ dd := by omega
      have hbv := Contract.Meets.mono_room hc.bvar hmk hd64
      have hin := (rFvar_ult hI hD hK hi32 hd32 hk32).mp hult
      have hix := rFvar_arg (C := s.regs.rsi.toBitVec) hI hD hK hk32 hc32 hin
      have hrun0 : awr x.d x.k (hOf t) (cOf t) x.st = x.st.internE2 (.bvar (cOf t + (x.d + x.k - 1 - i))) :=
        awr_fvar_in hv hin.1 hin.2
      refine exit_runs (fun m hm' => ?_)
      refine jmp_tail hbv (C := absGnHC V mk dd) (x := x) (R := R) (ra := ra) (t := t)
        (y := (⟨x.st, x.img, x.vi⟩ : MkArgs2 V))
        (F := ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
          ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws) ∗ Wn.NumCells s.regs.r14.toBitVec x.nst)
        ?hsp ?hsv ?hkp ?hdf ?hal ?hd ?hm ?hargs ?hacc ?hstk ?hpost (fun _ _ => trivial) ?hends
        (fun _ hst => Or.inl (Or.inl hst))
      case hsp => exact hsp
      case hsv => exact ⟨hbx, hbp, h12, h13', h14, h15⟩
      case hkp => exact hkept
      case hdf => exact hdf
      case hal => exact hal
      case hd => omega
      case hargs => exact ⟨hok, hvok, trivial⟩
      case hacc => exact ⟨hacc, hvacc, trivial⟩
      case hstk => exact hstk
      case hm =>
        dsimp only
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, MachineData.noMem, StoreCells2, HotCellsApp2,
          HotCells, sepConj_emp]
        xsep hm'
      case hpost =>
        intro u
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, sepExists_sepConj]
        refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
        rw [sepConj_assoc]
        refine pure_elim fun hφ => ?_
        obtain ⟨hmk, hok', hvok', hvacc2, hgr, -⟩ := hφ
        rw [hix, hrsi] at hmk
        have hX : Ext x.st st' := internE_ext hok.wf hmk
        have hrun : awr x.d x.k (hOf t) (cOf t) x.st = some (u.regs.rax.toBitVec.toNat, st') := by
          rw [hrun0]; exact hmk
        rw [h14] at hvacc2
        have hls := LS.OK.after_mk hE hX hok' hvok' hvacc2 hgr
        refine entails_trans ?_ (post_of_awr (mk := mk) (dd := dd) (t := t) (st := u) st' img' vi' x.ws x.nst hok.wf (by rw [← congrArg (fun z : UInt64 => z.toBitVec.toNat) hdi]; exact hhd)
          ⟨hrun, hls.img, hls.vok, hls.vacc, hls.grow, hls.len, hls.memo, hls.stamps, hls.live, hls.fix⟩)
        simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells, sepConj_emp]
        rw [← h14, ← h15]
        xent
      case hends =>
        intro a u h
        obtain ⟨ha, -, h14', h15', hdf', hk'⟩ := h
        exact ⟨by rw [ha]; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩
    ·
      rename_i hult
      have hout : ¬ (x.d ≤ i ∧ i < x.d + x.k) := by
        intro hin
        have := (rFvar_ult hI hD hK hi32 hd32 hk32).mpr hin
        rw [this] at hult
        exact absurd hult (by decide)
      have hrun : awr x.d x.k (hOf t) (cOf t) x.st = some (hOf t, x.st) := awr_fvar_out hv hout
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13', h14, h15⟩ hkept (by omega) ?_
      rw [← hsp]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (post_of_awr x.st x.img x.vi x.ws x.nst hok.wf (by rw [← congrArg (fun z : UInt64 => z.toBitVec.toNat) hdi]; exact hhd)
          ⟨by rw [hx32]; exact hrun, hok, hvok, hvacc', Grow2.refl _, hlen, hmemo, hst,
            fun k _ _ => LiveFrom.refl k x.gen x.ws, rfl⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
      rw [← h14, ← h15]
      xsep hm

theorem outcome_nst {V : Tables2} {mk dd : Nat} {x : AbnArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {n : Wn.NumSt} (hn : fixN n = fixN x.nst) {st : MachineState}
    (h : OutW V mk dd ⟨x.toAbsArgs, n⟩ R ra t st) : OutW V mk dd x R ra t st := by
  have e : (absGnHC V mk dd).post ⟨x.toAbsArgs, n⟩ = (absGnHC V mk dd).post x := by
    funext a b
    simp only [absGnHC, hn]
  rcases h with h | ⟨h1, h2, h3, h4, ls, hok, hl, hm⟩
  · refine Or.inl ?_
    unfold Contract.Outcome at h ⊢
    rw [e] at h
    exact h
  · exact Or.inr ⟨h1, h2, h3, h4, ls, ⟨hok.img, hok.vok, hok.vacc, hok.grow, hok.ext, hok.len, hok.memo, hok.stamps, hok.live, hok.fix.trans hn⟩, hl, hm⟩

abbrev MissRuns (V : Tables2) (mk dd : Nat) (x : AbnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ∀ (n : Wn.NumSt) (pl : BitVec 64) (s : MachineData) (m : DataMem), fixN n = fixN x.nst → PlOK pl → (cuts V mk dd ⟨x.toAbsArgs, n⟩ pl R ra t).pre .miss s →
    (cuts V mk dd ⟨x.toAbsArgs, n⟩ pl R ra t).mem .miss s m → Runs (Kraken.Labels.label! "abs_gnh__miss") { s with dmem := m } (OutW V mk dd ⟨x.toAbsArgs, n⟩ R ra t)

omit [XHost] in
theorem key_reg {N : Nat} {r rdi : BitVec 64} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (hr : r.toNat < 65534) (hdi : rdi.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (Wn.numW N) - r) <<< 32 + rdi = absKeyN rdi.toNat r.toNat N := by
  have hd : r.toNat ≤ 65535 := by omega
  generalize hd' : r.toNat = d at hd ⊢
  generalize hi' : rdi.toNat = e at hdi ⊢
  unfold Wn.numW
  exact Wn.keyP_reg hN1 hN hd hdi hd' hi'

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code_gnh k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64) (x : AbnArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hmiss : MissRuns V mk dd x R ra t) : (fcuts V mk dd x R ra t).Region (OutW V mk dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk⟩ := hpre
  obtain ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA, hwN, hwK, hwS4⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  obtain ⟨-, hhl, -⟩ := kid_facts2 hok hhd
  have hN1 : 1 ≤ x.nst.num := hmemo.2.pos
  have hN : x.nst.num < 2 ^ 16 := hmemo.2.ok.num
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hh32t : hOf t < 2 ^ 32 := by rw [← hrdi]; exact hh32
  have hct : cOf t < 65534 := by unfold cOf; rw [← hsi]; exact hc
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  obtain ⟨v, hv⟩ := view_of_isSome hhd
  have htag : ConLecheX86.Prove.Store.fld (hdrAt x.img.us s.regs.rdi.toBitVec.toNat) 0 8 = tagOf (.e v) := rEntry_hdr_tag hok hv
  have hwN' : WrOK (s.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords) := hwN
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
    exact this
  rw [absGnHC_pre]
  simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xstep 4
  ·
    have hz : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 = 0#32 := by assumption
    have hfc : fvCut x.st (hOf t) = true := by rw [← hrdi]; exact ConLecheX86.F2.Prove.Walk.AbsGoH.rEntry_fvcut hok hv hz
    have hx32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = hOf t := by
      simp only [BitVec.toNat_setWidth]; rw [← hrdi]; omega
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hk hm0
    xrun hk
    xend
    refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by omega) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws x.nst
        ⟨by rw [hx32]; exact awrE_cut hfc, hok, hvok, hvacc', Grow2.refl _, hlen, hmemo, hst,
          fun k _ _ => LiveFrom.refl k x.gen x.ws, rfl⟩)))) ?_
    rw [← hsp]
    simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
    rw [← h14, ← h15]
    xsep hm
  xstep 2
  ·
    have h1 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := by assumption
    have hb : ∃ i ty, x.st.viewE? (hOf t) = some (.fvar i ty) := by
      have e := congrArg BitVec.toNat h1
      rw [rEntry_tag8, htag] at e
      obtain ⟨i, ty, rfl⟩ := (rEntry_tag2 v).mp e
      exact ⟨i, ty, by rw [← hrdi]; exact hv⟩
    xcut .fvar
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hb⟩
    · rw [absGnHC_pre]; simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; exact hm
  ·
    have hnb : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 2#8) = false → ∀ i ty, x.st.viewE? (hOf t) ≠ some (.fvar i ty) := by
      intro h1 i ty hi
      rw [← hrdi, hv] at hi
      cases hi
      have e : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).toNat = 2 := by
        rw [rEntry_tag8, htag]; rfl
      have e' : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := BitVec.eq_of_toNat_eq e
      rw [e'] at h1; exact absurd h1 (by decide)
    have hnb' := hnb (by assumption)
    clear hnb
    simp only [Wn.NumCells]
    xstep 4
    have hkey : s.regs.rdi.toBitVec + (BitVec.setWidth 64 (Wn.numW x.nst.num) - s.regs.rsi.toBitVec) <<< 32 = keyOf x t := by
      rw [BitVec.add_comm, keyOf, ← hdi, ← hsi]; exact key_reg hN1 hN hc hh32
    rw [hkey]
    clear hkey
    refine Wn.Key.wpS_ask (c := x.nst) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmemo.2.ok.len hwN' ?hF (fun j hj => ?_)
    case hF => simp only [Wn.NumCells]; xent
    have hpl : PlOK (Wn.Place.own j).off := ⟨.own j, hj, rfl⟩
    xstep 1
    ·
      refine exit_runs (fun m hm => Runs.mono (hmiss x.nst (Wn.Place.own j).off _ m rfl hpl ?_ ?_) (fun _ h => Or.inl h))
      · refine ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, rfl, rfl, ?_, hnb'⟩
        show (BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).setWidth 8 = _
        rw [hrdi]
        exact BitVec.setWidth_setWidth_of_le _ (by decide)
      · show m ⊨ _ ∗ _ ∗ ((absGnHC V mk dd).pre x t.noMem ∗ R)
        rw [absGnHC_pre]; simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]
        xsep hm
    xstep 1
    ·
      xcut .over
      · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, rfl, hpl, hnb'⟩
      · rw [absGnHC_pre]; simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
    ·
      refine Wn.wpS_nload (c := x.nst) (j := j) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmemo.2.ok.len hj rfl hwN' ?hF ?_
      case hF => xent
      generalize hW : Wn.nRes x.nst.wn j = W
      xrun hk
      have hke : Wn.nKey x.nst.wn j = keyOf x t := by
        have h1 : (Wn.nKey x.nst.wn j).ult (keyOf x t) = false := by assumption
        have h2 : (keyOf x t).ult (Wn.nKey x.nst.wn j) = false := by assumption
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
        exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
      have hsay := Wn.Key.Memo.hit hmemo.2 hj hke
      have hrun : awr x.d x.k (hOf t) (cOf t) x.st = some (W.toNat, x.st) := by
        rw [← hW]; exact Wn.Key.Says.get (e := hOf t) (d := cOf t) hsay hh32t (by omega)
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by omega) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (post_of_awr x.st x.img x.vi x.ws x.nst hok.wf (by rw [← congrArg (fun z : UInt64 => z.toBitVec.toNat) hdi]; exact hhd)
          ⟨by show _ = some ((BitVec.setWidth 64 W).toNat, _); rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := W.isLt; omega)]; exact hrun, hok, hvok, hvacc', Grow2.refl _, hlen, hmemo, hst,
            fun k _ _ => LiveFrom.refl k x.gen x.ws, rfl⟩)))) ?_
      rw [← hsp]
      simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
      rw [← h14, ← h15]
      xsep hm

omit [XHost] in
theorem over_split (r : BitVec 64) {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - 8#64) 8 ∗ (memRegion (r - 32#64) 24 ∗ memRegion (r - BitVec.ofNat 64 dd) (dd - 32)) := by
  have h1 := memRegion_split_top (d := dd) (n := 32) (r := r) h hd
  have h2 := memRegion_split_top (d := 32) (n := 8) (r := r) (by decide) (by decide)
  rw [h1, show memRegion (r - BitVec.ofNat 64 32) 32 = memRegion (r - 8#64) 8 ∗ memRegion (r - 32#64) 24 from h2, sepConj_assoc]

set_option maxHeartbeats 4000000 in
theorem r_over {k : Nat} (hk : XInfixAt code_gnh k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64) (look : Wn.Key.KLookRuns) (x : AbnArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hmiss : MissRuns V mk dd x R ra t) : (fcuts V mk dd x R ra t).Region (OutW V mk dd x R ra t) .over := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hrdx, ⟨i, hi, hrcx⟩, hnb⟩ := hpre
  obtain ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA, hwN, hwK, hwS4⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  obtain ⟨-, hhl, -⟩ := kid_facts2 hok hhd
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hh32t : hOf t < 2 ^ 32 := by rw [← hrdi]; exact hh32
  have hct : cOf t < 65534 := by unfold cOf; rw [← hsi]; exact hc
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  have hkN : Wn.KeyLe x.nst.num (keyOf x t) := (absKeyN_of hmemo.2 hh32t hct).1
  have h32 : 32 ≤ dd := hlim.2.2
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
  obtain ⟨hr8, hw8⟩ := stack_top hstk (n := 8) (by omega)
  obtain ⟨hr32, hw32⟩ := stack_top hstk (n := 32) h32
  have hw8' : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have h := hw8.sub 0 8 (by omega); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  have hr8' : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have h := hr8.sub 0 8 (by omega); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  have hstk' : StackAt 16 (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have e : s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by bv_omega
    unfold StackAt
    rw [e]
    have h1 := hr32.sub 0 24 (by omega)
    have h2 := hw32.sub 0 24 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1 h2
    exact ⟨h1, h2⟩
  rw [absGnHC_pre, over_split _ h32 hd64]
  simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xstep 2
  refine Wn.Key.wpS_lookK look (Q := AbsQ x.d x.k x.st x.nst.num) (N := x.nst.num) (k := keyOf x t) (c := x.nst) (i := i) (F := ?F) hmemo.2 hkN hrdx hi hrcx hwS4 hwK hdf hstk' ?hP ?_
  case hP =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24) 24 ∗ _
    rw [show s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
    xent
  intro j hj s' v hM hmark hsp1 hsv1 hdf1 hdi1 hdx1 hres hm1
  have hrs1 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by rw [hsp1]
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv1
  have hdi2 : s'.regs.rdi = s.regs.rdi := hdi1
  have hdx2 : s'.regs.rdx = s.regs.rdx := hdx1
  have g4' : s'.regs.r13 = s.regs.r13 := g4
  have g5' : s'.regs.r14 = s.regs.r14 := g5
  have g6' : s'.regs.r15 = s.regs.r15 := g6
  have hsaved1 : Kraken.X64.SysV.SavedRegs t s' := ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13', g5.trans h14, g6.trans h15⟩
  have hfix : fixN { x.nst with wk := v } = fixN x.nst := by
    show (x.nst.num, x.nst.old, v.mark) = (x.nst.num, x.nst.old, x.nst.wk.mark)
    rw [hmark]
  have hmemo2 : AbnMemo x.d x.k x.st x.gen x.ws { x.nst with wk := v } := ⟨hmemo.1, hM⟩
  change s'.dmem ⊨ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24) 24 ∗ (Wn.NumCells s.regs.r14.toBitVec { x.nst with wk := v } ∗ _) at hm1
  rw [show s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 32#64 by bv_omega] at hm1
  have hrsB : s.regs.rsp.toBitVec = s'.regs.rsp.toBitVec + 8#64 := by rw [hrs1]; bv_omega
  have hrs1' : RdOK s'.regs.rsp.toBitVec 8 := by rw [hrs1]; exact hr8'
  have hrs0' : RdOK (s'.regs.rsp.toBitVec + 8#64) 8 := by rw [← hrsB]; exact hrs0
  have hwB' : RdOK s'.regs.r15.toBitVec (4 * x.img.us.length) := by rw [g6']; exact hwB
  have hhl' : s'.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi2]; omega
  generalize hM1 : memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 32) = M1 at hm1
  generalize hM2 : memRegion (s.regs.rsp.toBitVec - 32#64) 24 = M2 at hm1
  rw [← hrs1, ← g5', ← g6'] at hm1
  rw [hrsB] at hm1
  have hwS' : WrOK s'.regs.r14.toBitVec 4096 := by rw [g5']; exact hwS4
  obtain ⟨hm1, hents⟩ := Wn.behind_look (c := { x.nst with wk := v }) hm1 rfl
  refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj hm1 ?_
  have hfold : ∀ m : DataMem, (m ⊨ M2 ∗ Wn.NumCells s'.regs.r14.toBitVec { x.nst with wk := v } ∗ ((s'.regs.rsp.toBitVec ↦₆₄ s.regs.rsi.toBitVec) ∗ ((s'.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ M1 ∗
      (StoreCells2 s'.regs.r15.toBitVec s'.regs.r14.toBitVec x.img ∗ V.cells s'.regs.r14.toBitVec x.vi ∗ LiftCells s'.regs.r14.toBitVec x.lim x.gen x.wbase x.ws) ∗ R)) →
      m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ LiftCells s.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗
        Wn.NumCells s.regs.r14.toBitVec { x.nst with wk := v }) ∗ R) := by
    intro m hm
    rw [over_split _ h32 hd64, hM1, hM2]
    rw [← hrsB, hrs1, g5', g6'] at hm
    refine Satisfies.mono ?_ hm
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))) (Entails.of_eq ?_)
    ac_rfl
  clear hM1 hM2
  xrun hk stops ["abs_gnh__miss"]
  ·
    xend
    obtain ⟨r, hr, -, hs⟩ : ∃ r : BitVec 32, s'.regs.rax.toBitVec = r.setWidth 64 ∧ r ≠ 0#32 ∧ AbsQ x.d x.k x.st x.nst.num (keyOf x t) r := by
      rcases hres with h | ⟨h0, -⟩
      · exact h
      · have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
        rw [h0] at hb
        exact absurd hb (by decide)
    have hrun : awr x.d x.k (hOf t) (cOf t) x.st = some (r.toNat, x.st) := Wn.Key.Says.get (e := hOf t) (d := cOf t) hs hh32t (by omega)
    refine go_ret (by show s'.regs.rsp.toBitVec + 16#64 = _; rw [hrs1, hsp]; bv_omega) hdf1 hsaved1 Kept.intro (by omega) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of_awr x.st x.img x.vi x.ws { x.nst with wk := v } hok.wf (by rw [← congrArg (fun z : UInt64 => z.toBitVec.toNat) hdi]; exact hhd)
        ⟨by show _ = some (s'.regs.rax.toBitVec.toNat, _); rw [hr, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := r.isLt; omega)]; exact hrun, hok, hvok, hvacc', Grow2.refl _, hlen, hmemo2, hst,
          fun k _ _ => LiveFrom.refl k x.gen x.ws, hfix⟩)))) ?_
    rw [← hsp, ← h14, ← h15]
    exact hfold _ hm
  ·
    xend
    refine go_full (ls := ⟨x.st, x.img, x.vi, x.ws, { x.nst with wk := v }⟩) (g5.trans h14) (g6.trans h15) hdf1
      ⟨hok, hvok, hvacc', Grow2.refl _, Ext.refl _, hlen, hmemo2, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws, hfix⟩ (AbsLeft.refl hok.wf) ?_
    unfold LSCells
    rw [← hsp, ← h14, ← h15]
    exact hfold _ hm
  ·
    have hbz : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
    obtain ⟨-, i', hi', hci⟩ : s'.regs.rax.toBitVec = 0#64 ∧ ∃ i', Wn.IsPlace i' ∧ s'.regs.rcx.toBitVec = i'.off := by
      rcases hres with ⟨r, hr, hr0, -⟩ | h
      · rw [hr] at hbz
        exact absurd (by bv_omega : r = 0#32) hr0
      · exact h
    refine exit_runs (fun m hm => Runs.mono (hmiss { x.nst with wk := v } i'.off _ m hfix ⟨i', hi', rfl⟩ ?_ ?_) (fun _ h => Or.inl (outcome_nst hfix h)))
    · have hspq : (⟨s'.regs.rsp.toBitVec + 8#64⟩ : UInt64) = s.regs.rsp := UInt64.toBitVec_inj.mp hrsB.symm
      refine ⟨hspq.trans hsp, hsaved1, hdf1, Kept.intro, hdi2.trans hdi, hsi, ?_, ?_, ?_, ?_, (congrArg UInt64.toBitVec hdx2).trans hrdx, hci, ?_, hnb⟩
      · show (s'.regs.rsp.toBitVec + 8#64).toNat % 16 = 8
        rw [← hrsB]; exact hal
      · have h : (absGnHC V mk dd).args ⟨x.toAbsArgs, { x.nst with wk := v }⟩ s := ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc, hcut, hlen, hnw, hmemo2, hst, hlim, hdd⟩
        simp only [absGnHC] at h ⊢
        rw [g4', hdi2, ← hrsB]
        exact h
      · simp only [absGnHC] at hacc0 ⊢
        rw [g5', g6']; exact hacc0
      · show StackAt dd (s'.regs.rsp.toBitVec + 8#64)
        rw [← hrsB]; exact hstk
      · show (BitVec.setWidth 64 (x.img.us.getD s'.regs.rdi.toBitVec.toNat 0#32)).setWidth 8 = _
        rw [hdi2, hrdi]
        exact BitVec.setWidth_setWidth_of_le _ (by decide)
    · show m ⊨ ((s'.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ memRegion (s'.regs.rsp.toBitVec + 8#64 - BitVec.ofNat 64 dd) dd ∗ ((absGnHC V mk dd).pre ⟨x.toAbsArgs, { x.nst with wk := v }⟩ t.noMem ∗ R)
      rw [absGnHC_pre, ← hrsB, ← h14, ← h15]
      exact hfold _ hm

end ConLecheX86.F2.Prove.Walk.AbsGnH
