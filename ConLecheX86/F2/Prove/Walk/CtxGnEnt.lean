import ConLecheX86.F2.Prove.Walk.CtxGnCuts
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.CtxGnStep
import ConLecheX86.F2.Prove.Walk.CtxGnEnds
import ConLecheX86.F2.Prove.Walk.CtxGoREntry
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.F2.Prove.Walk.WkOver
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Walk.WkFull

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxGnCode
open ConLecheX86.F2.Prove.Walk.CtxGo (rEntry_hdr_tag rEntry_tag8)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells numW numW_toNat nKey nRes wnWords oWn IsPlace Place)
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk wpS_call_any sat_open_out)
open ConLecheX86.F2.Prove.Walk.Wn.Key (KArgs KOut lookKC KLookRuns)
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK WkAcc WkPlace wkOff)
open ConLecheX86.F2.Prove.Ctx (PlaceFl)

variable [XHost]

theorem args_pw {V : Tables2} {top m dd : Nat} {x : GnArgs V} {s : MachineData} {pw : PW} (ht : pw.fixN = x.pw.fixN) (hp : PwOK x.st x.opened pw)
    (hm : GnMemo x.st x.d x.vs x.opened pw x.gen x.ws) (h : (gnC V top m dd).args x s) : (gnC V top m dd).args { x with pw := pw } s := by
  obtain ⟨a1, a2, a3, a4, ⟨a5, a6⟩, a7, a8, a9, a10, a11, a12, -, a14⟩ := h
  refine ⟨a1, a2, a3, a4, ⟨a5, ?_⟩, a7, a8, a9, a10, a11, a12, hm, a14⟩
  exact ⟨a6.bok, a6.ext, a6.grow, a6.dec, a6.low, a6.len, a6.rd, a6.places, a6.deep, by
    show ConLecheX86.F2.Prove.Ctx.CtxTab x.b x.opened x.lows pw.top x.cw
    rw [PW.topN ht]; exact a6.ctab, a6.cpl, a6.opn, hp, a6.pacc, a6.wacc⟩

theorem outcome_pw {V : Tables2} {top m dd : Nat} {x : GnArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {pw : PW} (ht : pw.fixN = x.pw.fixN) {st : MachineState}
    (h : (gnC V top m dd).Outcome dd { x with pw := pw } R ra t st) : (gnC V top m dd).Outcome dd x R ra t st := by
  have e : (gnC V top m dd).post { x with pw := pw } = (gnC V top m dd).post x := by
    funext a b
    simp only [gnC, ht]
  unfold Contract.Outcome at h ⊢
  rw [e] at h
  exact h

theorem gnOut_pw {V : Tables2} {m dd : Nat} {x : GnArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {pw : PW} (ht : pw.fixN = x.pw.fixN) {st : MachineState}
    (h : GnOut V m dd { x with pw := pw } R ra t st) : GnOut V m dd x R ra t st := h.imp (outcome_pw ht) (GnBack.at_pw ht)

omit [XHost] in
theorem fixN_wk (pw : PW) {w : WkSt} (hm : w.mark = pw.nst.wk.mark) : PW.fixN { pw with nst := setWk pw.nst w } = pw.fixN := by
  simp only [PW.fixN, hm]

abbrev OnMiss (V : Tables2) (mk dd : Nat) (x : GnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ∀ (pw : PW) (pl : BitVec 64) (s : MachineData) (m : DataMem), pw.fixN = x.pw.fixN → PlOK pl → ((mcuts V mk dd { x with pw := pw } pl R ra t).pre .miss) s →
    (((mcuts V mk dd { x with pw := pw } pl R ra t).mem .miss) s) m → Runs (Kraken.Labels.label! "ctx_gn__miss") { s with dmem := m } (GnOut V mk dd { x with pw := pw } R ra t)

/-! ## The entry -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64) (x : GnArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hmiss : OnMiss V mk dd x R ra t) : (fcuts V mk dd x R ra t).Region (GnOut V mk dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk⟩ := hpre
  obtain ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA, hwN⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hplc : PwOK x.st x.opened x.pw := hk32.2.plc
  obtain ⟨-, hhl, -⟩ := kid_facts2 hok hhd
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hrsi : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
  have hh32t : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [← hdi]; exact hh32
  have hct : t.regs.rsi.toBitVec.toNat < 65534 := by rw [← hsi]; exact hc
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  obtain ⟨v, hv⟩ := view_of_isSome hhd
  have htag : ConLecheX86.Prove.Store.fld (hdrAt x.img.us s.regs.rdi.toBitVec.toNat) 0 8 = tagOf (.e v) := rEntry_hdr_tag hok hv
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
  obtain ⟨NR, hNR⟩ : ∃ NR, NumCells s.regs.r14.toBitVec x.pw.nst = ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW x.pw.nst.num) ∗ NR := ⟨_, rfl⟩
  have hback : ∀ (q : MachineData) (m : DataMem), q.regs.rsp = s.regs.rsp → (m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ CxCells s.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw ∗
        ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)) ∗ R)) →
      m ⊨ (q.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (q.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((ctxGnC V mk dd).pre x t.noMem ∗ R) := by
    intro q m e hm
    rw [ctxGnC_pre, e, ← h14, ← h15]
    exact hm
  rw [ctxGnC_pre]
  simp only [CxCells, LiftCells, StoreCells2, PwCells, PlaceFl]
  rw [← h14, ← h15, hNR]
  xstep 4
  ·
    have h1 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := by assumption
    have hb : ∃ i ty, x.st.viewE? (hOf t) = some (.fvar i ty) := by
      have e := congrArg BitVec.toNat h1
      rw [rEntry_tag8, htag] at e
      obtain ⟨i, ty, rfl⟩ := (rEntry_tag2 v).mp e
      exact ⟨i, ty, by rw [← hrdi]; exact hv⟩
    xcut .fvar
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hb⟩
    · refine hback _ _ rfl ?_
      simp only [CxCells, LiftCells, StoreCells2, PwCells, PlaceFl]
      rw [hNR]
      xsep hm
  have hnb : ∀ i ty, x.st.viewE? (hOf t) ≠ some (.fvar i ty) := by
    have h1 : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 2#8) = false := by assumption
    intro i ty hi
    rw [← hrdi, hv] at hi
    cases hi
    have e : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).toNat = 2 := by
      rw [rEntry_tag8, htag]; rfl
    have e' : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := BitVec.eq_of_toNat_eq e
    rw [e'] at h1; exact absurd h1 (by decide)
  xstep 1
  have hkey : s.regs.rdi.toBitVec + (BitVec.setWidth 64 (numW x.pw.nst.num) - s.regs.rsi.toBitVec) <<< 32 = keyOf x t := (BitVec.add_comm _ _).trans <|
    ConLecheX86.F2.Prove.Walk.Wn.key_reg hplc.pos hplc.num.num (Nat.le_of_lt hct) (by rw [← hdi]; exact hh32) hrsi hrdi
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyOf x t := ⟨_, rfl⟩
  rw [← hK] at hkey
  xstep 3
  rw [hkey]
  refine ConLecheX86.F2.Prove.Walk.Wn.Key.wpS_ask (c := x.pw.nst) (F := ?F) (S := s.regs.r14.toBitVec) rfl hplc.num.len hwN ?hF fun j hj => ?_
  case hF => rw [hNR]; xent
  xstep 1
  ·
    refine exit_runs (fun m hm => Runs.mono (hmiss x.pw (Place.own j).off _ m rfl ⟨.own j, hj, rfl⟩ ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hK, rfl, by
      show (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32).setWidth 8 = _; rw [hrdi], hnb⟩ ?_) (fun _ h => Or.inl h))
    refine hback _ _ rfl ?_
    simp only [CxCells, LiftCells, StoreCells2, PwCells, PlaceFl]
    xsep hm
  xstep 1
  ·
    xcut .over
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hK, ⟨.own j, hj, rfl⟩, hnb⟩
    · refine hback _ _ rfl ?_
      simp only [CxCells, LiftCells, StoreCells2, PwCells, PlaceFl]
      xsep hm
  ·
    have hke : nKey x.pw.nst.wn j = K := by
      have h1 : (nKey x.pw.nst.wn j).ult K = false := by assumption
      have h2 : K.ult (nKey x.pw.nst.wn j) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    refine ConLecheX86.F2.Prove.Walk.Wn.wpS_nload (c := x.pw.nst) (j := j) (F := ?F) (S := s.regs.r14.toBitVec) rfl hplc.num.len hj rfl hwN ?hF ?_
    case hF => xent
    obtain ⟨A, hA⟩ : ∃ A : BitVec 32, A = nRes x.pw.nst.wn j := ⟨_, rfl⟩
    rw [← hA]
    have hrun : clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (A.toNat, x.st) := by
      have hc' : cOf t < 65534 := by rw [← hrsi]; exact hc
      have h := hmemo.first j hj
      rw [hke, hK] at h
      rw [hA]
      exact (ClQ.walk hplc.pos hplc.num.num hh32t hct).mp h
    xstep 1
    xend
    refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by omega) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws x.pw x.gen x.c48
        ⟨by show _ = some ((BitVec.setWidth 64 A).toNat, _); rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := A.isLt; omega)]; exact hrun, hok, hvok, hvacc', Grow2.refl _, hlen, hmemo, hst,
          fun k _ _ => LiveFrom.refl k x.gen x.ws, rfl, hplc⟩)))) ?_
    rw [← hsp, ← h14, ← h15]
    simp only [CxCells, LiftCells, StoreCells2, PwCells, PlaceFl]
    xsep hm

theorem look_step {rest : Program} {Q : MachineData → Prop} {T : MachineState → Prop} {s : MachineData} {P F : SepProp} (look : KLookRuns) (x : KArgs)
    (hP : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec x.c ∗ F)) (hargs : lookKC.args x s.noMem) (hacc : lookKC.acc x s.noMem)
    (hdf : s.df = false) (hst : StackAt 16 (s.regs.rsp.toBitVec - 8#64))
    (h : ∀ j, XInfixAt rest j → ∀ (s' : MachineData) (v : WkSt), KOut x s s' v → s'.regs.rsp = s.regs.rsp → Kraken.X64.SysV.SavedRegs s s' → s'.df = false →
      s'.regs.rdi = s.regs.rdi → s'.regs.rdx = s.regs.rdx →
      (s'.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec (setWk x.c v) ∗ F)) → Runs (Host.addrOf j) s' T) :
    wpS (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "wk_look") .after_current_instruction)))) :: rest) Q (fun a s => Runs a s T) s (Satisfies P) := by
  have hspl := memRegion_split_top (d := 24) (n := 8) (r := s.regs.rsp.toBitVec) (by decide) (by decide)
  have e16 : s.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 := by bv_omega
  refine wpS_call_any (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 16 ∗ (NumCells s.regs.r14.toBitVec x.c ∗ F))
    (entails_trans hP (Entails.of_eq (by rw [hspl, sepConj_assoc]))) (StackAt.ret_below hst) fun j hj m hm' => ?_
  have hrs : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp s 0
  refine runs_trans (look.1 x F (Host.addrOf j) { callEntry s 0 with dmem := m } hargs hacc hdf
    (by show StackAt 16 (callEntry s 0).regs.rsp.toBitVec; rw [hrs]; exact hst)
    (by show m ⊨ ((callEntry s 0).regs.rsp.toBitVec ↦₆₄ _) ∗ memRegion ((callEntry s 0).regs.rsp.toBitVec - _) 16 ∗ _; rw [hrs, ← e16]; exact hm')) fun st hst => ?_
  obtain ⟨s', pc⟩ := st
  obtain ⟨hpc, ⟨h1, h2, h3, h4⟩, -, h5, h6⟩ | ⟨h1, -⟩ := hst
  · have hpc : pc = Host.addrOf j := hpc
    rw [hpc]
    have h7 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm1 => sat_join_owned (n := 16) (by decide) hm1) h4)
    rw [hrs, ← e16, ← sepConj_assoc, ← hspl] at h7
    obtain ⟨v, ho, h9⟩ := sat_open_out h7
    refine h j hj s' v ⟨ho.ok, ho.inv, ho.hit, ho.mark, ho.place⟩ ?_ h3 h2 h5 h6 h9
    apply UInt64.toBitVec_inj.mp
    rw [h1]
    show (callEntry s 0).regs.rsp.toBitVec + 8 = _
    rw [hrs]; bv_omega
  · exact h1.elim

omit [XHost] in
theorem area32 (r : BitVec 64) {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - 8#64) 8 ∗ (memRegion (r - 32#64) 24 ∗ memRegion (r - BitVec.ofNat 64 dd) (dd - 32)) := by
  have h1 := memRegion_split_top (d := dd) (n := 32) (r := r) h hd
  have h2 := memRegion_split_top (d := 32) (n := 8) (r := r) (by decide) (by decide)
  rw [h1, show memRegion (r - BitVec.ofNat 64 32) 32 = memRegion (r - 8#64) 8 ∗ memRegion (r - 32#64) 24 from h2, sepConj_assoc]

theorem wpS_ents {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A F : SepProp} {S : BitVec 64} {c : NumSt}
    (k : MemRd (Satisfies (A ∗ NumCells S c ∗ F)) (S + 3908#64) .W32 c.wk.ents → wpS p Q E s (Satisfies (A ∗ NumCells S c ∗ F))) : wpS p Q E s (Satisfies (A ∗ NumCells S c ∗ F)) :=
  k (ConLecheX86.F2.Prove.Walk.Wn.ents_rd (F := A ∗ F) (Entails.of_eq (by ac_rfl)))

set_option maxHeartbeats 4000000 in
theorem r_over {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64) (h32 : 32 ≤ dd) (look : KLookRuns) (x : GnArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (hmiss : OnMiss V mk dd x R ra t) : (fcuts V mk dd x R ra t).Region (GnOut V mk dd x R ra t) .over := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hrdx, hrcx, hnb⟩ := hpre
  obtain ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA, hwN⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hplc : PwOK x.st x.opened x.pw := hk32.2.plc
  obtain ⟨-, hhl, -⟩ := kid_facts2 hok hhd
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hrsi : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
  have hh32t : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [← hdi]; exact hh32
  have hct : t.regs.rsi.toBitVec.toNat < 65534 := by rw [← hsi]; exact hc
  have hc' : cOf t < 65534 := by rw [← hrsi]; exact hc
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
  obtain ⟨hr8, hw8⟩ := stack_top hstk (n := 8) (by omega)
  obtain ⟨hr32, hw32⟩ := stack_top hstk (n := 32) h32
  have hw8' : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have h := hw8.sub 0 8 (by omega); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  have hr8' : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have h := hr8.sub 0 8 (by omega); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  rw [ctxGnC_pre, area32 _ h32 hd64]
  simp only [CxCells, LiftCells, StoreCells2, PwCells, PlaceFl]
  rw [← h14, ← h15]
  xstep 2
  refine look_step look ⟨ClQ x.pw.d x.pw.vs x.opened x.st x.pw.nst.num, keyOf x t, x.pw.nst⟩ (F := ?F) ?hP ?ha ?hac hdf ?hs ?_
  case ha => exact ⟨hplc.num, hplc.pos, hplc.inv, ConLecheX86.F2.Prove.Walk.Wn.keyP_le hh32t (by omega) hplc.pos (Nat.le_refl _) hplc.num.num, hrdx⟩
  case hac => exact ⟨hwS, hk32.2.wacc⟩
  case hs =>
    show StackAt 16 (s.regs.rsp.toBitVec - 8#64 - 8#64)
    have e : s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by bv_omega
    unfold StackAt
    rw [e]
    have h1 := hr32.sub 0 24 (by omega)
    have h2 := hw32.sub 0 24 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1 h2
    exact ⟨h1, h2⟩
  case hP =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24) 24 ∗ _
    rw [show s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
    xent
  intro j hj s' v ho hsp1 hsv1 hdf1 hdi1 hdx1 hm1
  have hrs1 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by rw [hsp1]
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv1
  have hdi2 : s'.regs.rdi = s.regs.rdi := hdi1
  have hdx2 : s'.regs.rdx = s.regs.rdx := hdx1
  have g5' : s'.regs.r14 = s.regs.r14 := g5
  have g6' : s'.regs.r15 = s.regs.r15 := g6
  have hsaved1 : Kraken.X64.SysV.SavedRegs t s' := ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13', g5.trans h14, g6.trans h15⟩
  have hfix := fixN_wk x.pw ho.mark
  have hplc2 : PwOK x.st x.opened { x.pw with nst := setWk x.pw.nst v } := hplc.asked hplc.tab ho.ok ho.inv x.pw.first x.pw.left
  have hmemo2 : GnMemo x.st x.d x.vs x.opened { x.pw with nst := setWk x.pw.nst v } x.gen x.ws := ⟨hmemo.d_, hmemo.vs_, hmemo.first, hmemo.old⟩
  have h8 : BitVec.toNat (8#64) = 8 := rfl
  have hback : ∀ (q : MachineData) (m : DataMem), q.regs.rsp = s.regs.rsp → (m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        CxCells s.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw { x.pw with nst := setWk x.pw.nst v } ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)) ∗ R)) →
      m ⊨ (q.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (q.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((ctxGnC V mk dd).pre { x with pw := { x.pw with nst := setWk x.pw.nst v } } t.noMem ∗ R) := by
    intro q m e hm
    rw [ctxGnC_pre, e, ← h14, ← h15]
    exact hm
  change s'.dmem ⊨ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec (setWk x.pw.nst v) ∗ _) at hm1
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
  refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj hm1 ?_
  have hfold : ∀ m : DataMem, (m ⊨ M2 ∗ NumCells s'.regs.r14.toBitVec (setWk x.pw.nst v) ∗ ((s'.regs.rsp.toBitVec ↦₆₄ s.regs.rsi.toBitVec) ∗ ((s'.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ M1 ∗
      (StoreCells2 s'.regs.r15.toBitVec s'.regs.r14.toBitVec x.img ∗ V.cells s'.regs.r14.toBitVec x.vi ∗ (LiftCells s'.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗
        ((s'.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low) ∗ X86WP.Heap.pointsToWords32 (s'.regs.r14.toBitVec + 277872640#64) x.cw ∗ ((s'.regs.r14.toBitVec + 3672#64) ↦₆₄ x.pw.top) ∗
        PlaceFl s'.regs.r14.toBitVec x.lim x.pw.first x.pw.left x.pw.ser x.pw.sers x.pw.tab) ∗ ((s'.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)) ∗ R)) →
      m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        CxCells s.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw { x.pw with nst := setWk x.pw.nst v } ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)) ∗ R) := by
    intro m hm
    rw [area32 _ h32 hd64, hM1, hM2]
    simp only [CxCells, PwCells]
    rw [← hrsB, hrs1, g5', g6'] at hm
    refine Satisfies.mono ?_ hm
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))) (Entails.of_eq ?_)
    ac_rfl
  clear hM1 hM2
  xrun hk stops ["ctx_gn__miss"]
  rotate_left
  ·
    have hb0 : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
    have hwS' : WrOK s'.regs.r14.toBitVec 4096 := by rw [g5']; exact hwS
    obtain ⟨T, hT⟩ : ∃ T : BitVec 64, T = BitVec.ofNat 64 x.img.top := ⟨_, rfl⟩
    rw [← hT]
    refine wpS_ents fun hrd => ?_
    xrun hk stops ["ctx_gn__miss", "ctx_back"]
    ·
      obtain ⟨q, hq⟩ : ∃ q : UInt64, q = { toBitVec := T >>> 4 + 4194303#64 } := ⟨_, rfl⟩
      rw [← hq]
      refine exit_runs (fun m hm => Runs.done (Or.inl (go_back (g4.trans h13') (g5.trans h14) (g6.trans h15) hdf1 Kept.intro (LS.OK.ofPw hok hvok hvacc' hlen hmemo2 hst hfix hplc2) ?_)))
      rw [hT] at hm
      have h := hfold _ hm
      rw [hsp, h14, h15] at h
      exact h
    ·
      have h0 : s'.regs.rax.toBitVec = 0#64 := by
        by_cases hz : s'.regs.rax.toBitVec = 0#64
        · exact hz
        · obtain ⟨r, hr, -⟩ := ho.hit hz
          have hb := hb0
          rw [show s'.regs.rax.toBitVec = r.setWidth 64 from hr] at hb ⊢
          rw [show r = 0#32 by bv_omega]; rfl
      obtain ⟨i, hi, hci⟩ : ∃ i : Place, IsPlace i ∧ s'.regs.rcx.toBitVec = i.off := by
        obtain h | ⟨p, hp, h⟩ := ho.place h0
        · obtain ⟨i, hi, hci⟩ := hrcx
          exact ⟨i, hi, by rw [show s'.regs.rcx = s.regs.rcx from h]; exact hci⟩
        · exact ⟨.far p, hp, h⟩
      refine exit_runs (fun m hm => Runs.mono (hmiss { x.pw with nst := setWk x.pw.nst v } i.off _ m hfix ⟨i, hi, rfl⟩ ?_ ?_) (fun _ h => Or.inl (gnOut_pw hfix h)))
      · have hspq : (⟨s'.regs.rsp.toBitVec + 8#64⟩ : UInt64) = s.regs.rsp := UInt64.toBitVec_inj.mp hrsB.symm
        refine ⟨hspq.trans hsp, hsaved1, hdf1, Kept.intro, hdi2.trans hdi, hsi, ?_, ?_, ?_, ?_, (congrArg UInt64.toBitVec hdx2).trans hrdx, hci, ?_, hnb⟩
        · show (s'.regs.rsp.toBitVec + 8#64).toNat % 16 = 8
          rw [← hrsB]; exact hal
        · have h := args_pw hfix hplc2 hmemo2 hargs
          simp only [gnC] at h ⊢
          rw [g4, g5', hdi2, ← hrsB]
          exact h
        · simp only [gnC] at hacc0 ⊢
          rw [g5', g6']; exact hacc0
        · show StackAt dd (s'.regs.rsp.toBitVec + 8#64)
          rw [← hrsB]; exact hstk
        · show (BitVec.setWidth 64 (x.img.us.getD s'.regs.rdi.toBitVec.toNat 0#32)).setWidth 8 = _
          rw [hdi2, hrdi]
          exact BitVec.setWidth_setWidth_of_le _ (by decide)
      · rw [hT] at hm
        exact hback _ _ (UInt64.toBitVec_inj.mp hrsB.symm) (hfold _ hm)
  ·
    xend
    have hz : s'.regs.rax.toBitVec ≠ 0#64 := by
      intro hz
      have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
      rw [hz] at hb
      exact absurd hb (by decide)
    obtain ⟨r, hr, hs⟩ := ho.hit hz
    have hr : s'.regs.rax.toBitVec = r.setWidth 64 := hr
    have hs : ClQ x.pw.d x.pw.vs x.opened x.st x.pw.nst.num (keyOf x t) r := hs
    rw [hmemo.d_, hmemo.vs_] at hs
    replace hs := (ClQ.walk hplc.pos hplc.num.num hh32t hct).mp hs
    refine go_ret (by show s'.regs.rsp.toBitVec + 16#64 = _; rw [hrs1, hsp]; bv_omega) hdf1 hsaved1 Kept.intro (by omega) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws { x.pw with nst := setWk x.pw.nst v } x.gen x.c48
        ⟨by show _ = some (s'.regs.rax.toBitVec.toNat, _); rw [hr, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := r.isLt; omega)]; exact hs, hok, hvok, hvacc', Grow2.refl _, hlen, hmemo2, hst,
          fun k _ _ => LiveFrom.refl k x.gen x.ws, hfix, hplc2⟩)))) ?_
    rw [← hsp, ← h14, ← h15]
    exact hfold _ hm

end ConLecheX86.F2.Prove.Walk.CtxGn
