import ConLecheX86.Prove.F5.InstLiftGoROut
import ConLecheX86.F2.Prove.Walk.WkFullAsk
import ConLecheX86.F2.Prove.F5.InstLiftGoEnds
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.KeyLook

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

def _root_.ConLecheX86.F2.Prove.F5.InstLift.GoArgs.withWk {V : Tables2} (x : GoArgs V) (w : ConLecheX86.Hand.Kept.WkTab.WkSt) : GoArgs V := { x with gen := { x.gen with nst := { x.gen.nst with wk := w } } }

theorem ilMemo_withWk {vs : Array Handle} {st : Store} {c : Walk.Wn.NumSt} {w : ConLecheX86.Hand.Kept.WkTab.WkSt} {g : Gens} (h : w.mark = c.wk.mark) :
    ILMemo vs st { c with wk := w } g = ILMemo vs st c g := by simp only [ILMemo, h]

theorem il_push_split {q : BitVec 64} {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 (dd - 8)) (dd - 8) = memRegion (q - BitVec.ofNat 64 24) 24 ∗ memRegion (q - BitVec.ofNat 64 (dd - 8)) (dd - 32) := by
  have h := memRegion_split_top (n := 24) (d := dd - 8) (r := q) (by lia) (by lia)
  rwa [show dd - 8 - 24 = dd - 32 by lia] at h

variable [XHost]

theorem own_withWk {V : Tables2} {dd c : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {w : ConLecheX86.Hand.Kept.WkTab.WkSt} (hw : w.mark = x.gen.nst.wk.mark)
    {st : MachineState} (h : LiftOwn dd (x.withWk w) c R ra t st) : LiftOwn dd x c R ra t st := by
  obtain ⟨h1, h2, h3, h4, h5, ls, hls, hr, hm⟩ := h
  exact ⟨h1, h2, h3, h4, h5, ls, ⟨hls.img, hls.vok, hls.vacc, hls.grow, hls.ext, hls.len, ⟨hls.memo.1, hls.memo.2.1, hls.memo.2.2.trans hw⟩, hls.stamps, hls.live⟩, hr, hm⟩

theorem outcome_withWk {V : Tables2} {mk dd : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {w : ConLecheX86.Hand.Kept.WkTab.WkSt} (hw : w.mark = x.gen.nst.wk.mark)
    {st : MachineState} (h : OutW V mk dd (x.withWk w) R ra t st) : OutW V mk dd x R ra t st := by
  have e : (instLiftGoC V mk dd).post (x.withWk w) = (instLiftGoC V mk dd).post x := by
    funext a b
    simp only [instLiftGoC, GoArgs.withWk, ilMemo_withWk hw]
  refine h.imp (fun h => ?_) (own_withWk hw)
  unfold Contract.Outcome at h ⊢
  rw [e] at h
  exact h

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat) (x : GoArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData)
    (hbvar : ∀ (s : MachineData) (m : DataMem), ((cuts V mk dd x 0#64 R ra t).pre .bvar) s → (((cuts V mk dd x 0#64 R ra t).mem .bvar) s) m →
      Runs (Kraken.Labels.label! "inst_lift_go__bvar") { s with dmem := m } (OutW V mk dd x R ra t))
    (hmiss : ∀ (pl : BitVec 64), PlOK pl → ∀ (s : MachineData) (m : DataMem), ((cuts V mk dd x pl R ra t).pre .miss) s → (((cuts V mk dd x pl R ra t).mem .miss) s) m →
      Runs (Kraken.Labels.label! "inst_lift_go__miss") { s with dmem := m } (OutW V mk dd x R ra t)) :
    (fcuts V mk dd x R ra t).Region (OutW V mk dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hdf, hal, hargs, hacc0, hstk, hdd⟩ := hpre
  subst hst
  obtain ⟨hok, hvok, hrdi, hdec, hdep, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr⟩ := id hargs
  have hrsi := hdep.le
  obtain ⟨hacc, hvacc, hwacc, hracc⟩ := id hacc0
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  obtain ⟨-, hdiw, -⟩ := kid_facts2 hok hdec
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have hrd := il_ret_rd hstk
  rw [goC_pre]
  simp only [LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, Walk.Wn.NumCells]
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyOf x s := ⟨_, rfl⟩
  xstep 3
  ·
    xend
    exact il_go_end ⟨GiveUp.exhausted, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ hm
      (il_af_cons (il_af_cons il_af_frame))
  have hg : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  xstep 3
  ·
    have ht : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 1#8 := by assumption
    obtain ⟨j, rfl⟩ := il_tag1 hok hv ht
    refine exit_runs (fun m hm => Runs.mono (hbvar _ m ⟨⟨il_frame hrsi (by simp) rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ hal (il_ult_false hg) hargs hacc0 hstk hdd,
      rfl, rfl, rfl, rfl, rfl⟩, j, hv⟩ ?_) (fun _ h => Or.inl h))
    simp only [cuts, Mem0, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, Walk.Wn.NumCells]
    xsep hm
  have ht : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 1#8) = false := by assumption
  have hne1 := il_tag_ne1 hok hv ht
  have top : ∀ {q : MachineData}, q.regs.rsp = s.regs.rsp → q.regs.r13 = s.regs.r13 → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = false → Kept s q →
      q.regs.rdi = s.regs.rdi → q.regs.rsi = s.regs.rsi → q.regs.rbx = s.regs.rbx → q.regs.rbp = s.regs.rbp → q.regs.r12 = s.regs.r12 → Top0 mk dd x s q :=
    fun e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 => ⟨il_frame (hdep.lt hv hne1) (by rw [e1]; simp) e2 e3 e4 e5 e6 hal (il_ult_false hg) hargs hacc0 hstk hdd, e7, e8, e9, e10, e11⟩
  xstep 4
  have hkey : s.regs.rdi.toBitVec + (BitVec.setWidth 64 (Walk.Wn.numW x.gen.nst.num) - s.regs.rsi.toBitVec) <<< 32 = K := by
    rw [hK]
    have h := Walk.Wn.keyP_reg (N := x.gen.nst.num) (d := s.regs.rsi.toBitVec.toNat) (e := s.regs.rdi.toBitVec.toNat) (r := s.regs.rsi.toBitVec) (rdi := s.regs.rdi.toBitVec) hmo.1.pos hmo.1.lt hrsi hrdi rfl rfl
    unfold Walk.Wn.numW
    rw [BitVec.add_comm]
    exact h
  rw [hkey]
  clear hkey
  refine Walk.Wn.Key.wpS_ask (c := x.gen.nst) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmo.1.ok.len hwacc.2.1 ?hF fun j hj => ?_
  case hF => unfold Walk.Wn.NumCells; xent
  have hpl : Walk.Wn.IsPlace (.own j) := hj
  xstep 1
  ·
    refine exit_runs (fun m hm => Runs.mono (hmiss _ ⟨_, hpl, rfl⟩ _ m ⟨top rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hK, rfl, rfl, v, hv, hne1⟩ ?_) (fun _ h => Or.inl h))
    simp only [cuts, Mem0, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2]
    xsep hm
  xstep 1
  ·
    xcut .over
    · exact ⟨top rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hK, ⟨_, hpl, rfl⟩, v, hv, hne1⟩
    · simp only [Mem0, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2]
      xsep hm
  ·
    have hke : Walk.Wn.nKey x.gen.nst.wn j = K := by
      have h1 : (Walk.Wn.nKey x.gen.nst.wn j).ult K = false := by assumption
      have h2 : K.ult (Walk.Wn.nKey x.gen.nst.wn j) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    have hst : IStable x.vs x.st (hOf s) (cOf s) (Walk.Wn.nRes x.gen.nst.wn j).toNat := by
      have h := Walk.Wn.Key.Memo.hit hmo.1 hj (hke.trans hK)
      exact Walk.Wn.Key.Says.get h hrdi hrsi
    refine Walk.Wn.wpS_nload (c := x.gen.nst) (j := j) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmo.1.ok.len hj rfl hwacc.2.1 ?hF ?_
    case hF => xent
    obtain ⟨W, hW⟩ : ∃ W : BitVec 32, W = Walk.Wn.nRes x.gen.nst.wn j := ⟨_, rfl⟩
    rw [← hW] at hst ⊢
    have hres : (BitVec.setWidth 64 W).toNat = W.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans W.isLt (by decide))
    xrun hk
    xend
    refine il_go_ret (by simp) hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (by lia) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (il_post_of x.st x.img x.vi x.gen x.ws
        ⟨by show ilw _ _ _ _ = some ((BitVec.setWidth 64 W).toNat, _); rw [hres]; exact hst, hok, hvok, hvacc, Grow2.refl _, hwl, hmo, hsl,
          fun k _ _ _ => LiveFrom.refl k x.gen.walk x.ws⟩)))) ?_
    simp only [ILCells, ILRange, StoreCells2, HotCellsApp2]
    xsep hm

theorem il_stk_below {D d f : Nat} {r : BitVec 64} (h : StackAt D r) (hf : f + d ≤ D) (hD : D < 2 ^ 64) : StackAt d (r - BitVec.ofNat 64 f) := by
  have hr := r.isLt
  have e : ((r - BitVec.ofNat 64 f - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 D)).toNat = D - f - d := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  exact ⟨h.1.within (by rw [e]; lia), h.2.within (by rw [e]; lia)⟩

theorem il_args_withWk {V : Tables2} {mk dd : Nat} {x : GoArgs V} {t : MachineData} {w : ConLecheX86.Hand.Kept.WkTab.WkSt}
    (hm : Walk.Wn.Key.Memo (Walk.Wn.Key.Says (2 ^ 32) 65535 x.gen.nst.num (ILiftP x.vs x.st)) x.gen.nst.num { x.gen.nst with wk := w }) (h : (instLiftGoC V mk dd).args x t) :
    (instLiftGoC V mk dd).args (x.withWk w) t := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, a12, a13, a14⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ⟨hm, rfl, rfl⟩, a12, a13, a14⟩

set_option maxHeartbeats 4000000 in
theorem r_over {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat) (look : Walk.Wn.Key.KLookRuns) (x : GoArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData)
    (hmiss : ∀ (w : ConLecheX86.Hand.Kept.WkTab.WkSt) (pl : BitVec 64), w.mark = x.gen.nst.wk.mark → PlOK pl → ∀ (s : MachineData) (m : DataMem),
      ((cuts V mk dd (x.withWk w) pl R ra t).pre .miss) s → (((cuts V mk dd (x.withWk w) pl R ra t).mem .miss) s) m →
      Runs (Kraken.Labels.label! "inst_lift_go__miss") { s with dmem := m } (OutW V mk dd x R ra t)) :
    (fcuts V mk dd x R ra t).Region (OutW V mk dd x R ra t) .over := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩, hdi, hsi, hbx, hbp, h12⟩, hdx, ⟨i, hi, hcx⟩, v, hv, hne1⟩ := hpre
  obtain ⟨-, hvok, -, -, -, -, -, -, hwl, -, hmo, hsl, -, -⟩ := id hargs
  obtain ⟨-, hvacc, -, -⟩ := id hacc0
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  have hdd : 48 ≤ dd := by lia
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]; simp
  have hwS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hwS
  have hwK : ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec := by rw [h14]; exact hwA.2.2.2
  have hus : hOf t < x.img.us.length := by
    obtain ⟨-, h, -⟩ := kid_facts2 hiok hhd
    lia
  have hst16 : StackAt 16 (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have h := il_stk_below hstk (d := 16) (f := 16) (by lia) hd64
    rw [← hsp] at h
    rwa [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by bv_omega]
  obtain ⟨hrs0, -⟩ := il_stack_top hstk (n := 0) (by lia)
  obtain ⟨hrs8, hws8⟩ := il_stack_top hstk (n := 8) (by lia)
  rw [← hsp] at hrs0 hrs8 hws8
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at hrs0
  simp only [Mem0, LSCells, LS.ofArgs, ILCells, ILRange]
  rw [← h14, ← h15, ← hsp]
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyOf x t := ⟨_, rfl⟩
  rw [← hK] at hdx
  have hkey := (Walk.Wn.keyP_of hh32 (Nat.le_of_lt hc) hmo.1.pos hmo.1.lt).1
  change ConLecheX86.F2.Prove.Walk.Wn.KeyLe _ (keyOf x t) at hkey
  rw [← hK] at hkey
  xstep 2
  refine Walk.Wn.Key.wpS_lookK (i := i) (k := K) (c := x.gen.nst) (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 32) ∗ (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen.walk) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws) ∗
        ILRange s.regs.r14.toBitVec x.top x.cs) ∗ R)
    look hmo.1 hkey hdx hi hcx hwS' hwK hdf hst16 ?_ ?_
  · rw [il_push_split (by lia) hd64]
    simp only [ILRange]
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
        ILCells s'.regs.r14.toBitVec x.lim { x.gen with nst := { x.gen.nst with wk := w } } x.wbase x.ws ∗ ILRange s'.regs.r14.toBitVec x.top x.cs) ∗ R := by
    rw [← hrsp2, hrsp', e14, e15, il_push_split (by lia) hd64]
    refine SepProp.Satisfies.mono (Entails.of_eq ?_) hmem'
    simp only [ILCells]
    show memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24) 24 ∗ (Walk.Wn.NumCells s.regs.r14.toBitVec { x.gen.nst with wk := w } ∗ _) = _
    generalize Walk.Wn.NumCells s.regs.r14.toBitVec { x.gen.nst with wk := w } = N0
    ac_rfl
  have hrsA : RdOK s'.regs.rsp.toBitVec 8 := by rw [hrsp']; exact hrs8.sub 0 8 (by lia) |> fun h => by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  have hrsB : RdOK (s'.regs.rsp.toBitVec + 8#64) 8 := by rw [← hrsp2]; exact hrs0
  have hreg : memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd = memRegion s'.regs.rsp.toBitVec 8 ∗ memRegion (s'.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 8)) (dd - 8) := by
    rw [← hsp, il_top8 (by lia) hd64, hrsp']
  have ht : t.regs.rsp.toBitVec = s'.regs.rsp.toBitVec + 8#64 := by rw [← hsp, hrsp2]
  have hwB' : RdOK s'.regs.r15.toBitVec (4 * x.img.us.length) := by rw [e15, h15]; exact hwB
  have hus' : s'.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi2]; exact hus
  have hrE : RdOK (s'.regs.r14.toBitVec + 3908#64) 4 := by rw [e14]; exact RdOK.of_wr (hwS'.sub 3908 4 (by decide))
  obtain ⟨ZE, hZE, -⟩ := Walk.Wn.numCells_ents s'.regs.r14.toBitVec { x.gen.nst with wk := w }
  simp only [StoreCells2, ILCells, hZE] at hmem2
  clear hmem' hrs0 hrs8 hws8 hst16
  refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj' hmem2 ?_
  xrun hk stops ["inst_lift_go__miss"]
  ·
    have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
    obtain ⟨r, hr, -, hs⟩ : ∃ r : BitVec 32, s'.regs.rax.toBitVec = r.setWidth 64 ∧ r ≠ 0#32 ∧ Walk.Wn.Key.Says (2 ^ 32) 65535 x.gen.nst.num (ILiftP x.vs x.st) K r := by
      obtain h | ⟨h, -⟩ := hor
      · exact h
      · rw [h] at hb; exact absurd hb (by decide)
    have hst : IStable x.vs x.st (hOf t) (cOf t) r.toNat := hs _ _ hK hh32 (Nat.le_of_lt hc)
    have hres : s'.regs.rax.toBitVec.toNat = r.toNat := by
      rw [hr, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans r.isLt (by decide))
    xend
    refine il_go_ret (by show s'.regs.rsp.toBitVec + 16#64 = _; rw [ht, BitVec.add_assoc]; rfl) hdf' ⟨gbx.trans hbx, gbp.trans hbp, g12.trans h12, g13.trans h13, g14.trans h14, g15.trans h15⟩
      Kept.intro (by lia) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (il_post_of x.st x.img x.vi { x.gen with nst := { x.gen.nst with wk := w } } x.ws
        ⟨by show ilw _ _ _ _ = some (s'.regs.rax.toBitVec.toNat, _); rw [hres]; exact hst, hiok, hvok, hvacc, Grow2.refl _, hwl, ⟨hm', rfl, hmk'⟩, hsl,
          fun k _ _ _ => LiveFrom.refl k x.gen.walk x.ws⟩)))) ?_
    rw [hreg, ht, ← h14, ← h15, ← e14, ← e15]
    simp only [StoreCells2, ILCells, hZE]
    xsep hm
  ·
    refine own_out (x := x) (c := cOf t) (R := R) (ra := ra) ⟨x.st, x.img, x.vi, { x.gen with nst := { x.gen.nst with wk := w } }, x.ws⟩ (fun st h => Or.inl (Or.inr h))
      ⟨hiok, hvok, hvacc, Grow2.refl _, Ext.refl _, hwl, ⟨hm', rfl, hmk'⟩, hsl, fun k _ _ _ => LiveFrom.refl k x.gen.walk x.ws⟩ rfl (g14.trans h14) (g15.trans h15) hdf' Kept.intro ?_
    simp only [LSCells]
    rw [hreg, ht, ← h14, ← h15, ← e14, ← e15]
    simp only [StoreCells2, ILCells, hZE]
    xent
  ·
    have hb : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
    obtain ⟨-, i', hi', hci⟩ : s'.regs.rax.toBitVec = 0#64 ∧ ∃ i', Walk.Wn.IsPlace i' ∧ s'.regs.rcx.toBitVec = i'.off := by
      obtain ⟨r, hr, hr0, -⟩ | h := hor
      · rw [hr] at hb
        exact absurd (by rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq] at hb; exact hb) hr0
      · exact h
    refine exit_runs (fun m hm => Runs.mono (hmiss w i'.off hmk' ⟨i', hi', rfl⟩ _ m
      ⟨⟨il_frame hc (by show s'.regs.rsp.toBitVec + 8#64 = _; rw [← ht]; simp) (g13.trans h13) (g14.trans h14) (g15.trans h15) hdf' Kept.intro hal hlim1
        (il_args_withWk hm' hargs) hacc0 hstk hd64, hdi2, hsi, gbx.trans hbx, gbp.trans hbp, g12.trans h12⟩, hdx2.trans hK, hci, ?_, v, hv, hne1⟩ ?_) (fun _ h => Or.inl h))
    · show BitVec.setWidth 8 (BitVec.setWidth 64 (x.img.us.getD s'.regs.rdi.toBitVec.toNat 0#32)) = _
      rw [hdi2]; rfl
    · simp only [cuts, Mem0, LSCells, LS.ofArgs, GoArgs.withWk, StoreCells2]
      rw [hreg, ht, ← h14, ← h15, ← e14, ← e15]
      simp only [ILCells, hZE]
      xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go
