import ConLecheX86.F2.Prove.Walk.WnDBvar
import ConLecheX86.F2.Prove.Walk.WnDMiss
import ConLecheX86.F2.Prove.Walk.WnDAppFc
import ConLecheX86.F2.Prove.Walk.WnDAppFw
import ConLecheX86.F2.Prove.Walk.WnDAppAv
import ConLecheX86.F2.Prove.Walk.WnDAppA
import ConLecheX86.F2.Prove.Walk.WnDAppT
import ConLecheX86.F2.Prove.Walk.WnDBinTop
import ConLecheX86.F2.Prove.Walk.WnDBinT
import ConLecheX86.F2.Prove.Walk.WnDBinB
import ConLecheX86.F2.Prove.Walk.WnDBinTv
import ConLecheX86.F2.Prove.Walk.WnDBinBv
import ConLecheX86.F2.Prove.Walk.WnDLetE
import ConLecheX86.F2.Prove.Walk.WnDLetT
import ConLecheX86.F2.Prove.Walk.WnDLetV
import ConLecheX86.F2.Prove.Walk.WnDLetB
import ConLecheX86.F2.Prove.Walk.WnDProj
import ConLecheX86.F2.Prove.Walk.WnDOut
import ConLecheX86.F2.Prove.Walk.WnOver
import ConLecheX86.F2.Prove.Walk.WnWay
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.D
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NInvQ WkInv FitsQ keyN slotN wnWords wnSlots oWn IsPlace Says)
open ConLecheX86.F2.Prove.Walk.Wn.Look (LookRuns LookRunsAt door_runs_at)
open ConLecheX86.F2.Prove.Walk.GoM (any_absorb any_frame)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem ask_d {V : Tables2} {dm dd : Nat} (ask : LookRunsAt "wk_ask") {ko : Nat} (hko : XInfixAt ConLecheX86.F2.Prove.Walk.WkDeepCode.d1 ko) {x : GoMArgs V} {R : SepProp} {ra : Int64}
    {t : MachineData} (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (h24 : 24 ≤ dd)
    (hpl : IsPlace x.pl) (hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), IsPlace i → WkOK x.ws.nst.num w → WkInv x.r x.args x.vs.length x.q x.st x.ws.nst.num w → ∀ s', (cuts V dd (x.far w i) R ra t).pre .miss s' →
      (cuts V dd (x.far w i) R ra t).mem .miss s' s'.dmem → Runs (Kraken.Labels.label! "inst_rev_go_d__visit") s' (Post V dm dd x R ra t)) :
    ∀ s, (GoN.cuts V dd x R ra t).pre .miss s → (GoN.cuts V dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "inst_rev_go_d__ask") s (Post V dm dd x R ra t) := by
  intro s hpre hm
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hargs0 := hargs
  obtain ⟨hsa, hva, hwW, hrA, hwT, hwK⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, hr13, hfit, hsh⟩ := id hargs
  simp only [MachineData.noMem] at hdi32 hdec hsi1 hcut hrsp hsa hva hwT hwK
  have hc0 : StOK x t.regs.r14.toBitVec (St.init x) := StOK.init hargs hva
  obtain ⟨hno, hnum, hg1, hni, hold, hwi⟩ := id (hmi2 (hmi1 rfl))
  have hrs : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  refine door_runs_at (x := ⟨x.r, x.args, x.vs.length, x.q, x.st, t.regs.rdi.toBitVec.toNat, t.regs.rbp.toBitVec.toNat, x.ws.nst⟩)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 24) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
        (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.ws.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws.ws) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.ws.c48)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ MarkLaw x.mark x.lim x.ws) ∗ R)
    hko ask ⟨hno, by rw [hnum]; exact hg1, by rw [hnum]; exact hwi, hdi32, hsi1, by show s.regs.rdx.toBitVec = _; rw [hdx, hnum]⟩
    ⟨by show WrOK s.regs.r14.toBitVec 4096; rw [h14]; exact hsa.state, by show ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec; rw [h14]; exact hwK⟩ hdf ?_ ?_ ?_
  · rw [hrs]
    have k1 := StackOK.wr hstk hdd (j := 24) (n := 24) (by lia) (by lia)
    have k2 := StackOK.rd hstk hdd (j := 24) (n := 24) (by lia) (by lia)
    have e : t.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 = t.regs.rsp.toBitVec - BitVec.ofNat 64 24 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨by rw [e]; exact k2, by rw [e]; exact k1⟩
  · rw [hrs, h14]
    refine Satisfies.mono (Entails.of_eq ?_) hm
    simp only [GoN.cuts, cellsAt, St.init, WalkCellsM, WalkCells, OldPart]
    rw [memRegion_split_top (n := 24) (by lia) hdd]
    generalize NumCells t.regs.r14.toBitVec x.ws.nst = N0
    ac_rfl
  · intro j hj s' v ho hsp' hsv' hdf' hdi' hdx' hm'
    have hrs' : s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp', hsp]
    have hsaved' : Kraken.X64.SysV.SavedRegs t s' := by
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv'
      exact ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
    rw [hrs, h14] at hm'
    have hrd : RdOK s'.regs.rsp.toBitVec 8 := by
      have := StackOK.rd hstk hdd (j := 0) (n := 8) (by lia) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s'.regs.rsp.toBitVec by rw [hrs']; exact BitVec.sub_zero _] at this
    have hfar : (cellsAt (x.far v (.own 0)) t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init (x.far v (.own 0)))) = cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨x.st, x.img, x.vi, x.gen, { x.ws with nst := { x.ws.nst with wk := v } }⟩ := rfl
    have hm2 : s'.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨x.st, x.img, x.vi, x.gen, { x.ws with nst := { x.ws.nst with wk := v } }⟩ ∗ R) := by
      refine Satisfies.mono (Entails.of_eq ?_) hm'
      simp only [cellsAt, WalkCellsM, WalkCells, OldPart]
      rw [memRegion_split_top (n := 24) (d := dd) (by lia) hdd]
      rw [markLaw_wk ho.mark]
      generalize NumCells t.regs.r14.toBitVec { x.ws.nst with wk := v } = N0
      ac_rfl
    rw [← hrs'] at hm2
    refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj hm2 ?_
    xstep 1
    xstep 1
    ·
      have h0 : s'.regs.rax.toBitVec = 0#64 := by
        by_cases hz : s'.regs.rax.toBitVec = 0#64
        · exact hz
        · obtain ⟨r, hr, -⟩ := ho.hit hz
          have hb : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
          rw [hr] at hb ⊢
          rw [show r = 0#32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; rfl
      refine exit_runs (fun m hm3 => ?_)
      obtain ⟨i, hi, hci⟩ : ∃ i : Wn.Place, IsPlace i ∧ s'.regs.rcx.toBitVec = i.off := by
        obtain h | ⟨p, hp, h⟩ := ho.place h0
        · exact ⟨x.pl, hpl, by rw [show s'.regs.rcx = s.regs.rcx from h]; exact hcx⟩
        · exact ⟨.far p, hp, h⟩
      exact hmiss v i hi ho.ok ho.inv _ ⟨⟨hsp'.trans hsp, hsaved', hdf', Kept.intro, hdi'.trans hdi, hsv'.2.1.trans hbp, (congrArg UInt64.toBitVec hdx').trans hdx, hci⟩, hg⟩ (by rw [hrs'] at hm3; exact hm3)
    ·
      have hz : s'.regs.rax.toBitVec ≠ 0#64 := by
        intro hz
        have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
        rw [hz] at hb
        exact absurd hb (by decide)
      obtain ⟨r, hr, hs⟩ := ho.hit hz
      xstep 1
      refine exit_runs (fun m hm3 => Runs.done ?_)
      refine go_ret (v := ra.toBitVec) hdd ⟨x.st, x.img, x.vi, x.gen, { x.ws with nst := { x.ws.nst with wk := v } }⟩ ?_ hdf' hsaved' Kept.intro ?_ ?_ ?_
      · show s'.regs.rsp.toBitVec + 8#64 = _
        rw [hrs']
      · have h := hs.stable hdec hfit.1.mine
        show Run x t s'.regs.rax.toBitVec.toNat x.st
        show instRevGoF2 _ _ _ _ _ _ _ = _
        rw [hr, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := r.isLt; lia)]
        exact (run_whole (args_size x ▸ Nat.le_refl _) hkn hok.wf hAD hdec hfit).trans h
      · exact ⟨hc0.ok, hc0.vok, hc0.vacc, hc0.grow, hc0.wlen, ⟨⟨hno.num, hno.old, hno.len, hno.fresh, ho.ok⟩, hnum, hg1, hni, hold, by rw [← hnum]; exact ho.inv⟩, hc0.stamps, hc0.ext, hc0.args⟩
      · rw [hrs'] at hm3; exact hm3

theorem goD_regions {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm) (old : Older V dm) (look : LookRuns) (ih : GoBelow V dm dd) {k kp : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WkDeepCode.code_inst_rev_go_d k) (hkp : XInfixAt ConLecheX86.F2.Prove.Walk.WkDeepCode.code_wk_point kp)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hpl : IsPlace x.pl) (c : Cut V) (hne : c ≠ .entry) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) c :=
  match c with
    | .entry => absurd rfl hne
    | .bvar => r_bvar hk x R ra t hargs hacc hstk hdd hal
    | .miss => r_miss hk ih x R ra t hargs hacc hstk hdd hal
    | .appFc f a => r_appFc hk ih x R ra t hargs hacc hstk hdd hal f a
    | .appFw f a c f' => r_appFw hk ih x R ra t hargs hacc hstk hdd hal f a c f'
    | .appAv a c f' => r_appAv hk x R ra t hargs hacc hstk hdd hal a c f'
    | .appA c f' a' => r_appA hk cal x R ra t hargs hacc hstk hdd hal hpl look hkp c f' a'
    | .appT c f' a' => r_appT hk cal x R ra t hargs hacc hstk hdd hal c f' a'
    | .bin lam ty b => r_bin hk ih x R ra t hargs hacc hstk hdd hal lam ty b
    | .binT lam ty b c ty' => r_binT hk ih old x R ra t hargs hacc hstk hdd hal lam ty b c ty'
    | .binB lam c ty' b' => r_binB hk cal x R ra t hargs hacc hstk hdd hal lam c ty' b'
    | .binTv lam ty b => r_binTv hk x R ra t hargs hacc hstk hdd hal lam ty b
    | .binBv lam b c ty' => r_binBv hk x R ra t hargs hacc hstk hdd hal lam b c ty'
    | .letE ty v b => r_letE hk ih x R ra t hargs hacc hstk hdd hal ty v b
    | .letT ty v b c ty' => r_letT hk ih x R ra t hargs hacc hstk hdd hal ty v b c ty'
    | .letV b c ty' v' => r_letV hk ih old x R ra t hargs hacc hstk hdd hal b c ty' v'
    | .letB c ty' v' b' => r_letB hk cal x R ra t hargs hacc hstk hdd hal c ty' v' b'
    | .proj sn i e => r_proj hk cal ih x R ra t hargs hacc hstk hdd hal sn i e
    | .out c r => r_out hk x R ra t hargs hacc hstk hdd hal hpl look hkp c r
    | .out3 c r => r_out3 hk x R ra t hargs hacc hstk hdd hal c r

theorem post_far {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {w : WkSt} {i : Wn.Place} {R : SepProp} {ra : Int64} {t : MachineData} {s : MachineState} (h : Post V dm dd (x.far w i) R ra t s) :
    Post V dm dd x R ra t s :=
  h.imp (fun h => h) fun ⟨h1, h2, h3, h4, c, hc, hl, hm⟩ => ⟨h1, h2, h3, h4, c, ⟨hc.ok, hc.vok, hc.vacc, hc.grow, hc.wlen, hc.memo, hc.stamps, hc.ext, hc.args⟩, hl, hm⟩

set_option maxHeartbeats 4000000 in
theorem goD_deep {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm) (old : Older V dm) (look : LookRuns) (ask : LookRunsAt "wk_ask") (h24 : 24 ≤ dm) (ih : GoBelow V dm dd) {k kp : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WkDeepCode.code_inst_rev_go_d k) (hkp : XInfixAt ConLecheX86.F2.Prove.Walk.WkDeepCode.code_wk_point kp) : DeepOK V dm dd := by
  intro x R ra t hargs hacc hstk hdd hrm hal hpl s hpre hm
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨ko, hko⟩ : ∃ ko, XInfixAt WkDeepCode.d1 ko := by
    have h1 : XInfixAt (WkDeepCode.code_inst_rev_go_d.drop WkDeepCode.d0.length) (k + WkDeepCode.d0.length) :=
      infix_append_right (a := WkDeepCode.code_inst_rev_go_d.take WkDeepCode.d0.length) (by rw [List.take_append_drop]; exact hk)
    exact ⟨_, infix_append_left (b := (WkDeepCode.code_inst_rev_go_d.drop WkDeepCode.d0.length).drop WkDeepCode.d1.length) (show XInfixAt (WkDeepCode.d1 ++ _) _ from h1)⟩
  obtain ⟨hsa, -⟩ := id hacc
  simp only [MachineData.noMem] at hsa
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, hr13, hfit, hsh⟩ := id hargs
  obtain ⟨hno, hnum, hg1, hni, hold, hwi⟩ := id (hmi2 (hmi1 rfl))
  have hask : ∀ (w : WkSt), WkOK x.ws.nst.num w → Wn.WkInv x.r x.args x.vs.length x.q x.st x.ws.nst.num w →
      x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → ∀ s', (GoN.cuts V dd (x.far w x.pl) R ra t).pre .miss s' → (GoN.cuts V dd (x.far w x.pl) R ra t).mem .miss s' s'.dmem →
      Runs (Kraken.Labels.label! "inst_rev_go_d__ask") s' (Post V dm dd x R ra t) := by
    intro w h1 h2 hg s' hp' hm'
    refine Runs.mono (ask_d ask hko (x := x.far w x.pl) (args_far hargs h1 h2 x.pl) hacc hstk hdd (by have := hrm.1; lia) hpl hg (fun w' i hi g1 g2 s2 hp2 hm2 => ?_) s' hp' hm') fun _ h => post_far h
    refine Runs.mono (runs_below (cuts V dd ((x.far w x.pl).far w' i) R ra t) (N := 30) (fun j s3 hp3 hlt m hm3 =>
      goD_regions cal old look ih hk hkp ((x.far w x.pl).far w' i) R ra t (args_far (args_far hargs h1 h2 x.pl) g1 g2 i) hacc hstk hdd hal hi j (by rintro rfl; exact Nat.lt_irrefl _ hlt) s3 hp3 m hm3)
      (i := .miss) rfl hp2 (by show 29 < 30; decide) hm2) fun _ h => post_far h
  have hm0 : Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R)) s.dmem := hm
  simp only [cellsAt, St.init, WalkCellsM, WalkCells, StateCells, OldPart, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints] at hm0
  rw [← h14, ← h15, ← hsp] at hm0
  have hkh : XInfixAt WkDeepCode.d0 k := infix_append_left (b := WkDeepCode.code_inst_rev_go_d.drop WkDeepCode.d0.length) (show XInfixAt (WkDeepCode.d0 ++ _) k from hk)
  refine region_enter (s := s) (m := s.dmem) (M := Satisfies _) hkh (label_addr (j := 0) hkh rfl) hm0 ?_
  have hfall : Kraken.Labels.label! "inst_rev_go_d__ask" = Host.addrOf (k + WkDeepCode.d0.length) :=
    label_addr (j := 0) (infix_append_right (a := WkDeepCode.code_inst_rev_go_d.take WkDeepCode.d0.length) (by rw [List.take_append_drop]; exact hk)) rfl
  rw [← hfall]
  unfold WkDeepCode.d0
  xstep 3
  ·
    refine exit_runs (fun m hm => Runs.done ?_)
    exact go_exh h14 h15 hdf Kept.intro (any_absorb (any_absorb (any_frame hm)))
  have hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    have hlt : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt; rw [← hsp]; exact hlt
  xstep 3
  ·
    refine exit_runs (fun m hm => hask x.ws.nst.wk hno.wk (hnum ▸ hwi) hg _ ⟨hsp, hsaved, hdf, Kept.intro, hdi, hsi, hdx, hcx⟩ ?_)
    rw [h14, h15, hsp] at hm
    simp only [GoN.cuts, GoMArgs.far, cellsAt, St.init, WalkCellsM, WalkCells, StateCells, OldPart, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
    xsep hm
  ·
    xstep 2
    refine wpS_nil fun m hm => ?_
    refine hask { x.ws.nst.wk with tree := Wn.numW x.ws.nst.num, ser := x.ws.nst.wk.ser + 1#32 }
      (hno.wk.hint _ _ _ hno.wk.nlen _ _ _ _) (hnum ▸ hwi) hg _ ⟨hsp, hsaved, hdf, Kept.intro, hdi, hsi, hdx, hcx⟩ ?_
    rw [h14, h15, hsp] at hm
    show Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ (StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
        OldPart t.regs.r14.toBitVec x.wbase { x.ws with nst := { x.ws.nst with wk := { x.ws.nst.wk with tree := Wn.numW x.ws.nst.num, ser := x.ws.nst.wk.ser + 1#32 } } } ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ MarkLaw x.mark x.lim x.ws)) ∗ R)) _
    simp only [StateCells, OldPart, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.D
