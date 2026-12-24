import ConLecheX86.F2.Prove.Walk.WkFront
import ConLecheX86.F2.Prove.Walk.WnBCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept.WkTab (WkSt WkOK)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open ConLecheX86.F2.Prove.Walk.Wn (IsPlace WkInv NumCells  keyN)
open ConLecheX86.F2.Prove.Walk.Wn.Look (LookRuns door_runs front_runs StoreRest storeCells2_top)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

def GoMArgs.far {V : Tables2} (x : GoMArgs V) (w : WkSt) (i : Wn.Place) : GoMArgs V := { x with ws := { x.ws with nst := { x.ws.nst with wk := w } }, pl := i }

theorem args_far [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} (h : (goMC V dm true dd).args x t) {w : WkSt} (h1 : WkOK x.ws.nst.num w)
    (h2 : WkInv x.r x.args x.vs.length x.q x.st x.ws.nst.num w) (i : Wn.Place) : (goMC V dm true dd).args (x.far w i) t := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, fun h => ?_, a16⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := a15 h
  exact ⟨⟨k1.num, k1.old, k1.len, k1.fresh, h1⟩, k2, k3, k4, k5, k2 ▸ h2⟩

theorem post_far [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {w : WkSt} {i : Wn.Place} {R : SepProp} {ra : Int64} {t : MachineData} {s : MachineState}
    (h : Post V dm dd (x.far w i) R ra t s) : Post V dm dd x R ra t s := by
  rcases h with h | ⟨h1, h2, h3, h4, c, hc, hl, hm⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, h4, c, ⟨hc.ok, hc.vok, hc.vacc, hc.grow, hc.wlen, hc.memo, hc.stamps, hc.ext, hc.args⟩, hl, hm⟩

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem look_n {V : Tables2} {dm dd : Nat} (look : LookRuns) {ko : Nat} (hko : XInfixAt (ConLecheX86.F2.Prove.Walk.WkCode.on2 ++ ConLecheX86.F2.Prove.Walk.WkCode.on3) ko) {x : GoMArgs V} {R : SepProp} {ra : Int64}
    {t : MachineData} (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (h24 : 24 ≤ dd)
    (hpl : IsPlace x.pl)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), IsPlace i → WkOK x.ws.nst.num w → WkInv x.r x.args x.vs.length x.q x.st x.ws.nst.num w → ∀ s', (cuts V dd (x.far w i) R ra t).pre .miss s' →
      (cuts V dd (x.far w i) R ra t).mem .miss s' s'.dmem → Runs (Kraken.Labels.label! "inst_rev_go_n__miss") s' (Post V dm dd x R ra t)) :
    ∀ s, (cuts V dd x R ra t).pre .miss s → (cuts V dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "wk_over_n__look") s (Post V dm dd x R ra t) := by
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
  refine door_runs (x := ⟨x.r, x.args, x.vs.length, x.q, x.st, t.regs.rdi.toBitVec.toNat, t.regs.rbp.toBitVec.toNat, x.ws.nst⟩)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 24) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
        (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.ws.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws.ws) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.ws.c48)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ MarkLaw x.mark x.lim x.ws) ∗ R)
    hko look ⟨hno, by rw [hnum]; exact hg1, by rw [hnum]; exact hwi, hdi32, hsi1, by show s.regs.rdx.toBitVec = _; rw [hdx, hnum]⟩
    ⟨by show WrOK s.regs.r14.toBitVec 4096; rw [h14]; exact hsa.state, by show ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec; rw [h14]; exact hwK⟩ hdf ?_ ?_ ?_
  · rw [hrs]
    have k1 := StackOK.wr hstk hdd (j := 24) (n := 24) (by lia) (by lia)
    have k2 := StackOK.rd hstk hdd (j := 24) (n := 24) (by lia) (by lia)
    have e : t.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 = t.regs.rsp.toBitVec - BitVec.ofNat 64 24 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨by rw [e]; exact k2, by rw [e]; exact k1⟩
  · rw [hrs, h14]
    refine Satisfies.mono (Entails.of_eq ?_) hm
    simp only [cuts, cellsAt, St.init, WalkCellsM, WalkCells, OldPart]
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
      have g14 : s'.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg UInt64.toBitVec hsaved'.2.2.2.2.1
      have hwS : WrOK s'.regs.r14.toBitVec 4096 := by rw [g14]; exact hsa.state
      have hkn : XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.on3 (ko + ConLecheX86.F2.Prove.Walk.WkCode.on2.length) := XInfixAt.append_right hko
      obtain ⟨T, hT⟩ : ∃ T : BitVec 64, T = BitVec.ofNat 64 x.img.top := ⟨_, rfl⟩
      simp only [cellsAt, St.init, WalkCellsM, WalkCells, StateCells, OldPart, StoreCells2, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints] at hm3
      rw [← g14, ← hT] at hm3
      refine region_enter (M := Satisfies _) hkn (label_addr (j := 0) hkn rfl) hm3 ?_
      unfold ConLecheX86.F2.Prove.Walk.WkCode.on3
      refine wpS_label ?_
      xstep 5
      ·
        refine exit_runs (fun m hm => Runs.done ?_)
        obtain ⟨q, hq⟩ : ∃ q : UInt64, q = { toBitVec := T >>> 4 + 4194303#64 } := ⟨_, rfl⟩
        rw [← hq]
        refine go_back (c := ⟨x.st, x.img, x.vi, x.gen, { x.ws with nst := { x.ws.nst with wk := v } }⟩) rfl (hsaved'.2.2.2.2.1) (hsaved'.2.2.2.2.2) hdf'
          ⟨hc0.ok, hc0.vok, hc0.vacc, hc0.grow, hc0.wlen, ⟨⟨hno.num, hno.old, hno.len, hno.fresh, ho.ok⟩, hnum, hg1, hni, hold, by rw [← hnum]; exact ho.inv⟩, hc0.stamps, hc0.ext, hc0.args⟩
          (.refl hok.wf) ?_
        simp only [cellsAt, WalkCellsM, WalkCells, StateCells, OldPart, StoreCells2, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
        rw [← hrs', ← g14, ← hT]
        xsep hm
      xstep 1
      refine exit_runs (fun m hm3 => ?_)
      obtain ⟨q, hq⟩ : ∃ q : UInt64, q = { toBitVec := T >>> 4 + 4194303#64 } := ⟨_, rfl⟩
      rw [← hq]
      obtain ⟨i, hi, hci⟩ : ∃ i : Wn.Place, IsPlace i ∧ s'.regs.rcx.toBitVec = i.off := by
        obtain h | ⟨p, hp, h⟩ := ho.place h0
        · exact ⟨x.pl, hpl, by rw [show s'.regs.rcx = s.regs.rcx from h]; exact hcx⟩
        · exact ⟨.far p, hp, h⟩
      exact hmiss v i hi ho.ok ho.inv _ ⟨hsp'.trans hsp, hsaved', hdf', Kept.intro, hdi'.trans hdi, hsv'.2.1.trans hbp, (congrArg UInt64.toBitVec hdx').trans hdx, hci⟩ (by
        simp only [cuts, GoMArgs.far, cellsAt, St.init, WalkCellsM, WalkCells, StateCells, OldPart, StoreCells2, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
        rw [← hrs', ← g14, ← hT]
        xsep hm3)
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

theorem over_n {V : Tables2} {dm dd : Nat} (look : LookRuns) {ko : Nat} (hko : XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.code_wk_over_n ko) {x : GoMArgs V} {R : SepProp} {ra : Int64}
    {t : MachineData} (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (h24 : 24 ≤ dd)
    (hpl : IsPlace x.pl)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), IsPlace i → WkOK x.ws.nst.num w → WkInv x.r x.args x.vs.length x.q x.st x.ws.nst.num w → ∀ s', (cuts V dd (x.far w i) R ra t).pre .miss s' →
      (cuts V dd (x.far w i) R ra t).mem .miss s' s'.dmem → Runs (Kraken.Labels.label! "inst_rev_go_n__miss") s' (Post V dm dd x R ra t)) :
    ∀ s, (cuts V dd x R ra t).pre .miss s → (cuts V dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "wk_over_n") s (Post V dm dd x R ra t) := by
  intro s hpre hm
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩ := id hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, -⟩ := id hacc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hmi1, hmi2, -⟩ := id hargs
  obtain ⟨hno, hnum, -, -, -, hwi⟩ := hmi2 (hmi1 rfl)
  have e : ∀ w : WkSt, w.mark = x.ws.nst.wk.mark → (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨x.st, x.img, x.vi, x.gen, { x.ws with nst := { x.ws.nst with wk := w } }⟩ ∗ R) =
      ((t.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ (NumCells t.regs.r14.toBitVec { x.ws.nst with wk := w } ∗
        ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ StoreRest t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
          V.cells t.regs.r14.toBitVec x.vi ∗ StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
          (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.ws.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws.ws) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.ws.c48)) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ MarkLaw x.mark x.lim x.ws ∗ R)) := fun w hw => by
    simp only [cellsAt, WalkCellsM, WalkCells, OldPart]
    rw [markLaw_wk hw, storeCells2_top]
    generalize NumCells t.regs.r14.toBitVec { x.ws.nst with wk := w } = N0
    ac_rfl
  have hpre' : ∀ s' w, Wn.Look.Same s s' → (cuts V dd (x.far w x.pl) R ra t).pre .miss s' := fun s' w h => by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.saved
    exact ⟨h.rsp.trans hsp, ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩, h.df.trans hdf, Kept.intro, h.rdi.trans hdi, g2.trans hbp,
      (congrArg UInt64.toBitVec h.rdx).trans hdx, (congrArg UInt64.toBitVec h.rcx).trans hcx⟩
  have h14' : s.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg UInt64.toBitVec h14
  refine front_runs (c := x.ws.nst) (XInfixAt.append_left hko) (by rw [h14']; exact hsa.state) (by rw [h14']; exact Satisfies.mono (Entails.of_eq (e x.ws.nst.wk rfl)) hm)
    (fun s' h hm2 => ?_) (fun ac s' h hm2 => ?_)
  · rw [h14'] at hm2
    exact look_n look (XInfixAt.append_right hko) hargs hacc hstk hdd h24 hpl hmiss s' (hpre' s' x.ws.nst.wk h) (Satisfies.mono (Entails.of_eq (e x.ws.nst.wk rfl).symm) hm2)
  · rw [h14'] at hm2
    refine hmiss { x.ws.nst.wk with acct := ac } x.pl hpl (hno.wk.hint _ _ _ hno.wk.nlen _ ac _ _) (WkInv.hint (by rw [hnum]; exact hwi) _ _ _ _ _ ac _ _) s' (hpre' s' _ h) ?_
    exact Satisfies.mono (Entails.of_eq (e { x.ws.nst.wk with acct := ac } rfl).symm) hm2

set_option maxHeartbeats 4000000 in
theorem look_b {V : Tables2} {dm dd : Nat} (look : LookRuns) {ko : Nat} (hko : XInfixAt (ConLecheX86.F2.Prove.Walk.WkCode.ob2 ++ ConLecheX86.F2.Prove.Walk.WkCode.ob3) ko) {x : GoMArgs V} {R : SepProp} {ra : Int64}
    {t : MachineData} (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (h24 : 24 ≤ dd)
    (hpl : IsPlace x.pl)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), IsPlace i → WkOK x.ws.nst.num w → WkInv x.r x.args x.vs.length x.q x.st x.ws.nst.num w → ∀ s', (B.cuts V dd (x.far w i) R ra t).pre .miss s' →
      (B.cuts V dd (x.far w i) R ra t).mem .miss s' s'.dmem → Runs (Kraken.Labels.label! "inst_rev_go_b__miss") s' (Post V dm dd x R ra t)) :
    ∀ s, (B.cuts V dd x R ra t).pre .miss s → (B.cuts V dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "wk_over_b__look") s (Post V dm dd x R ra t) := by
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
  refine door_runs (x := ⟨x.r, x.args, x.vs.length, x.q, x.st, t.regs.rdi.toBitVec.toNat, t.regs.rbp.toBitVec.toNat, x.ws.nst⟩)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 24) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
        (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.ws.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws.ws) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.ws.c48)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ MarkLaw x.mark x.lim x.ws) ∗ R)
    hko look ⟨hno, by rw [hnum]; exact hg1, by rw [hnum]; exact hwi, hdi32, hsi1, by show s.regs.rdx.toBitVec = _; rw [hdx, hnum]⟩
    ⟨by show WrOK s.regs.r14.toBitVec 4096; rw [h14]; exact hsa.state, by show ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec; rw [h14]; exact hwK⟩ hdf ?_ ?_ ?_
  · rw [hrs]
    have k1 := StackOK.wr hstk hdd (j := 24) (n := 24) (by lia) (by lia)
    have k2 := StackOK.rd hstk hdd (j := 24) (n := 24) (by lia) (by lia)
    have e : t.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 = t.regs.rsp.toBitVec - BitVec.ofNat 64 24 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨by rw [e]; exact k2, by rw [e]; exact k1⟩
  · rw [hrs, h14]
    refine Satisfies.mono (Entails.of_eq ?_) hm
    simp only [B.cuts, cellsAt, St.init, WalkCellsM, WalkCells, OldPart]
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
      have g14 : s'.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg UInt64.toBitVec hsaved'.2.2.2.2.1
      have hwS : WrOK s'.regs.r14.toBitVec 4096 := by rw [g14]; exact hsa.state
      have hkn : XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.ob3 (ko + ConLecheX86.F2.Prove.Walk.WkCode.ob2.length) := XInfixAt.append_right hko
      obtain ⟨T, hT⟩ : ∃ T : BitVec 64, T = BitVec.ofNat 64 x.img.top := ⟨_, rfl⟩
      simp only [cellsAt, St.init, WalkCellsM, WalkCells, StateCells, OldPart, StoreCells2, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints] at hm3
      rw [← g14, ← hT] at hm3
      refine region_enter (M := Satisfies _) hkn (label_addr (j := 0) hkn rfl) hm3 ?_
      unfold ConLecheX86.F2.Prove.Walk.WkCode.ob3
      refine wpS_label ?_
      xstep 5
      ·
        refine exit_runs (fun m hm => Runs.done ?_)
        obtain ⟨q, hq⟩ : ∃ q : UInt64, q = { toBitVec := T >>> 4 + 4194303#64 } := ⟨_, rfl⟩
        rw [← hq]
        refine go_back (c := ⟨x.st, x.img, x.vi, x.gen, { x.ws with nst := { x.ws.nst with wk := v } }⟩) rfl (hsaved'.2.2.2.2.1) (hsaved'.2.2.2.2.2) hdf'
          ⟨hc0.ok, hc0.vok, hc0.vacc, hc0.grow, hc0.wlen, ⟨⟨hno.num, hno.old, hno.len, hno.fresh, ho.ok⟩, hnum, hg1, hni, hold, by rw [← hnum]; exact ho.inv⟩, hc0.stamps, hc0.ext, hc0.args⟩
          (.refl hok.wf) ?_
        simp only [cellsAt, WalkCellsM, WalkCells, StateCells, OldPart, StoreCells2, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
        rw [← hrs', ← g14, ← hT]
        xsep hm
      xstep 1
      refine exit_runs (fun m hm3 => ?_)
      obtain ⟨q, hq⟩ : ∃ q : UInt64, q = { toBitVec := T >>> 4 + 4194303#64 } := ⟨_, rfl⟩
      rw [← hq]
      obtain ⟨i, hi, hci⟩ : ∃ i : Wn.Place, IsPlace i ∧ s'.regs.rcx.toBitVec = i.off := by
        obtain h | ⟨p, hp, h⟩ := ho.place h0
        · exact ⟨x.pl, hpl, by rw [show s'.regs.rcx = s.regs.rcx from h]; exact hcx⟩
        · exact ⟨.far p, hp, h⟩
      exact hmiss v i hi ho.ok ho.inv _ ⟨hsp'.trans hsp, hsaved', hdf', Kept.intro, hdi'.trans hdi, hsv'.2.1.trans hbp, (congrArg UInt64.toBitVec hdx').trans hdx, hci⟩ (by
        simp only [B.cuts, GoMArgs.far, cellsAt, St.init, WalkCellsM, WalkCells, StateCells, OldPart, StoreCells2, NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
        rw [← hrs', ← g14, ← hT]
        xsep hm3)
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

theorem over_b {V : Tables2} {dm dd : Nat} (look : LookRuns) {ko : Nat} (hko : XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.code_wk_over_b ko) {x : GoMArgs V} {R : SepProp} {ra : Int64}
    {t : MachineData} (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (h24 : 24 ≤ dd)
    (hpl : IsPlace x.pl)
    (hmiss : ∀ (w : WkSt) (i : Wn.Place), IsPlace i → WkOK x.ws.nst.num w → WkInv x.r x.args x.vs.length x.q x.st x.ws.nst.num w → ∀ s', (B.cuts V dd (x.far w i) R ra t).pre .miss s' →
      (B.cuts V dd (x.far w i) R ra t).mem .miss s' s'.dmem → Runs (Kraken.Labels.label! "inst_rev_go_b__miss") s' (Post V dm dd x R ra t)) :
    ∀ s, (B.cuts V dd x R ra t).pre .miss s → (B.cuts V dd x R ra t).mem .miss s s.dmem → Runs (Kraken.Labels.label! "wk_over_b") s (Post V dm dd x R ra t) := by
  intro s hpre hm
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩ := id hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, -⟩ := id hacc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hmi1, hmi2, -⟩ := id hargs
  obtain ⟨hno, hnum, -, -, -, hwi⟩ := hmi2 (hmi1 rfl)
  have e : ∀ w : WkSt, w.mark = x.ws.nst.wk.mark → (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨x.st, x.img, x.vi, x.gen, { x.ws with nst := { x.ws.nst with wk := w } }⟩ ∗ R) =
      ((t.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ (NumCells t.regs.r14.toBitVec { x.ws.nst with wk := w } ∗
        ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ StoreRest t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
          V.cells t.regs.r14.toBitVec x.vi ∗ StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
          (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.ws.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws.ws) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.ws.c48)) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ MarkLaw x.mark x.lim x.ws ∗ R)) := fun w hw => by
    simp only [cellsAt, WalkCellsM, WalkCells, OldPart]
    rw [markLaw_wk hw, storeCells2_top]
    generalize NumCells t.regs.r14.toBitVec { x.ws.nst with wk := w } = N0
    ac_rfl
  have hpre' : ∀ s' w, Wn.Look.Same s s' → (B.cuts V dd (x.far w x.pl) R ra t).pre .miss s' := fun s' w h => by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.saved
    exact ⟨h.rsp.trans hsp, ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩, h.df.trans hdf, Kept.intro, h.rdi.trans hdi, g2.trans hbp,
      (congrArg UInt64.toBitVec h.rdx).trans hdx, (congrArg UInt64.toBitVec h.rcx).trans hcx⟩
  have h14' : s.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg UInt64.toBitVec h14
  refine front_runs (c := x.ws.nst) (XInfixAt.append_left hko) (by rw [h14']; exact hsa.state) (by rw [h14']; exact Satisfies.mono (Entails.of_eq (e x.ws.nst.wk rfl)) hm)
    (fun s' h hm2 => ?_) (fun ac s' h hm2 => ?_)
  · rw [h14'] at hm2
    exact look_b look (XInfixAt.append_right hko) hargs hacc hstk hdd h24 hpl hmiss s' (hpre' s' x.ws.nst.wk h) (Satisfies.mono (Entails.of_eq (e x.ws.nst.wk rfl).symm) hm2)
  · rw [h14'] at hm2
    refine hmiss { x.ws.nst.wk with acct := ac } x.pl hpl (hno.wk.hint _ _ _ hno.wk.nlen _ ac _ _) (WkInv.hint (by rw [hnum]; exact hwi) _ _ _ _ _ ac _ _) s' (hpre' s' _ h) ?_
    exact Satisfies.mono (Entails.of_eq (e { x.ws.nst.wk with acct := ac } rfl).symm) hm2

end ConLecheX86.F2.Prove.Walk.GoN
