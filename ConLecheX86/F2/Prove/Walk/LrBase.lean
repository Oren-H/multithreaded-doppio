import ConLecheX86.F2.Prove.Walk.LrCuts
import ConLecheX86.F2.Prove.Walk.LrLeft
import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.Prove.F5c.ILPTop

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c.ILPTop (wpS_open1 wpS_pure1)
open ConLecheX86.F2.Prove.Walk.GoM (stack_kid any_absorb args_size)
open ConLecheX86.F2.Prove.Walk.Wn (Bnd keyN)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW wpS_callW)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

theorem argsL (x : LrArgs V Λ) : x.args.size = x.vs.length := by
  simp [GoN.GoMArgs.args]

/-- The entry's stage. -/
theorem LOK.init {x : LrArgs V Λ} {t : MachineData} {B S : BitVec 64} (h : LPre x t) (hva : V.acc S x.vi)
    (hla : Λ.acc B S x.li) : LOK x B S (LSt.init x) :=
  ⟨h.ok, h.vok, hva, Grow2.refl _, h.wlen, h.memo, h.stamps, Ext.refl _, h.args, h.lok, hla⟩

/-- A stage after a maker: the store and its image change, the tables' image may change. -/
theorem LOK.step {x : LrArgs V Λ} {B S : BitVec 64} {c : LSt V Λ} (hc : LOK x B S c) {st' : Store} {img' : StoreImg2}
    {vi' : V.Img} (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi') (hva : V.acc S vi') (hg : Grow2 c.img img')
    (hx : Ext c.st st') : LOK x B S { c with st := st', img := img', vi := vi' } :=
  ⟨hok, hvok, hva, ConLecheX86.F2.Prove.Walk.GoM.grow_trans hc.grow hg, hc.wlen,
    GoN.memoInv_ext (argsL x ▸ Nat.le_refl _) hc.memo hc.ok.wf2 hc.args hok.wf2 hx, hc.stamps, Ext.trans hc.ext hx,
    ArgsDec.ext hc.args hx, Λ.grow hc.lok hc.ok hok hx hg, hc.lacc⟩

/-- A child asked before still stands at a later stage. -/
theorem Asked.later {x : LrArgs V Λ} {c : Handle} {d : Nat} {st st1 st2 st3 : Store} {r : Handle}
    (h : Asked x c d st st1 st2 r) (hg : ConLecheX86.Hand.Lx.Grown st2 st3) : Asked x c d st st1 st3 r :=
  ⟨h.1, h.2.1.grow hg, ConLecheX86.Link.isSome_decodeE_ext hg.2.2 h.2.2⟩

/-- A child that is its own answer: no level names, closed at its depth. -/
theorem Ans.self {x : LrArgs V Λ} {B S : BitVec 64} {κ : Kd} {c : LSt V Λ} (hc : LOK x B S c)
    (hd : c.st.decodeE κ.c = some κ.E) (hl : c.st.hasLP κ.c = false) (hcut : lbrCut c.st κ.c κ.d = true) :
    Ans x B S κ c.st c κ.c := by
  have hr : ∀ st : Store, lbrCut st κ.c κ.d = true → revEnter x.args x.vs.length x.k κ.c κ.d st = some (κ.c, st) := by
    intro st h
    unfold revEnter
    rw [enter_cut h]
  refine ⟨hc.ok.wf2, ?_, ?_, by rw [hd]; rfl, Ext.refl _, hc⟩
  · show kid _ _ _ _ _ _ _ _ = _
    rw [kid_free hl]; exact hr _ hcut
  · exact kid_fix_free hd hl fun t ht => hr t (by rw [lbrCut_ext ht.2.2 hd]; exact hcut)

/-- The answer of the substitution walk on a child without level names, from its run. -/
theorem Ans.rev {x : LrArgs V Λ} {B S : BitVec 64} {κ : Kd} {c c' : LSt V Λ} {r : Handle} (hkn : x.k ≤ x.vs.length)
    (hc : LOK x B S c) (hc' : LOK x B S c') (hd : c.st.decodeE κ.c = some κ.E) (hl : c.st.hasLP κ.c = false)
    (hrun : instRevEnterF2 memoNever x.args x.vs.length x.k κ.c κ.d { st := c.st } = some (r, { st := c'.st })) :
    Ans x B S κ c.st c' r := by
  have hn : x.vs.length ≤ x.args.size := argsL x ▸ Nat.le_refl _
  have hr : revEnter x.args x.vs.length x.k κ.c κ.d c.st = some (r, c'.st) := by unfold revEnter; rw [hrun]
  obtain ⟨-, hx, -, hdec⟩ := enter_specE hn hkn hc.ok.wf hc.args hd hrun
  obtain ⟨E', hE'⟩ := hdec
  have hf := revEnter_fix hn hkn hc.ok.wf hc.args hd hr
  refine ⟨hc.ok.wf2, ?_, ?_, by rw [hE']; rfl, hx, hc'⟩
  · show kid _ _ _ _ _ _ _ _ = _
    rw [kid_free hl]; exact hr
  · refine kid_fix_free (decodeE_ext hx hd) ?_ hf
    rw [← hl]; exact ConLecheX86.Hand.Lx.hasLP_ext_dec hx (by rw [hd]; rfl)

/-- The entries of the substitution are cut at every later stage. -/
theorem closed_later {x : LrArgs V Λ} {t : MachineData} (h : LPre x t) {st : Store} (hx : Ext x.st st) (j : Nat) (w : Handle)
    (hj : x.args[j]? = some w) : lbrCut st w 0 = true := by
  have hj' : j < x.args.size := by
    rcases Nat.lt_or_ge j x.args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  have e := hj
  rw [Array.getElem?_eq_getElem hj'] at e
  have hd := h.args.2 j hj' (h.args.1 ▸ hj')
  rw [Option.some.inj e] at hd
  rw [lbrCut_ext hx hd]
  exact h.closed j w hj

variable [XHost]

/-- A node cut at `c` names no variable from `c` on. -/
theorem cut_bounded {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {c : Nat} (hd : st.decodeE h = some E) (hc : lbrCut st h c = true) :
    E.looseBVarsBounded c = true := by
  simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact Expr.looseBVarsBounded_iff.2 ((lbr_spec hwf hd).2 hc.1 ▸ hc.2)

/-- The arguments of a call of `inst_rev_go_n` on a child. -/
def revArgs (x : LrArgs V Λ) (c : LSt V Λ) (κ : Kd) : GoN.GoMArgs V :=
  { x.toGoMArgs with st := c.st, img := c.img, vi := c.vi, ws := c.ws, E := κ.E, mi := true, b := x.vs.length, r := lrRest Λ.ks Λ.us x.args x.vs.length }

/-- **A call of `inst_rev_go_n`** on an open child without level names, from a frame of `j` bytes. -/
theorem rev_call {dm dd j : Nat} (hrev : MeetsW (GoN.goRC V dm (dd - j - 8)) (GoN.Back (dd - j - 8)) (dd - j - 8) (Kraken.Labels.label! "inst_rev_go_n"))
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s t : MachineData} {P : SepProp} {x : LrArgs V Λ} {c : LSt V Λ} {κ : Kd} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_go_n").toBitVec)
    (hj : j + 8 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - j)) (dd - j) ∗
      (lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hpre : LPre x t) (hacc : LAcc x s) (hc : LOK x s.regs.r15.toBitVec s.regs.r14.toBitVec c)
    (hdi : s.regs.rdi.toBitVec.toNat = κ.c) (hbp : s.regs.rbp.toBitVec.toNat = κ.d) (hdl : κ.d < satLbr)
    (h13 : s.regs.r13.toBitVec = keyN 0 κ.d x.gen.toNat)
    (hdec : c.st.decodeE κ.c = some κ.E) (hlp : c.st.hasLP κ.c = false) (hcut : lbrCut c.st κ.c κ.d = false)
    (hbd : κ.E.looseBVarsBounded (κ.d + x.vs.length) = true) (hlim : 48 + dm ≤ x.lim.toNat)
    (hrsp : x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
      (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - j - 8 + x.lim.toNat)
    (hrm : dm ≤ dd - j - 8 ∧ dm ≤ (s.regs.rsp.toBitVec - 8).toNat)
    (hstk : StackAt (dd - j - 8) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hback : ∀ (st : MachineState) (c' : LSt V Λ), st.pc = Kraken.Labels.label! "wk_back" → st.data.regs.r14 = s.regs.r14 → st.data.regs.r15 = s.regs.r15 → st.data.df = false →
      LOK x s.regs.r15.toBitVec s.regs.r14.toBitVec c' → Ext c.st c'.st → kidF x κ.c κ.d c'.st = kidF x κ.c κ.d c.st →
      (st.data.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - j)) (dd - j) ∗ (lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec c' ∗ F)) → Ex st.pc st.data)
    (hret : ∀ (s' : MachineData) (c' : LSt V Λ), Ans x s.regs.r15.toBitVec s.regs.r14.toBitVec κ c.st c' s'.regs.rax.toBitVec.toNat →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - j)) (dd - j) ∗
        (lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec c' ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  have hE : κ.E.hasLevelParam = false := by rw [← hasLP_spec hc.ok.wf hdec]; exact hlp
  have hkn : x.k ≤ x.vs.length := Nat.le_of_eq hpre.kn
  refine wpS_callW (x := revArgs x c κ) (D := dd - j) (F := Λ.cells s.regs.r15.toBitVec s.regs.r14.toBitVec c.li ∗ F)
    htgt hrev (by lia) (by lia) ?_ hal hdf ?_ ?_ ?_ ?_ ?_ hstk
  · refine entails_trans hmem (sepConj_mono_right ?_)
    show (StoreCells2 _ _ c.img ∗ V.cells _ c.vi ∗ GoN.WalkCellsM _ x.toGoMArgs x.gen c.ws ∗ _) ∗ F ⊢
      (StoreCells2 _ _ c.img ∗ V.cells _ c.vi ∗ GoN.WalkCellsM _ x.toGoMArgs x.gen c.ws) ∗ _
    rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
    exact entails_refl _
  · refine ⟨⟨hc.ok, hc.vok, hc.args, hkn, fun _ => hpre.kok, fun _ => trivial, hpre.top, ?_, ?_, ?_, ?_, hc.wlen, hpre.wbase,
      fun _ => rfl, fun _ => hc.memo, hc.stamps, hlim, hrsp, fun _ => ?_, ⟨⟨?_, fun _ => hE⟩, Nat.le_of_eq hpre.q.symm, Nat.le_of_eq hpre.kn.symm⟩,
      fun i _ w hw => closed_later hpre hc.ext _ w hw⟩, hrm⟩
    · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hdi]; exact handle_lt32 hc.ok.wf hdec
    · show c.st.decodeE s.regs.rdi.toBitVec.toNat = some κ.E
      rw [hdi]; exact hdec
    · show s.regs.rbp.toBitVec.toNat < satLbr
      rw [hbp]; exact hdl
    · show lbrCut c.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false
      rw [hdi, hbp]; exact hcut
    · show s.regs.r13.toBitVec = keyN 0 s.regs.rbp.toBitVec.toNat x.gen.toNat
      rw [hbp]; exact h13
    · show κ.E.looseBVarsBounded (s.regs.rbp.toBitVec.toNat + x.vs.length) = true
      rw [hbp]; exact hbd
  · intro s' _
    refine GoN.wpS_open4 (fun st' img' vi' ws' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl'⟩ := hφ
    have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k κ.c κ.d { st := c.st } =
        some (s'.regs.rax.toBitVec.toNat, { st := st' }) := by rw [← hdi, ← hbp]; exact hrun
    obtain ⟨-, hx, ha', -⟩ := run_specE (argsL x ▸ Nat.le_refl _) hkn hc.ok.wf hc.args hdec hrun'
    have hc1 : LOK x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', ws', c.li⟩ :=
      ⟨hok', hvok', hva', ConLecheX86.F2.Prove.Walk.GoM.grow_trans hc.grow hgr, hwl', hm', hsl', Ext.trans hc.ext hx, ha',
        Λ.grow hc.lok hc.ok hok' hx hgr, hc.lacc⟩
    have hA := hret s' ⟨st', img', vi', ws', c.li⟩
      (Ans.rev (κ := κ) hkn hc hc1 hdec hlp (by rw [enter_go hcut]; exact hrun'))
    refine wpS_conseq (fun m hm => Satisfies.mono (sepConj_mono_right ?_) hm) hA
    show (StoreCells2 _ _ img' ∗ V.cells _ vi' ∗ GoN.WalkCellsM _ x.toGoMArgs x.gen ws') ∗ (Λ.cells _ _ c.li ∗ F) ⊢
      (StoreCells2 _ _ img' ∗ V.cells _ vi' ∗ GoN.WalkCellsM _ x.toGoMArgs x.gen ws' ∗ Λ.cells _ _ c.li) ∗ F
    rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
    exact entails_refl _
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, -⟩ := hends
    refine hend ra a' s' h1 h2 h3 h4 ?_
    exact any_absorb hm'
  · rintro m ra st ⟨hpc, h14, h15, hdf', c1, hc1, hl, hmm⟩
    have hl' : Left x.args x.vs.length x.k κ.c κ.d c.st c1.st := by rw [← hdi, ← hbp]; exact hl
    have hc2 : LOK x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨c1.st, c1.img, c1.vi, c1.ws, c.li⟩ :=
      ⟨hc1.ok, hc1.vok, hc1.vacc, ConLecheX86.F2.Prove.Walk.GoM.grow_trans hc.grow hc1.grow, hc1.wlen, hc1.memo, hc1.stamps, Ext.trans hc.ext hc1.ext, hc1.args,
        Λ.grow hc.lok hc.ok hc1.ok hc1.ext hc1.grow, hc.lacc⟩
    refine hback st ⟨c1.st, c1.img, c1.vi, c1.ws, c.li⟩ hpc h14 h15 hdf' hc2 hc1.ext (kid_same_free hdec hlp hc1.ext (by unfold revEnter; rw [hl'.enter hcut hdec])) ?_
    have hr : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    rw [hr] at hmm
    refine Satisfies.mono (entails_trans (GoN.room_back (by lia) (by lia)) (sepConj_mono_right ?_)) hmm
    show (StoreCells2 _ _ c1.img ∗ V.cells _ c1.vi ∗ GoN.WalkCellsM _ x.toGoMArgs x.gen c1.ws) ∗ (Λ.cells _ _ c.li ∗ F) ⊢
      (StoreCells2 _ _ c1.img ∗ V.cells _ c1.vi ∗ GoN.WalkCellsM _ x.toGoMArgs x.gen c1.ws ∗ Λ.cells _ _ c.li) ∗ F
    rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
    exact entails_refl _
  · obtain ⟨hsa, -, hw, hr, ⟨hwt, hwk⟩, -⟩ := hacc
    exact ⟨hsa.of_grow hc.grow, hc.vacc, hw, hr, hwt, hwk⟩

/-- The arguments of a call of the walk's own routines on a child. -/
def ownArgs (x : LrArgs V Λ) (c : LSt V Λ) (κ : Kd) : LrArgs V Λ :=
  { x with st := c.st, img := c.img, vi := c.vi, ws := c.ws, E := κ.E, li := c.li }

theorem own_pre {x : LrArgs V Λ} {c : LSt V Λ} {κ : Kd} {t t' : MachineData} {B S : BitVec 64} (hpre : LPre x t)
    (hc : LOK x B S c) (h12 : t'.regs.r12 = t.regs.r12) (hbd : κ.E.looseBVarsBounded (t'.regs.rbp.toBitVec.toNat + x.vs.length) = true) :
    LPre (ownArgs x c κ) t' :=
  ⟨hc.ok, hc.vok, hc.args, fun j w hw => closed_later hpre hc.ext j w hw, hpre.kn, hpre.kok, hpre.top, hc.wlen, hpre.wbase,
    hc.memo, hc.stamps, hc.lok, by rw [h12]; exact hpre.r12, hpre.q, hbd⟩

/-- A stage of a call on a child is a stage of the caller. -/
theorem LOK.own {x : LrArgs V Λ} {c c' : LSt V Λ} {κ : Kd} {B S : BitVec 64} (hc : LOK x B S c)
    (h : LOK (ownArgs x c κ) B S c') : LOK x B S c' :=
  ⟨h.ok, h.vok, h.vacc, ConLecheX86.F2.Prove.Walk.GoM.grow_trans hc.grow h.grow, h.wlen, h.memo, h.stamps,
    Ext.trans hc.ext h.ext, h.args, h.lok, h.lacc⟩

/-- The common part of the calls of the walk's two own routines. -/
theorem own_call {j : Nat} {co : Contract (LrArgs V Λ)} {f : Store → Option (Handle × Store)} {e : Int64} {κ : Kd}
    {x : LrArgs V Λ} {c : LSt V Λ} {dd : Nat}
    (hm : co.Meets (dd - j - 8) e)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {F : SepProp}
    (hcopre : co.pre (ownArgs x c κ) (callEntry s 0).noMem = lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec c)
    (hcopost : ∀ s' : MachineData, co.post (ownArgs x c κ) (callEntry s 0).noMem (afterCall s s').noMem = LPost (ownArgs x c κ) f s s')
    (hcoend : ∀ (ra a : Int64) (s' : MachineData), co.ends (ownArgs x c κ) (callEntry s ra).noMem a s'.noMem →
      ConLecheX86.Prove.Exit.GiveUp a ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧ s'.df = false)
    (hcoargs : co.args (ownArgs x c κ) (callEntry s 0).noMem) (hcoacc : co.acc (ownArgs x c κ) (callEntry s 0).noMem)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (hj : j + 8 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - j)) (dd - j) ∗
      (lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hc : LOK x s.regs.r15.toBitVec s.regs.r14.toBitVec c)
    (hkid : ∀ r st', f c.st = some (r, st') → kidF x κ.c κ.d c.st = some (r, st'))
    (hfix : ∀ r st', Ext c.st st' → Fix f st' r → Fix (kidF x κ.c κ.d) st' r)
    (hstk : StackAt (dd - j - 8) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUp a' →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (c' : LSt V Λ), Ans x s.regs.r15.toBitVec s.regs.r14.toBitVec κ c.st c' s'.regs.rax.toBitVec.toNat →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - j)) (dd - j) ∗
        (lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec c' ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := ownArgs x c κ) (D := dd - j) (F := F) htgt hm (by lia) (by lia) ?_ hal hdf hcoargs ?_ ?_
    hcoacc hstk
  · rw [hcopre]; exact hmem
  · intro s' _
    rw [hcopost]
    simp only [LPost]
    refine wpS_open1 fun c' => wpS_pure1 fun hφ => ?_
    obtain ⟨hrun, hf, hdr, hc1⟩ := hφ
    have hc2 := hc.own hc1
    exact hret s' c' ⟨hc.ok.wf2, hkid _ _ hrun, hfix _ _ hc1.ext hf, hdr, hc1.ext, hc2⟩
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4⟩ := hcoend ra a' s' hends
    exact hend ra a' s' h1 h2 h3 h4 hm'

end ConLecheX86.F2.Prove.Walk.Lr
