import ConLecheX86.F2.Prove.Walk.LrBase
import ConLecheX86.F2.Prove.Walk.LrBackKid
import ConLecheX86.F2.Prove.Walk.GoMAppLem
import ConLecheX86.F2.Prove.Walk.GoMAppFc
import ConLecheX86.F2.Prove.Walk.GoMAppFv
import ConLecheX86.F2.Prove.Walk.GoMAppFw
import ConLecheX86.F2.Prove.Walk.GoMAppAv
import ConLecheX86.F2.Prove.Walk.GoMAppA
import ConLecheX86.F2.Prove.F9.LpOut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (frame3 frame5 stack_kid any_absorb grow_trans)

open ConLecheX86.F2.Prove.Walk.Wn (keyN slotN)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

/-- The frame at a place: the words above the room, and the room in one piece. -/
theorem frameL_room (x : LrArgs V Λ) (t : MachineData) (ra : Int64) {dd : Nat} (κ : Kd) (σ : Site) (hdd : dd < 2 ^ 64)
    (h : 40 ≤ dd) : ∃ W : SepProp, frameL x t ra dd κ σ.depth =
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 σ.depth - BitVec.ofNat 64 (dd - σ.depth)) (dd - σ.depth) ∗ W := by
  cases σ <;>
    first
    | exact ⟨(t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyL x t) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotL x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec), by
          simp only [frameL, Site.depth, ite_true, frame3]; ac_rfl⟩
    | exact ⟨(t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyL x t) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotL x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ κ.w1) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ κ.w0), by
          simp only [frameL, Site.depth, show ¬ (40 = 24) by decide, ite_false, frame5]; ac_rfl⟩

/-- The exhausted end of a callee inside an arm. -/
theorem lr_exh {dm dd : Nat} {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t st : MachineData} {A : SepProp} {a : Int64}
    (hg : ConLecheX86.Prove.Exit.GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hm : st.dmem ⊨ A ∗ R) :
    PostL V Λ dm dd x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨⟨hg, h14, h15, hdf, Kept.intro⟩, Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm⟩)

/-- What every region of the walk is given. -/
structure Given (V : Tables2) (Λ : LvSide) (dm dd : Nat) (x : LrArgs V Λ) (t : MachineData) : Prop where
  args : (lrGoC V Λ dm dd).args x t.noMem
  acc : (lrGoC V Λ dm dd).acc x t.noMem
  stk : StackOK dd t
  dd64 : dd < 2 ^ 64
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  slack : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm
  pl : Wn.IsPlace x.pl

/-- The callees of the walk at every reservation. -/
structure CalleesL (V : Tables2) (Λ : LvSide) (dm : Nat) : Prop extends CalleesM V dm where
  rev : ∀ dd, MeetsW (GoN.goRC V dm dd) (GoN.Back dd) dd (Kraken.Labels.label! "inst_rev_go_n")
  lc : ∀ dd, (lcC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_lc")

/-- The answer of `inst_lr_lc` on a closed child with level names is the child's. -/
theorem kid_of_lp {x : LrArgs V Λ} {st : Store} {κ : Kd} (hd : st.decodeE κ.c = some κ.E) (hl : st.hasLP κ.c = true)
    (hcut : lbrCut st κ.c κ.d = true) :
    (∀ r st', lpGo Λ.ks Λ.us κ.c st = some (r, st') → kidF x κ.c κ.d st = some (r, st')) ∧
      (∀ r st', Ext st st' → Fix (lpGo Λ.ks Λ.us κ.c) st' r → Fix (kidF x κ.c κ.d) st' r) := by
  refine ⟨fun r st' h => ?_, fun r st' hx h => ?_⟩
  · show kid _ _ _ _ _ _ _ _ = _
    rw [kid_closed hl hcut]; exact h
  · refine kid_fix_closed (decodeE_ext hx hd) ?_ ?_ h
    · rw [← hl]; exact ConLecheX86.Hand.Lx.hasLP_ext_dec hx (by rw [hd]; rfl)
    · rw [lbrCut_ext hx hd]; exact hcut

/-- The answer of the walk on an open child with level names is the child's. -/
theorem kid_of_go {x : LrArgs V Λ} {st : Store} {κ : Kd} (hd : st.decodeE κ.c = some κ.E) (hl : st.hasLP κ.c = true)
    (hcut : lbrCut st κ.c κ.d = false) :
    (∀ r st', go Λ.ks Λ.us x.args x.vs.length x.k κ.c κ.d st = some (r, st') → kidF x κ.c κ.d st = some (r, st')) ∧
      (∀ r st', Ext st st' → Fix (go Λ.ks Λ.us x.args x.vs.length x.k κ.c κ.d) st' r → Fix (kidF x κ.c κ.d) st' r) := by
  refine ⟨fun r st' h => ?_, fun r st' hx h => ?_⟩
  · show kid _ _ _ _ _ _ _ _ = _
    rw [kid_open hl hcut]; exact h
  · refine kid_fix_open (decodeE_ext hx hd) ?_ ?_ h
    · rw [← hl]; exact ConLecheX86.Hand.Lx.hasLP_ext_dec hx (by rw [hd]; rfl)
    · rw [lbrCut_ext hx hd]; exact hcut

/-- **The call of `inst_lr_lc` at a place**, up to the state behind it. -/
theorem lc_at {dm dd : Nat} (cal : CalleesL V Λ dm) {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t s : MachineData}
    (G : Given V Λ dm dd x t) (σ : Site) {κ : Kd} {c : LSt V Λ}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop} {P : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_lr_lc").toBitVec)
    (hin : InL x t s σ.depth κ.rb κ.d) (hdi : s.regs.rdi.toBitVec.toNat = κ.c)
    (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c) (hdec : c.st.decodeE κ.c = some κ.E)
    (hlp : c.st.hasLP κ.c = true) (hcut : lbrCut c.st κ.c κ.d = true)
    (hmem : P ⊢ frameL x t ra dd κ σ.depth ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
    (hex : ∀ st, PostL V Λ dm dd x R ra t st → Ex st.pc st.data)
    (hret : ∀ (s' : MachineData) (c' : LSt V Λ), InL x t (afterCall s s') σ.depth κ.rb κ.d →
      Ans x t.regs.r15.toBitVec t.regs.r14.toBitVec κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat →
      wpS rest Q Ex (afterCall s s') (Satisfies (frameL x t ra dd κ σ.depth ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c' ∗ R)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩ := hin
  obtain ⟨hP, -, -, -, -, -, -, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hw, hr, hwt, hla⟩ := id G.acc
  have hdd := G.dd64
  have hal := G.al
  have hstk := G.stk
  have hroom := hrsp.2
  simp only [MachineData.noMem] at hroom hsa hva hwt hla
  have hj : σ.depth ≤ 40 := by cases σ <;> decide
  have hj8 : σ.depth % 16 = 8 := by cases σ <;> decide
  obtain ⟨W, hW⟩ := frameL_room x t ra κ σ hdd (by lia)
  have hrs : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - σ.depth - 8 := by
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine own_call (co := lcC V Λ dm (dd - σ.depth - 8)) (f := lpGo Λ.ks Λ.us κ.c) (x := x) (c := c) (κ := κ) (F := W ∗ R)
    (cal.lc _) ?_ ?_ ?_ ?_ ?_ htgt (by lia) hdd ?_ ?_ hdf ?_ (kid_of_lp hdec hlp hcut).1 (kid_of_lp hdec hlp hcut).2 ?_ ?_ ?_
  · rfl
  · intro s'
    show LPost _ (lpGo Λ.ks Λ.us s.regs.rdi.toBitVec.toNat) _ _ = _
    rw [hdi]; rfl
  · rintro ra' a s' ⟨h1, h2, h3, h4, -⟩
    exact ⟨h1, h2, h3, h4⟩
  · refine ⟨own_pre hP hc h12 (by
        show κ.E.looseBVarsBounded (s.regs.rbp.toBitVec.toNat + x.vs.length) = true
        rw [hbp]; exact Expr.looseBVarsBounded_mono (Nat.le_add_right _ _) (cut_bounded hc.ok.wf hdec hcut)), ?_, ?_, ?_, ?_, hlim, ?_⟩
    · show s.regs.rdi.toBitVec.toNat < _
      rw [hdi]; exact handle_lt32 hc.ok.wf hdec
    · show c.st.decodeE s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hdec
    · show c.st.hasLP s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hlp
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8#64).toNat + 720
      rw [hrs]; lia
    · show (s.regs.rsp.toBitVec - 8#64).toNat + 48 + dm ≤ dd - σ.depth - 8 + x.lim.toNat
      rw [hrs]; lia
  · refine ⟨?_, ?_, hw, hr, ?_, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img
      rw [h14, h15]; exact hsa.of_grow hc.grow
    · show V.acc s.regs.r14.toBitVec c.vi
      rw [h14]; exact hc.vacc
    · show WrOK (s.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords) ∧ ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec
      rw [h14]; exact hwt
    · show Λ.acc s.regs.r15.toBitVec s.regs.r14.toBitVec c.li
      rw [h14, h15]; exact hc.lacc
  · refine entails_trans hmem ?_
    rw [hW, hsp, h14, h15, sepConj_assoc]
    refine sepConj_mono_right ?_
    rw [sepConj_left_comm]
    exact entails_refl _
  · rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [h14, h15]; exact hc
  · exact stack_kid (j := σ.depth + 8) hstk (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) |> fun h => by
      rwa [show dd - (σ.depth + 8) = dd - σ.depth - 8 by lia] at h
  · intro ra' a' s' h1 h2 h3 h4 hm'
    refine hex ⟨s', a'⟩ (lr_exh h1 (h2.trans h14) (h3.trans h15) h4 (A := anyHeap ∗ W) ?_)
    rw [sepConj_assoc]; exact hm'
  · intro s' c' hA
    refine wpS_conseq (fun m hm => Satisfies.mono ?_ hm)
      (hret s' c' ⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hg⟩ (by rw [← h14, ← h15]; exact hA))
    rw [hW, hsp, h14, h15, sepConj_assoc]
    refine sepConj_mono_right ?_
    rw [sepConj_left_comm]
    exact entails_refl _

/-- **The call of the walk itself at a place**, up to the state behind it. -/
theorem go_at {dm dd : Nat} {e : Int64} (ih : ∀ dd', dd' < dd → MeetsW (lrGoC V Λ dm dd') (lrX dd') dd' e) {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t s : MachineData}
    (G : Given V Λ dm dd x t) (σ : Site) {κ : Kd} {c : LSt V Λ}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop} {P : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      e.toBitVec)
    (hin : InL x t s σ.depth κ.rb κ.d) (hdi : s.regs.rdi.toBitVec.toNat = κ.c)
    (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c) (hdec : c.st.decodeE κ.c = some κ.E)
    (hlp : c.st.hasLP κ.c = true) (hcut : lbrCut c.st κ.c κ.d = false) (hD : Done x t c.st κ σ) (hdl : κ.d < satLbr)
    (hmem : P ⊢ frameL x t ra dd κ σ.depth ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
    (hex : ∀ st, PostL V Λ dm dd x R ra t st → Ex st.pc st.data)
    (hret : ∀ (s' : MachineData) (c' : LSt V Λ), InL x t (afterCall s s') σ.depth κ.rb κ.d →
      Ans x t.regs.r15.toBitVec t.regs.r14.toBitVec κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat →
      wpS rest Q Ex (afterCall s s') (Satisfies (frameL x t ra dd κ σ.depth ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c' ∗ R)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩ := hin
  obtain ⟨hP, -, hEx, -, -, -, -, hlim, hrsp⟩ := id G.args
  have hbd : κ.E.looseBVarsBounded (κ.d + x.vs.length) = true := kid_fits hEx hP.fits hD hc.ext hdec
  obtain ⟨hsa, hva, hw, hr, hwt, hla⟩ := id G.acc
  have hdd := G.dd64
  have hal := G.al
  have hstk := G.stk
  have hroom := hrsp.2
  simp only [MachineData.noMem] at hroom hsa hva hwt hla
  have hj : σ.depth ≤ 40 := by cases σ <;> decide
  have hj8 : σ.depth % 16 = 8 := by cases σ <;> decide
  obtain ⟨W, hW⟩ := frameL_room x t ra κ σ hdd (by lia)
  have hrs : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - σ.depth - 8 := by
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine own_callW (co := lrGoC V Λ dm (dd - σ.depth - 8)) (x := x) (c := c) (κ := κ) (F := W ∗ R)
    (ih _ (by lia)) ?_ ?_ ?_ ?_ ?_ htgt (by lia) hdd ?_ ?_ hdf ?_ hdi hbp hdec hlp hcut (kid_of_go hdec hlp hcut).1 (kid_of_go hdec hlp hcut).2 ?_ ?_ ?_ ?_
  · rfl
  · intro s'
    show LPost _ (go Λ.ks Λ.us x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat) _ _ = _
    rw [hdi, hbp]; rfl
  · rintro ra' a s' ⟨h1, h2, h3, h4, -⟩
    exact ⟨h1, h2, h3, h4⟩
  · refine ⟨own_pre hP hc h12 (by
        show κ.E.looseBVarsBounded (s.regs.rbp.toBitVec.toNat + x.vs.length) = true
        rw [hbp]; exact hbd), ?_, ?_, ?_, ?_, ?_, ?_, hlim, ?_⟩
    · show s.regs.rdi.toBitVec.toNat < _
      rw [hdi]; exact handle_lt32 hc.ok.wf hdec
    · show c.st.decodeE s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hdec
    · show c.st.hasLP s.regs.rdi.toBitVec.toNat = _
      rw [hdi]; exact hlp
    · show s.regs.rbp.toBitVec.toNat < satLbr
      rw [hbp]; exact hdl
    · show lbrCut c.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false
      rw [hdi, hbp]; exact hcut
    · show s.regs.r13.toBitVec = keyN 0 s.regs.rbp.toBitVec.toNat x.gen.toNat
      rw [hbp]; exact h13
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8#64).toNat + 48 ∧ (s.regs.rsp.toBitVec - 8#64).toNat + 48 + dm ≤ dd - σ.depth - 8 + x.lim.toNat
      rw [hrs]; lia
  · refine ⟨?_, ?_, hw, hr, ?_, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img
      rw [h14, h15]; exact hsa.of_grow hc.grow
    · show V.acc s.regs.r14.toBitVec c.vi
      rw [h14]; exact hc.vacc
    · show WrOK (s.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords) ∧ ConLecheX86.Hand.Kept.WkTab.WkAcc s.regs.r14.toBitVec
      rw [h14]; exact hwt
    · show Λ.acc s.regs.r15.toBitVec s.regs.r14.toBitVec c.li
      rw [h14, h15]; exact hc.lacc
  · refine entails_trans hmem ?_
    rw [hW, hsp, h14, h15, sepConj_assoc]
    refine sepConj_mono_right ?_
    rw [sepConj_left_comm]
    exact entails_refl _
  · rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [h14, h15]; exact hc
  · exact stack_kid (j := σ.depth + 8) hstk (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) |> fun h => by
      rwa [show dd - (σ.depth + 8) = dd - σ.depth - 8 by lia] at h
  · intro ra' a' s' h1 h2 h3 h4 hm'
    refine hex ⟨s', a'⟩ (lr_exh h1 (h2.trans h14) (h3.trans h15) h4 (A := anyHeap ∗ W) ?_)
    rw [sepConj_assoc]; exact hm'
  · intro st c' hpc h14' h15' hdf' hc' hx hk hm'
    rw [h14, h15] at hc'
    refine hex st (Or.inr (back_kid hdd (by lia) (by rw [show x.st.decodeE (hOf t) = _ from hEx]; rfl) hD hc hpc (h14'.trans h14) (h15'.trans h15) hdf' hc' hx hk ?_))
    rw [hW, sepConj_assoc]
    refine Satisfies.mono ?_ hm'
    rw [hsp, h14, h15]
    refine sepConj_mono_right ?_
    rw [sepConj_left_comm]
    exact entails_refl _
  · intro s' c' hA
    refine wpS_conseq (fun m hm => Satisfies.mono ?_ hm)
      (hret s' c' ⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hg⟩ (by rw [← h14, ← h15]; exact hA))
    rw [hW, hsp, h14, h15, sepConj_assoc]
    refine sepConj_mono_right ?_
    rw [sepConj_left_comm]
    exact entails_refl _

set_option maxHeartbeats 4000000 in
/-- **A closed child with level names**: `inst_lr_lc`, then the join. -/
theorem r_kl {k : Nat} (hk : XInfixAt LrCode.code_inst_lr_go k) {dm dd : Nat} (cal : CalleesL V Λ dm) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (σ : Site) (κ : Kd) (c : LSt V Λ) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.kl σ κ c) := by
  cases σ <;>
  · xenter hk
    obtain ⟨hin, hdi, hdone, hc, hdec, hlp, hcut⟩ := hpre
    xrun hk
    refine lc_at cal G _ (by xtgt) hin hdi hc hdec hlp hcut (entails_refl _) ?_ ?_
    · intro st h
      exact Runs.done (Or.inl h)
    intro s' c' hin' hA
    xrun hk
    first
    | xcut (.kw .f κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .a κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .t κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .b κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .u κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .v κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .w κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    | xcut (.kw .x κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat)
    · exact ⟨hin', rfl, hdone, hA⟩
    · exact hm

/-- **The call of `inst_rev_go_n` at a place**, up to the state behind it. -/
theorem rev_at {dm dd : Nat} (cal : CalleesL V Λ dm) {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t s : MachineData}
    (G : Given V Λ dm dd x t) (σ : Site) {κ : Kd} {c : LSt V Λ}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop} {P : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_go_n").toBitVec)
    (hin : InL x t s σ.depth κ.rb κ.d) (hdi : s.regs.rdi.toBitVec.toNat = κ.c) (hdl : κ.d < satLbr)
    (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c) (hdec : c.st.decodeE κ.c = some κ.E)
    (hlp : c.st.hasLP κ.c = false) (hcut : lbrCut c.st κ.c κ.d = false) (hD : Done x t c.st κ σ)
    (hmem : P ⊢ frameL x t ra dd κ σ.depth ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
    (hex : ∀ st, PostL V Λ dm dd x R ra t st → Ex st.pc st.data)
    (hret : ∀ (s' : MachineData) (c' : LSt V Λ), InL x t (afterCall s s') σ.depth κ.rb κ.d →
      Ans x t.regs.r15.toBitVec t.regs.r14.toBitVec κ c.st c' (afterCall s s').regs.rax.toBitVec.toNat →
      wpS rest Q Ex (afterCall s s') (Satisfies (frameL x t ra dd κ σ.depth ∗
        (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c' ∗ R)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩ := hin
  obtain ⟨hP, -, hEx, -, -, -, -, hlim, hrsp⟩ := id G.args
  have hbd : κ.E.looseBVarsBounded (κ.d + x.vs.length) = true := kid_fits hEx hP.fits hD hc.ext hdec
  obtain ⟨hsa, hva, hw, hr, hwt, hla⟩ := id G.acc
  have hdd := G.dd64
  have hal := G.al
  have hstk := G.stk
  have hroom := hrsp.2
  simp only [MachineData.noMem] at hroom hsa hva hwt hla
  have hj : σ.depth ≤ 40 := by cases σ <;> decide
  have hj8 : σ.depth % 16 = 8 := by cases σ <;> decide
  obtain ⟨W, hW⟩ := frameL_room x t ra κ σ hdd (by lia)
  have hrs : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - σ.depth - 8 := by
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine rev_call (j := σ.depth) (x := x) (c := c) (κ := κ) (t := t.noMem) (F := W ∗ R) (cal.rev _) htgt (by lia) hdd ?_ ?_ hdf hP ?_ ?_ hdi hbp hdl
    h13 hdec hlp hcut hbd hlim ?_ ?_ ?_ ?_ ?_ ?_
  · refine entails_trans hmem ?_
    rw [hW, hsp, h14, h15, sepConj_assoc]
    refine sepConj_mono_right ?_
    rw [sepConj_left_comm]
    exact entails_refl _
  · have e : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - σ.depth := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]; lia
  · show StoreAcc2 _ _ _ ∧ _
    rw [h14, h15]; exact ⟨hsa, hva, hw, hr, hwt, hla⟩
  · rw [h14, h15]; exact hc
  · intro _
    show (s.regs.rsp.toBitVec - 8#64).toNat + 48 + dm ≤ _
    rw [hrs]; lia
  · show dm ≤ _ ∧ dm ≤ (s.regs.rsp.toBitVec - 8#64).toNat
    rw [hrs]; lia
  · exact stack_kid (j := σ.depth + 8) hstk (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) |> fun h => by
      rwa [show dd - (σ.depth + 8) = dd - σ.depth - 8 by lia] at h
  · intro ra' a' s' h1 h2 h3 h4 hm'
    subst h1
    refine hex ⟨s', _⟩ (lr_exh ConLecheX86.Prove.Exit.GiveUp.exhausted (h2.trans h14) (h3.trans h15) h4 (A := anyHeap ∗ W) ?_)
    rw [sepConj_assoc]; exact hm'
  · intro st c' hpc h14' h15' hdf' hc' hx hk hm'
    rw [h14, h15] at hc'
    refine hex st (Or.inr (back_kid hdd (by lia) (by rw [show x.st.decodeE (hOf t) = _ from hEx]; rfl) hD hc hpc (h14'.trans h14) (h15'.trans h15) hdf' hc' hx hk ?_))
    rw [hW, sepConj_assoc]
    refine Satisfies.mono ?_ hm'
    rw [hsp, h14, h15]
    refine sepConj_mono_right ?_
    rw [sepConj_left_comm]
    exact entails_refl _
  · intro s' c' hA
    refine wpS_conseq (fun m hm => Satisfies.mono ?_ hm)
      (hret s' c' ⟨hsp, hbx, hbp, h12, h13, h14, h15, rfl, hg⟩ (by rw [← h14, ← h15]; exact hA))
    rw [hW, hsp, h14, h15, sepConj_assoc]
    refine sepConj_mono_right ?_
    rw [sepConj_left_comm]
    exact entails_refl _

/-- The depth of a place is below the saturation. -/
theorem done_depth {dm dd : Nat} {x : LrArgs V Λ} {t : MachineData} (G : Given V Λ dm dd x t) {st : Store} {κ : Kd} {σ : Site}
    (h : Done x t st κ σ) : κ.d < satLbr := by
  have h0 : dOf t < satLbr := G.args.2.2.2.2.1
  cases σ
  case f => obtain ⟨_, _, _, hd, _⟩ := h; lia
  case a => obtain ⟨_, _, _, _, hd, _⟩ := h; lia
  case t => obtain ⟨_, _, _, _, hd, _⟩ := h; lia
  case b => obtain ⟨_, _, _, _, _, hd, hs, _⟩ := h; lia
  case u => obtain ⟨_, _, _, _, hd, _⟩ := h; lia
  case v => obtain ⟨_, _, _, _, _, hd, _⟩ := h; lia
  case w => obtain ⟨_, _, _, _, _, _, _, hd, hs, _⟩ := h; lia
  case x => obtain ⟨_, _, _, _, hd, _⟩ := h; lia

/-- A register that holds a zero-extended 32-bit value. -/
theorem lo32' {r : BitVec 64} {n : Nat} (h : r.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; lia

theorem handle_lt32' {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} (hd : (st.decodeE h).isSome) :
    h < 2 ^ 32 := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  exact handle_lt32 hok.wf hE

/-- The level bit is set. -/
theorem lp_set {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : Node} (hv : st.node? h = some v)
    (hb : (img.us.getD h 0#32 &&& 512#32 == 0#32) = false) : st.hasLP h = true := by
  cases hl : st.hasLP h with
  | true => rfl
  | false => rw [(ConLecheX86.F2.Prove.F9.Lp.rd_lp2 hok.arena hv).mpr hl] at hb; simp at hb

end ConLecheX86.F2.Prove.Walk.Lr
