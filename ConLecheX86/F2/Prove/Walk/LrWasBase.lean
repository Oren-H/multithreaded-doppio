import ConLecheX86.F2.Prove.Walk.LrBase
import ConLecheX86.F2.Prove.Walk.LrWasCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store

open ConLecheX86.Prove.F5c.ILPTop (wpS_open1 wpS_pure1)

open ConLecheX86.F2.Prove.Walk.GoM (stack_kid any_absorb args_size)

open ConLecheX86.F2.Prove.Walk.Wn (Bnd keyN)

namespace ConLecheX86.F2.Prove.Walk.Lr.Was

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

variable [XHost]

theorem rev_call {dm dd j : Nat} (hrev : (GoN.Was.goRC V dm (dd - j - 8)).Meets (dd - j - 8) (Kraken.Labels.label! "inst_rev_was_n"))
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s t : MachineData} {P : SepProp} {x : LrArgs V Λ} {c : LSt V Λ} {κ : Kd} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_was_n").toBitVec)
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
    (hret : ∀ (s' : MachineData) (c' : LSt V Λ), Ans x s.regs.r15.toBitVec s.regs.r14.toBitVec κ c.st c' s'.regs.rax.toBitVec.toNat →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - j)) (dd - j) ∗
        (lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec c' ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  have hE : κ.E.hasLevelParam = false := by rw [← hasLP_spec hc.ok.wf hdec]; exact hlp
  have hkn : x.k ≤ x.vs.length := Nat.le_of_eq hpre.kn
  refine wpS_callR' (x := revArgs x c κ) (D := dd - j) (F := Λ.cells s.regs.r15.toBitVec s.regs.r14.toBitVec c.li ∗ F)
    htgt hrev (by lia) (by lia) ?_ hal hdf ?_ ?_ ?_ ?_ hstk
  · refine entails_trans hmem (sepConj_mono_right ?_)
    show (StoreCells2 _ _ c.img ∗ V.cells _ c.vi ∗ GoN.Was.WalkCellsM _ x.toGoMArgs x.gen c.ws ∗ _) ∗ F ⊢
      (StoreCells2 _ _ c.img ∗ V.cells _ c.vi ∗ GoN.Was.WalkCellsM _ x.toGoMArgs x.gen c.ws) ∗ _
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
    show (StoreCells2 _ _ img' ∗ V.cells _ vi' ∗ GoN.Was.WalkCellsM _ x.toGoMArgs x.gen ws') ∗ (Λ.cells _ _ c.li ∗ F) ⊢
      (StoreCells2 _ _ img' ∗ V.cells _ vi' ∗ GoN.Was.WalkCellsM _ x.toGoMArgs x.gen ws' ∗ Λ.cells _ _ c.li) ∗ F
    rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
    exact entails_refl _
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, -⟩ := hends
    refine hend ra a' s' h1 h2 h3 h4 ?_
    exact any_absorb hm'
  · obtain ⟨hsa, -, hw, hr, ⟨hwt, hwk⟩, -⟩ := hacc
    exact ⟨hsa.of_grow hc.grow, hc.vacc, hw, hr, hwt, hwk⟩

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

end ConLecheX86.F2.Prove.Walk.Lr.Was
