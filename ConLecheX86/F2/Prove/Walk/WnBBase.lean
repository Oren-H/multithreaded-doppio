import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.F2.Prove.Walk.WnBCuts
import ConLecheX86.F2.Prove.Walk.WnBC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.B
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

/-- **A recursive call of `inst_rev_go_b` on a child, from the compound frame** (five words below the return
cell, the room `dd - 40` in one piece; the callee's reservation `dd - 48`): the callee's post opened into the
next stage. -/
theorem kid_call [XHost] {V : Tables2} {dm dd : Nat} (ih : GoBBelow V dm dd)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_go_b").toBitVec)
    (h48 : 48 ≤ dd) (hdd : dd < 2 ^ 64)
    (hcl : ClassRoom dm (dd - 48) (s.regs.rsp.toBitVec - 8).toNat c.img.us s.regs.rdi.toBitVec.toNat)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
      (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 48)).args (kidArgs x c E) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 48)).acc (kidArgs x c E) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hway : ∀ (s' : MachineState) (c' : St V), s'.pc = Kraken.Labels.label! "wk_back" → s'.data.regs.r14 = s.regs.r14 → s'.data.regs.r15 = s.regs.r15 → s'.data.df = false →
      StOK (kidArgs x c E) s.regs.r14.toBitVec c' → Left x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat c.st c'.st →
      (s'.data.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗ (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c' ∗ F)) → Ex s'.pc s'.data)
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : MemN),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.r x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
        (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine ConLecheX86.F2.Prove.Walk.Whole.wpS_callW (x := kidArgs x c E) (D := dd - 40) (F := F) htgt (ih (dd - 48) (by lia)) (by lia)
    (by lia) hmem hal hdf ⟨hargs, hcl⟩ ?_ ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open4 (fun st' img' vi' ws' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl'⟩ := hφ
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'
  · intro m ra st hb
    obtain ⟨h1, h2, h3, h4, c', hc', hl, hm'⟩ := hb
    refine hway st c' h1 h2 h3 h4 hc' hl ?_
    have hr : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    rw [hr] at hm'
    exact Satisfies.mono (room_back (by lia) (by lia)) hm'

theorem kid_call3 [XHost] {V : Tables2} {dm dd : Nat} {e : Int64} (ih : ∀ dd', dd' < dd → ConLecheX86.F2.Prove.Walk.Whole.MeetsW (goBC V dm dd') (Back dd') dd' e)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      e.toBitVec)
    (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64)
    (hcl : ClassRoom dm (dd - 32) (s.regs.rsp.toBitVec - 8).toNat c.img.us s.regs.rdi.toBitVec.toNat)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
      (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 32)).args (kidArgs x c E) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 32)).acc (kidArgs x c E) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 32) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hway : ∀ (s' : MachineState) (c' : St V), s'.pc = Kraken.Labels.label! "wk_back" → s'.data.regs.r14 = s.regs.r14 → s'.data.regs.r15 = s.regs.r15 → s'.data.df = false →
      StOK (kidArgs x c E) s.regs.r14.toBitVec c' → Left x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat c.st c'.st →
      (s'.data.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗ (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c' ∗ F)) → Ex s'.pc s'.data)
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : MemN),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.r x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
        (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine ConLecheX86.F2.Prove.Walk.Whole.wpS_callW (x := kidArgs x c E) (D := dd - 24) (F := F) htgt (ih (dd - 32) (by lia)) (by lia)
    (by lia) hmem hal hdf ⟨hargs, hcl⟩ ?_ ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open4 (fun st' img' vi' ws' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl'⟩ := hφ
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'
  · intro m ra st hb
    obtain ⟨h1, h2, h3, h4, c', hc', hl, hm'⟩ := hb
    refine hway st c' h1 h2 h3 h4 hc' hl ?_
    have hr : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    rw [hr] at hm'
    exact Satisfies.mono (room_back (by lia) (by lia)) hm'

/-- **A recursive call of `inst_rev_go_b` on a body child, from the compound frame**: as `kid_call`, the cell 3840
holding `cw` before and after the call. -/
theorem kid_callB [XHost] {V : Tables2} {dm dd : Nat} (ih : GoBBelow V dm dd)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {cw : BitVec 64} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_go_b").toBitVec)
    (h48 : 48 ≤ dd) (hdd : dd < 2 ^ 64)
    (hcl : ClassRoom dm (dd - 48) (s.regs.rsp.toBitVec - 8).toNat c.img.us s.regs.rdi.toBitVec.toNat)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
      (cellsAtW x s.regs.r15.toBitVec s.regs.r14.toBitVec c cw ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 48)).args (kidArgsW x c E cw) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 48)).acc (kidArgsW x c E cw) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hway : ∀ (s' : MachineState) (c' : St V), s'.pc = Kraken.Labels.label! "wk_back" → s'.data.regs.r14 = s.regs.r14 → s'.data.regs.r15 = s.regs.r15 → s'.data.df = false →
      StOK (kidArgsW x c E cw) s.regs.r14.toBitVec c' → Left x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat c.st c'.st →
      (s'.data.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗ (cellsAtW x s.regs.r15.toBitVec s.regs.r14.toBitVec c' cw ∗ F)) → Ex s'.pc s'.data)
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : MemN),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.r x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
        (cellsAtW x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ cw ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine ConLecheX86.F2.Prove.Walk.Whole.wpS_callW (x := kidArgsW x c E cw) (D := dd - 40) (F := F) htgt (ih (dd - 48) (by lia)) (by lia)
    (by lia) hmem hal hdf ⟨hargs, hcl⟩ ?_ ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open4 (fun st' img' vi' ws' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl'⟩ := hφ
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'
  · intro m ra st hb
    obtain ⟨h1, h2, h3, h4, c', hc', hl, hm'⟩ := hb
    refine hway st c' h1 h2 h3 h4 hc' hl ?_
    have hr : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
    rw [hr] at hm'
    exact Satisfies.mono (room_back (by lia) (by lia)) hm'

/-- The state with the key and the slot's address pushed. -/
def Saved2 [XHost] {V : Tables2} (_ : GoMArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ 48 ≤ t.regs.rsp.toBitVec.toNat

set_option maxHeartbeats 4000000 in
/-- **The two pushes**: `GoN.wpS_look` without the look; the room is the class's. -/
theorem wpS_two [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp}
    {ra : BitVec 64} {t s : MachineData} (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat) (hh : Head x t s)
    (h : ∀ s' : MachineData, Saved2 x t s' → wpS rest Q E s' (Satisfies (GoM.frame2 t.regs.rsp.toBitVec ra (keyOf x t) (slotAddr x t) dd ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R)))) :
    wpS (⸨prog|
      pushq %rdx
      pushq %rcx⸩ ++ rest) Q E s (Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R))) := by
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩ := hh
  have hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.2
  have hdd48 : 48 + dm ≤ dd := hfr.1
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by have := hfr.2; lia
  rw [← hsp]
  show wpS (_ :: _ :: rest) Q E s (Satisfies _)
  xstep 2
  refine wpS_conseq (fun m' hm' => ?_) (h _ ⟨by rw [hsp], hsaved, hdf, hkept, hdi, hsi, hr48⟩)
  rw [hdx, hcx, hsp, show dd - 8 - 8 = dd - 16 by lia] at hm'
  simp only [GoM.frame2]
  xsep hm'

end ConLecheX86.F2.Prove.Walk.GoN.B
