import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.F2.Prove.Walk.WasNDefs
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.Hand.Memo.TagByte
import ConLecheX86.F2.Prove.Walk.WasNCuts
import ConLecheX86.F2.Gen.OpenIf
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoN.Was
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (Kid grow_trans)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.GoM
open_if_ns ConLecheX86.F2.Prove.Walk

/-- The exhausted end (the guard, or a callee's), the caller's frame kept. -/
theorem go_exh [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {A : SepProp} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ R) :
    Post V dm dd x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨rfl, h14, h15, hdf, hkept⟩, Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm⟩

/-- A return: the result and the stage reached, the grant whole again. -/
theorem go_ret [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hdd : dd < 2 ^ 64) (c : St V) {v : BitVec 64}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : Run x t st.regs.rax.toBitVec.toNat c.st) (hc : StOK x t.regs.r14.toBitVec c)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ v) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R)) :
    Post V dm dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right c.st (Entails.sepExists_right c.img (Entails.sepExists_right c.vi
    (Entails.sepExists_right c.ws (SepProp.pure_intro
      ⟨hrun, hc.ok, hc.vok, hc.vacc, hc.grow, hc.wlen, hc.memo, hc.stamps⟩))))

/-! ## The stages -/

/-- The entry's stage. -/
theorem StOK.init [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64}
    (hx : (goMC V dm true dd).args x t) (hva : V.acc S x.vi) : StOK x S (St.init x) := by
  obtain ⟨hok, hvok, hAD, -, -, -, -, -, -, -, -, hwl, -, hmi1, hmi2, hsl, -, -, -⟩ := hx
  exact ⟨hok, hvok, hva, Grow2.refl _, hwl, hmi2 (hmi1 rfl), hsl, Ext.refl _, hAD⟩

/-! ## A recursive call of the walk from the compound frame -/

/-- The callee's arguments at a stage. Its `r13` is the caller's: the cut's fact at the call, or the saved registers'. -/
theorem kid_args [XHost] {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData} {S : BitVec 64}
    {c : St V} {E : Expr} (hx : (goMC V dm true dd).args x t) (hc : StOK x S c)
    (hlp : Bnd x.r (t.regs.rbp.toBitVec.toNat + x.b) E) (hbp' : t'.regs.rbp = t.regs.rbp) (hdi : t'.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : c.st.decodeE t'.regs.rdi.toBitVec.toNat = some E)
    (hsi : t'.regs.rbp.toBitVec.toNat < satLbr)
    (hcut : lbrCut c.st t'.regs.rdi.toBitVec.toNat t'.regs.rbp.toBitVec.toNat = false)
    (hrsp : x.lim.toNat ≤ t'.regs.rsp.toBitVec.toNat → t'.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (h13 : t'.regs.r13 = t.regs.r13 := by first | assumption | exact h13 | exact hsaved.2.2.2.1 | (simp only [callEntry, MachineData.noMem]; assumption)) :
    (goMC V dm true dd').args (kidArgs x c E) t' := by
  obtain ⟨-, -, hAD, hkn, hk16, hc48, htop, -, -, -, -, -, hwb, -, -, -, hlim, -, hr13, hr⟩ := hx
  exact ⟨hc.ok, hc.vok, hc.args, hkn, hk16,
    fun _ => trivial,
    htop, hdi, hdec, hsi, hcut, hc.wlen, hwb, fun _ => rfl, fun _ => hc.memo, hc.stamps, hlim, hrsp,
    fun h => by rw [h13, hbp']; exact hr13 h, ⟨by rw [hbp']; exact hlp, hr.1.2⟩, hr.2.ext hAD hc.ext⟩

/-- The callee's access facts at a stage. -/
theorem kid_acc [XHost] {V : Tables2} {dm dd dd' : Nat} {memo : Bool} {x : GoMArgs V} {t t' : MachineData}
    {c : St V} {E : Expr} (hx : (goMC V dm true dd).acc x t) (hc : StOK x t.regs.r14.toBitVec c)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) :
    (goMC V dm memo dd').acc (kidArgs x c E) t' := by
  obtain ⟨hsa, -, hw, hr, hwn⟩ := hx
  refine ⟨?_, ?_, hw, hr, by rw [h14]; exact hwn⟩
  · show StoreAcc2 t'.regs.r15.toBitVec t'.regs.r14.toBitVec c.img
    rw [h14, h15]; exact hsa.of_grow hc.grow
  · show V.acc t'.regs.r14.toBitVec c.vi
    rw [h14]; exact hc.vacc

theorem kid_call [XHost] {V : Tables2} {dm dd : Nat} (ih : GoBelow V dm dd)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_was_n").toBitVec)
    (h48 : 48 ≤ dd) (hdd : dd < 2 ^ 64)
    (hrm : dm ≤ dd - 48 ∧ dm ≤ (s.regs.rsp.toBitVec - 8).toNat)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
      (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 48)).args (kidArgs x c E) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 48)).acc (kidArgs x c E) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : MemN),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.r x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
        (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := kidArgs x c E) (D := dd - 40) (F := F) htgt (ih (dd - 48) (by lia)) (by lia)
    (by lia) hmem hal hdf ⟨hargs, hrm⟩ ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open4 (fun st' img' vi' ws' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl'⟩ := hφ
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

theorem kid_call3 [XHost] {V : Tables2} {dm dd : Nat} {e : Int64} (ih : ∀ dd', dd' < dd → (goRC V dm dd').Meets dd' e)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      e.toBitVec)
    (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64)
    (hrm : dm ≤ dd - 32 ∧ dm ≤ (s.regs.rsp.toBitVec - 8).toNat)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
      (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 32)).args (kidArgs x c E) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 32)).acc (kidArgs x c E) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 32) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : MemN),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.r x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
        (cellsAt x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := kidArgs x c E) (D := dd - 24) (F := F) htgt (ih (dd - 32) (by lia)) (by lia)
    (by lia) hmem hal hdf ⟨hargs, hrm⟩ ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open4 (fun st' img' vi' ws' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl'⟩ := hφ
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

def cellsAtW {V : Tables2} (x : GoMArgs V) (B S : BitVec 64) (c : St V) (_ : BitVec 64) : SepProp := cellsAt x B S c

/-- The callee's arguments on a body child. -/
theorem kid_argsB [XHost] {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData} {S : BitVec 64}
    {c : St V} {E : Expr} {cw : BitVec 64} (hx : (goMC V dm true dd).args x t) (hc : StOK x S c)
    (hlp : Bnd x.r (t'.regs.rbp.toBitVec.toNat + x.b) E) (hdi : t'.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : c.st.decodeE t'.regs.rdi.toBitVec.toNat = some E)
    (hsi : t'.regs.rbp.toBitVec.toNat < satLbr)
    (hcut : lbrCut c.st t'.regs.rdi.toBitVec.toNat t'.regs.rbp.toBitVec.toNat = false)
    (hrsp : x.lim.toNat ≤ t'.regs.rsp.toBitVec.toNat → t'.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (h13 : t'.regs.r13.toBitVec = keyN 0 t'.regs.rbp.toBitVec.toNat x.gen.toNat) :
    (goMC V dm true dd').args (kidArgsW x c E cw) t' := by
  obtain ⟨-, -, hAD, hkn, hk16, hc48, htop, -, -, -, -, -, hwb, -, -, -, hlim, -, hr13, hr⟩ := hx
  exact ⟨hc.ok, hc.vok, hc.args, hkn, hk16, fun _ => trivial, htop, hdi, hdec, hsi, hcut, hc.wlen, hwb, fun _ => rfl, fun _ => hc.memo, hc.stamps, hlim, hrsp,
    fun _ => h13, ⟨hlp, hr.1.2⟩, hr.2.ext hAD hc.ext⟩

theorem kid_accW [XHost] {V : Tables2} {dm dd dd' : Nat} {memo : Bool} {x : GoMArgs V} {t t' : MachineData}
    {c : St V} {E : Expr} {cw : BitVec 64} (hx : (goMC V dm true dd).acc x t) (hc : StOK x t.regs.r14.toBitVec c)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) :
    (goMC V dm memo dd').acc (kidArgsW x c E cw) t' :=
  kid_acc (dd' := dd') (memo := memo) (E := E) hx hc h14 h15

theorem kid_callB [XHost] {V : Tables2} {dm dd : Nat} (ih : GoBelow V dm dd)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {cw : BitVec 64} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_was_n").toBitVec)
    (h48 : 48 ≤ dd) (hdd : dd < 2 ^ 64)
    (hrm : dm ≤ dd - 48 ∧ dm ≤ (s.regs.rsp.toBitVec - 8).toNat)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
      (cellsAtW x s.regs.r15.toBitVec s.regs.r14.toBitVec c cw ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goMC V dm true (dd - 48)).args (kidArgsW x c E cw) (callEntry s 0).noMem)
    (hacc : (goMC V dm true (dd - 48)).acc (kidArgsW x c E cw) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : MemN),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.r x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
        (cellsAtW x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ cw ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := kidArgsW x c E cw) (D := dd - 40) (F := F) htgt (ih (dd - 48) (by lia)) (by lia)
    (by lia) hmem hal hdf ⟨hargs, hrm⟩ ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open4 (fun st' img' vi' ws' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl'⟩ := hφ
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

/-! ## A hot maker (`binC`: st_mk_app, st_mk_lam, st_mk_pi) from the compound frame -/

/-! ## A bound variable read inline -/

end ConLecheX86.F2.Prove.Walk.GoN.Was
