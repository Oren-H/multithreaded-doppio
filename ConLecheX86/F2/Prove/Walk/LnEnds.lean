import ConLecheX86.F2.Prove.Walk.LnCuts
import ConLecheX86.F2.Prove.Walk.LiftGoEnds
import ConLecheX86.F2.Prove.Walk.LiftGoStep
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Ln
export ConLecheX86.F2.Prove.Walk.LiftGo (node_words range_half edge_depth edge_cut edge_known lwE_grows' lwE_cut lwE_go lw_leaf lw_bvar lw_app_run lw_lam_run lw_forallE_run lw_letE_run lw_proj_run lwE_edge edge_bvar edge_app edge_lam edge_forallE edge_letE edge_proj edge_self)
open_if_ns ConLecheX86.Prove.Walk.LiftGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo

open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost]

/-- The ghost values of a recursive visit made from the ghost state `ls`. -/
def LnArgs.sub {V : Tables2} (x : LnArgs V) (ls : LS V) : LnArgs V :=
  ⟨ls.st, ls.img, ls.vi, x.amount, ls.nst, x.pl, x.lim⟩

omit [XHost] in
/-- The entry's ghost state is OK. -/
theorem LS.OK.ofArgs {V : Tables2} {x : LnArgs V} {S : BitVec 64} (hiok : StoreImgOK2 x.st x.img)
    (hvok : V.ok x.st x.img x.vi) (hvacc : V.acc S x.vi) (hmemo : LnMemo x.amount x.st x.nst x.nst) : LS.OK x S (LS.ofArgs x) :=
  ⟨hiok, hvok, hvacc, Grow2.refl _, Ext.refl _, hmemo⟩

omit [XHost] in
theorem LS.OK.after_go {V : Tables2} {x : LnArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {h c r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {nst' : Wn.NumSt}
    (hd : (ls.st.decodeE h).isSome) (hrun : lw x.amount h c ls.st = some (r, st'))
    (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img')
    (hmemo : LnMemo x.amount st' ls.nst nst') :
    LS.OK x S ⟨st', img', vi', nst'⟩ ∧ (st'.decodeE r).isSome ∧ Ext ls.st st' := by
  have hg := lw_grows x.amount h c ls.st r st' hls.img.wf hd hrun
  exact ⟨⟨hok, hvok, hvacc, ConLecheX86.Prove.Store.Grow2.comp hls.grow hgr, Ext.trans hls.ext hg.2.1, hls.memo.trans hmemo⟩, hg.2.2, hg.2.1⟩

omit [XHost] in
theorem LS.OK.after_mk {V : Tables2} {x : LnArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hx : Ext ls.st st') (hok : StoreImgOK2 st' img')
    (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img') :
    LS.OK x S ⟨st', img', vi', ls.nst⟩ :=
  ⟨hok, hvok, hvacc, ConLecheX86.Prove.Store.Grow2.comp hls.grow hgr, Ext.trans hls.ext hx, hls.memo.mono hls.img.wf hx hok.wf⟩

omit [XHost] in
theorem LS.OK.after_edge {V : Tables2} {x : LnArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {nst' : Wn.NumSt} (hmemo : LnMemo x.amount ls.st ls.nst nst') : LS.OK x S ⟨ls.st, ls.img, ls.vi, nst'⟩ :=
  ⟨hls.img, hls.vok, hls.vacc, hls.grow, hls.ext, hls.memo.trans hmemo⟩

theorem go_end {V : Tables2} {mk dd : Nat} {x : LnArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    LnPost V mk dd x R ra t ⟨st, a⟩ :=
  Or.inl <| Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

theorem post_of {V : Tables2} {mk dd : Nat} {x : LnArgs V} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (nst' : Wn.NumSt)
    (hp : lw x.amount t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      LnMemo x.amount st' x.nst nst') :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LnCells t.regs.r14.toBitVec x.lim nst') ⊢ (lnGoC V mk dd).post x t.noMem st.noMem :=
  Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right nst' (SepProp.pure_intro hp))))

theorem go_ret {V : Tables2} {mk dd : Nat} {x : LnArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((lnGoC V mk dd).post x t.noMem st.noMem ∗ R))) :
    LnPost V mk dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl <| Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

def Five (r a b c d e : BitVec 64) : SepProp := ((r - 8#64) ↦₆₄ a) ∗ ((r - 16#64) ↦₆₄ b) ∗ ((r - 24#64) ↦₆₄ c) ∗ ((r - 32#64) ↦₆₄ d) ∗ ((r - 40#64) ↦₆₄ e)

theorem kid_way {V : Tables2} {dd : Nat} {x : LnArgs V} {ls : LS V} {R F : SepProp} {ra ra' : Int64} {t s : MachineData} {m : DataMem} {st : MachineState}
    (hw : LnWay (dd - 48) (LnArgs.sub x ls) F ra' (callEntry { s with dmem := m } ra') st) (hls : LS.OK x t.regs.r14.toBitVec ls) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64) (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) {a b c d e : BitVec 64}
    (hF : F ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Five t.regs.rsp.toBitVec a b c d e ∗ R))
    (hup : ∀ stp, LnLeft x.amount s.regs.rdi.toBitVec.toNat s.regs.rsi.toBitVec.toNat ls.st stp → LnLeft x.amount (hOf t) (cOf t) x.st stp) : LnWay dd x R ra t st := by
  obtain ⟨h1, h2, h3, h4, ls', hok, hl, hm⟩ := hw
  have e14 : (callEntry { s with dmem := m } ra').regs.r14 = t.regs.r14 := h14
  have e15 : (callEntry { s with dmem := m } ra').regs.r15 = t.regs.r15 := h15
  have ersp : (callEntry { s with dmem := m } ra').regs.rsp.toBitVec = t.regs.rsp.toBitVec - 48#64 := by
    rw [callEntry_rsp]
    show s.regs.rsp.toBitVec - 8 = _
    rw [hsp, BitVec.sub_sub]; rfl
  rw [e14] at hok h2
  rw [e15] at h3
  refine ⟨h1, h2, h3, h4, ls', ⟨hok.img, hok.vok, hok.vacc, ConLecheX86.Prove.Store.Grow2.comp hls.grow hok.grow, Ext.trans hls.ext hok.ext, hls.memo.trans hok.memo⟩, hup _ hl, ?_⟩
  rw [ersp] at hm
  have ec : LSCells (LnArgs.sub x ls) (callEntry { s with dmem := m } ra') ls' = LSCells x t ls' := by
    unfold LSCells; rw [e14, e15]; rfl
  rw [ec] at hm
  exact Satisfies.mono (entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hF))) (Whole.area48 h48 hd)) hm

theorem edge_way {V : Tables2} {dd : Nat} {x : LnArgs V} {ls : LS V} {R F : SepProp} {ra ra' : Int64} {t s : MachineData} {m : DataMem} {st : MachineState}
    (hw : LnEWay (dd - 48) ⟨ls.st, ls.img, x.amount, ls.nst, x.pl, x.lim⟩ F ra' (callEntry { s with dmem := m } ra') st) (hls : LS.OK x t.regs.r14.toBitVec ls) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64) (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) {a b c d e : BitVec 64}
    (hF : F ⊢ V.cells t.regs.r14.toBitVec ls.vi ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Five t.regs.rsp.toBitVec a b c d e ∗ R)))
    (hup : LnLeft x.amount (hOf t) (cOf t) x.st ls.st) : LnWay dd x R ra t st := by
  obtain ⟨h1, h2, h3, h4, nst', hmemo, hm⟩ := hw
  have e14 : (callEntry { s with dmem := m } ra').regs.r14 = t.regs.r14 := h14
  have e15 : (callEntry { s with dmem := m } ra').regs.r15 = t.regs.r15 := h15
  have ersp : (callEntry { s with dmem := m } ra').regs.rsp.toBitVec = t.regs.rsp.toBitVec - 48#64 := by
    rw [callEntry_rsp]
    show s.regs.rsp.toBitVec - 8 = _
    rw [hsp, BitVec.sub_sub]; rfl
  rw [e14] at h2 hm
  rw [e15] at h3 hm
  refine ⟨h1, h2, h3, h4, ⟨ls.st, ls.img, ls.vi, nst'⟩, hls.after_edge hmemo, hup, ?_⟩
  rw [ersp] at hm
  refine Satisfies.mono (entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hF))) (entails_trans (Entails.of_eq ?_) (Whole.area48 h48 hd (r := t.regs.rsp.toBitVec) (ra := ra.toBitVec) (ra' := ra'.toBitVec) (a := a) (b := b) (c := c) (d := d) (e := e) (C := LSCells x t ⟨ls.st, ls.img, ls.vi, nst'⟩) (R := R)))) hm
  unfold LSCells
  dsimp only
  generalize V.cells t.regs.r14.toBitVec ls.vi = W
  generalize StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img = A
  generalize LnCells t.regs.r14.toBitVec x.lim nst' = B
  unfold Five
  ac_rfl

end ConLecheX86.F2.Prove.Walk.Ln
