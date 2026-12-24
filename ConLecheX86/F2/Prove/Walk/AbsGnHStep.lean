import ConLecheX86.F2.Prove.Walk.AbsGnHCuts
import ConLecheX86.F2.Prove.Walk.AbsGoStep
import ConLecheX86.F2.Prove.Walk.AbsGnHEnds
import ConLecheX86.F2.Prove.Walk.AbsGoModel
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.AbsGnH
open ConLecheX86.F2.Prove.Walk.AbsGoH (tcut_iff tcut_false tmask_hi awrE_tcut proj_tcut)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.AbsGnHCode
open ConLecheX86.F2.Prove.Walk.AbsGo (AbsP.mono grow_tr awrE_cut awrE_go awr_leaf awr_fvar_in awr_fvar_out awr_app_run awr_lam_run awr_forallE_run awr_letE_run awr_proj_run internE2_self awr_app_same awr_lam_same awr_forallE_same awr_letE_same awr_proj_same node_words fv_bit awrE_grows')

/-- The ghost values of a recursive visit made from the ghost state `ls`. -/
def AbnArgs.sub {V : Tables2} (x : AbnArgs V) (ls : LS V) : AbnArgs V :=
  ⟨⟨ls.st, ls.img, ls.vi, x.d, x.k, ls.ws, x.wbase, x.gen, x.lim⟩, ls.nst⟩

/-- The entry's ghost state is OK. -/
theorem LS.OK.ofArgs {V : Tables2} {x : AbnArgs V} {S : BitVec 64} (hiok : StoreImgOK2 x.st x.img)
    (hvok : V.ok x.st x.img x.vi) (hvacc : V.acc S x.vi) (hlen : x.ws.length = aWords)
    (hmemo : AbnMemo x.d x.k x.st x.gen x.ws x.nst) (hst : StampsLe x.gen x.ws) :
    LS.OK x S (LS.ofArgs x) :=
  ⟨hiok, hvok, hvacc, Grow2.refl _, Ext.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws, rfl⟩

theorem LS.OK.after_go {V : Tables2} {x : AbnArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {h c r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)} {nst' : Wn.NumSt}
    (hd : (ls.st.decodeE h).isSome) (hrun : awrE x.d x.k h c ls.st = some (r, st'))
    (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img')
    (hlen : ws'.length = aWords) (hmemo : AbnMemo x.d x.k st' x.gen ws' nst')
    (hst : StampsLe x.gen ws') (hlive : ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen ls.ws x.gen ws')
    (hfix : fixN nst' = fixN ls.nst) :
    LS.OK x S ⟨st', img', vi', ws', nst'⟩ ∧ (st'.decodeE r).isSome ∧ Ext ls.st st' := by
  have hg := awrE_grows x.d x.k hls.img.wf hd hrun
  exact ⟨⟨hok, hvok, hvacc, grow_tr hls.grow hgr, Ext.trans hls.ext hg.2.1, hlen, hmemo, hst,
    fun k hk hne => (hls.live k hk hne).trans (hlive k hk hne), hfix.trans hls.fix⟩, hg.2.2, hg.2.1⟩

theorem LS.OK.of_sub {V : Tables2} {x : AbnArgs V} {S : BitVec 64} {ls ls' : LS V} (hls : LS.OK x S ls) (h : LS.OK (AbnArgs.sub x ls) S ls') : LS.OK x S ls' :=
  ⟨h.img, h.vok, h.vacc, grow_tr hls.grow h.grow, Ext.trans hls.ext h.ext, h.len, h.memo, h.stamps, fun k hk hne => (hls.live k hk hne).trans (h.live k hk hne), h.fix.trans hls.fix⟩

theorem Full.up [XHost] {V : Tables2} {dd d' : Nat} {x : AbnArgs V} {ls : LS V} {R F : SepProp} {ra ra' : Int64} {t t' : MachineData} {st : MachineState} {h c : Nat}
    (hf : Full d' (AbnArgs.sub x ls) F ra' t' st) (hls : LS.OK x t.regs.r14.toBitVec ls)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) (hh : hOf t' = h) (hc : cOf t' = c)
    (hleft : ∀ stp, AbsLeft x.d x.k h c ls.st stp → AbsLeft x.d x.k (hOf t) (cOf t) x.st stp)
    (hmem : ∀ A : SepProp, (t'.regs.rsp.toBitVec ↦₆₄ ra'.toBitVec) ∗ memRegion (t'.regs.rsp.toBitVec - BitVec.ofNat 64 d') d' ∗ (A ∗ F) ⊢
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (A ∗ R)) : Full dd x R ra t st := by
  obtain ⟨h1, h2, h3, h4, ls', hok, hl, hm⟩ := hf
  rw [h14] at hok
  rw [hh, hc] at hl
  refine ⟨h1, h2.trans h14, h3.trans h15, h4, ls', hls.of_sub hok, hleft _ hl, Satisfies.mono ?_ hm⟩
  have e : LSCells (AbnArgs.sub x ls) t' ls' = LSCells x t ls' := by unfold LSCells; rw [h14, h15]; rfl
  rw [e]; exact hmem _

/-- **After a maker call** from the ghost state `ls` (the area untouched): the new ghost state is OK. -/
theorem LS.OK.after_mk {V : Tables2} {x : AbnArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hx : Ext ls.st st') (hok : StoreImgOK2 st' img')
    (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img') :
    LS.OK x S ⟨st', img', vi', ls.ws, ls.nst⟩ :=
  ⟨hok, hvok, hvacc, grow_tr hls.grow hgr, Ext.trans hls.ext hx, hls.len,
    hls.memo.ext hls.img.wf hx hok.wf, hls.stamps, hls.live, hls.fix⟩

/-- A run of `awrE` (cut or walk) from a decodable handle grows the store and its result decodes. -/
theorem awrE_grows' {d k : Nat} {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE x).isSome) (h : awrE d k x c st = some (r, st1)) :
    st1.WF ∧ Ext st st1 ∧ (st1.decodeE r).isSome :=
  awrE_grows d k hwf hd h

end ConLecheX86.F2.Prove.Walk.AbsGnH
