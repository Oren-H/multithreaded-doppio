import ConLecheX86.F2.Prove.Walk.LiftGoEnds
import ConLecheX86.F2.Prove.Walk.LiftGoModel
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.Prove.Walk.LiftGoEnds
import ConLecheX86.Prove.Walk.LiftGoModel

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk

/-- `Grow` composes. -/
theorem grow_tr {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
  exact ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩⟩

/-- The ghost values of a recursive visit made from the ghost state `ls`. -/
def LiftArgs.sub {V : Tables2} (x : LiftArgs V) (ls : LS V) : LiftArgs V :=
  ⟨ls.st, ls.img, ls.vi, x.amount, ls.ws, x.wbase, x.gen, x.lim⟩

/-- The entry's ghost state is OK. -/
theorem LS.OK.ofArgs {V : Tables2} {x : LiftArgs V} {S : BitVec 64} (hiok : StoreImgOK2 x.st x.img)
    (hvok : V.ok x.st x.img x.vi) (hvacc : V.acc S x.vi) (hlen : x.ws.length = aWords)
    (hmemo : MemoOK (LiftP x.amount x.st) liftKind x.gen x.ws) (hst : StampsLe x.gen x.ws) :
    LS.OK x S (LS.ofArgs x) :=
  ⟨hiok, hvok, hvacc, Grow2.refl _, Ext.refl _, hlen, hmemo, hst, fun k _ _ => LiveKept.refl k x.gen x.ws⟩

theorem LS.OK.after_go {V : Tables2} {x : LiftArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {h c r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)}
    (hd : (ls.st.decodeE h).isSome) (hrun : lw x.amount h c ls.st = some (r, st'))
    (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img')
    (hlen : ws'.length = aWords) (hmemo : MemoOK (LiftP x.amount st') liftKind x.gen ws')
    (hst : StampsLe x.gen ws') (hlive : ∀ k, k < 16 → k ≠ liftKind → LiveKept k x.gen ls.ws x.gen ws') :
    LS.OK x S ⟨st', img', vi', ws'⟩ ∧ (st'.decodeE r).isSome ∧ Ext ls.st st' := by
  have hg := lw_grows x.amount h c ls.st r st' hls.img.wf hd hrun
  exact ⟨⟨hok, hvok, hvacc, grow_tr hls.grow hgr, Ext.trans hls.ext hg.2.1, hlen, hmemo, hst,
    fun k hk hne => (hls.live k hk hne).trans (hlive k hk hne)⟩, hg.2.2, hg.2.1⟩

/-- **After a maker call** from the ghost state `ls` (the area untouched): the new ghost state is OK. -/
theorem LS.OK.after_mk {V : Tables2} {x : LiftArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hx : Ext ls.st st') (hok : StoreImgOK2 st' img')
    (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img') :
    LS.OK x S ⟨st', img', vi', ls.ws⟩ :=
  ⟨hok, hvok, hvacc, grow_tr hls.grow hgr, Ext.trans hls.ext hx, hls.len,
    hls.memo.mono (fun _ _ hp => LiftP.mono hls.img.wf hx hok.wf hp), hls.stamps, hls.live⟩

/-- **After the question at the depth `satLbr`** from the ghost state `ls` (only slots of kind 3 written): the new ghost state is OK. -/
theorem LS.OK.after_edge {V : Tables2} {x : LiftArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {ws' : List (BitVec 64)} (hlen : ws'.length = aWords) (hmemo : MemoOK (LiftP x.amount ls.st) liftKind x.gen ws')
    (hst : StampsLe x.gen ws') (hlive : ∀ k, k < 16 → k ≠ liftKind → LiveKept k x.gen ls.ws x.gen ws') :
    LS.OK x S ⟨ls.st, ls.img, ls.vi, ws'⟩ :=
  ⟨hls.img, hls.vok, hls.vacc, hls.grow, hls.ext, hlen, hmemo, hst,
    fun k hk hne => (hls.live k hk hne).trans (hlive k hk hne)⟩

/-- The body's depth when `cmpq $65535, %rsi; jae` is taken: the saturation. -/
theorem edge_depth {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : c < satLbr)
    (h : BitVec.ult (r + 1#64) 65535#64 = false) : c + 1 = satLbr := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  unfold satLbr at *
  omega

/-- A body whose stored range is not the saturation is cut at the depth `satLbr`. -/
theorem edge_cut {st : Store} {b : Handle} (hlt : st.lbr b < 2 ^ 16) (hne : st.lbr b ≠ satLbr) :
    lbrCut st b satLbr = true := by
  unfold lbrCut; unfold satLbr at *
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- `cmpl $65535, %eax` on a stored range, not equal: the range is known. -/
theorem edge_known {X : BitVec 32} {n : Nat} (hX : (BitVec.setWidth 64 X).toNat = n) (h : (X == 65535#32) = false) :
    n ≠ satLbr := by
  intro he
  simp only [beq_eq_false_iff_ne, ne_eq] at h
  refine h (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_setWidth] at hX
  have := X.isLt
  unfold satLbr at he
  simp only [BitVec.toNat_ofNat]
  omega

/-- A run of `lwE` (cut or walk) from a decodable handle grows the store and its result decodes. -/
theorem lwE_grows' {amount : Nat} {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE x).isSome) (h : lwE amount x c st = some (r, st1)) :
    st1.WF ∧ Ext st st1 ∧ (st1.decodeE r).isSome :=
  lwE_grows amount hwf hd h

end ConLecheX86.F2.Prove.Walk.LiftGo
