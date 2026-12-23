import ConLecheX86.Prove.Walk.AbsGoEnds
import ConLecheX86.Prove.Walk.AbsGoModel
import ConLecheX86.F2.Prove.Walk.AbsGoEnds
import ConLecheX86.F2.Prove.Walk.AbsGoModel
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.AbsGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.AbsCode

/-- `AbsP` survives a growth of the store. -/
theorem AbsP.mono {d k : Nat} {st st' : Store} (hwf : st.WF) (hx : Ext st st') (hwf' : st'.WF)
    {key : BitVec 64} {res : BitVec 32} (h : AbsP d k st key res) : AbsP d k st' key res :=
  fun e c he hc hk => StableW.mono (awr_facts d k) (h e c he hc hk) hwf hx hwf'

/-- `Grow2` composes. -/
theorem grow_tr {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
  exact ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩⟩

/-- The ghost values of a recursive visit made from the ghost state `ls`. -/
def AbsArgs.sub {V : Tables2} (x : AbsArgs V) (ls : LS V) : AbsArgs V :=
  ⟨ls.st, ls.img, ls.vi, x.d, x.k, ls.ws, x.wbase, x.gen, x.lim⟩

/-- The entry's ghost state is OK. -/
theorem LS.OK.ofArgs {V : Tables2} {x : AbsArgs V} {S : BitVec 64} (hiok : StoreImgOK2 x.st x.img)
    (hvok : V.ok x.st x.img x.vi) (hvacc : V.acc S x.vi) (hlen : x.ws.length = aWords)
    (hmemo : MemoOK (AbsP x.d x.k x.st) absWalkKind x.gen x.ws) (hst : StampsLe x.gen x.ws) :
    LS.OK x S (LS.ofArgs x) :=
  ⟨hiok, hvok, hvacc, Grow2.refl _, Ext.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩

theorem LS.OK.after_go {V : Tables2} {x : AbsArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {h c r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)}
    (hd : (ls.st.decodeE h).isSome) (hrun : awr x.d x.k h c ls.st = some (r, st'))
    (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img')
    (hlen : ws'.length = aWords) (hmemo : MemoOK (AbsP x.d x.k st') absWalkKind x.gen ws')
    (hst : StampsLe x.gen ws') (hlive : ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen ls.ws x.gen ws') :
    LS.OK x S ⟨st', img', vi', ws'⟩ ∧ (st'.decodeE r).isSome ∧ Ext ls.st st' := by
  have hg := awr_grows x.d x.k h c ls.st r st' hls.img.wf hd hrun
  exact ⟨⟨hok, hvok, hvacc, grow_tr hls.grow hgr, Ext.trans hls.ext hg.2.1, hlen, hmemo, hst,
    fun k hk hne => (hls.live k hk hne).trans (hlive k hk hne)⟩, hg.2.2, hg.2.1⟩

/-- **After a maker call** from the ghost state `ls` (the area untouched): the new ghost state is OK. -/
theorem LS.OK.after_mk {V : Tables2} {x : AbsArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hx : Ext ls.st st') (hok : StoreImgOK2 st' img')
    (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img') :
    LS.OK x S ⟨st', img', vi', ls.ws⟩ :=
  ⟨hok, hvok, hvacc, grow_tr hls.grow hgr, Ext.trans hls.ext hx, hls.len,
    hls.memo.mono (fun _ _ hp => AbsP.mono hls.img.wf hx hok.wf hp), hls.stamps, hls.live⟩

/-- A run of `awrE` (cut or walk) from a decodable handle grows the store and its result decodes. -/
theorem awrE_grows' {d k : Nat} {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE x).isSome) (h : awrE d k x c st = some (r, st1)) :
    st1.WF ∧ Ext st st1 ∧ (st1.decodeE r).isSome :=
  awrE_grows d k hwf hd h

end ConLecheX86.F2.Prove.Walk.AbsGo
