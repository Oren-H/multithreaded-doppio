import ConLecheX86.F2.Prove.Walk.CtxGoCuts
import ConLecheX86.F2.Prove.Walk.CtxGoC
import ConLecheX86.Prove.Walk.AbsGoEnds
import ConLecheX86.Prove.Walk.AbsGoModel
import ConLecheX86.F2.Prove.Walk.CtxGoEnds
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.CtxGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxCode

/-- `ClP` survives a growth of the store. -/
theorem ClP.mono {d : Nat} {vs : List Handle} {st st' : Store} (hwf : st.WF) (hx : Ext st st') (hwf' : st'.WF)
    {key : BitVec 64} {res : BitVec 32} (h : ClP d vs st key res) : ClP d vs st' key res :=
  fun e c he hc hk => StableW.mono (cl_facts d vs) (h e c he hc hk) hwf hx hwf'

/-- The ghost values of a recursive visit made from the ghost state `ls`. -/
def CtxArgs.sub {V : Tables2} (x : CtxArgs V) (ls : LS V) : CtxArgs V :=
  ⟨ls.st, ls.img, ls.vi, x.d, x.vs, ls.ws, x.wbase, x.gen, x.lim, x.b, x.bi, x.low, x.cw, x.opened, x.lows, ls.pw⟩

/-- The places are right for a part `e` of the term `h`, at every ghost state reached; under a binder of `h` one more is passed. -/
theorem _root_.ConLecheX86.F2.Prove.Walk.Nest.sub [XHost] {V : Tables2} {x : CtxArgs V} {S S' : BitVec 64} {h c c' e : Nat} {ls : LS V} (hn : Nest x S h c) (hls : LS.OK x S' ls) {v : NodeE}
    (hv : x.b.viewE? h = some v) (hm : e ∈ (Node.e v).kids) (he : (x.b.decodeE e).isSome) (hc : c' ≤ c + 1) : Nest (CtxArgs.sub x ls) S e c' := by
  have h3 := kid3 hn.bok.wf2 hv hm he
  have h4 := hn.deep
  exact ⟨hn.bok, hn.ext.trans hls.ext, grow_tr hn.grow hls.grow, he, hn.low, hn.len, hn.rd, hn.places, by lia, by
    show ConLecheX86.F2.Prove.Ctx.CtxTab x.b x.opened x.lows ls.pw.top x.cw
    rw [PW.top_of hls.ptop]; exact hn.ctab, hn.cpl, hn.opn, hls.plc, hn.pacc, hn.wacc⟩

/-- `cmpl 3680(%r14), %edi; jb`: the part is below the number. -/
theorem low_lt {u low : BitVec 32} {e : Nat} (hr : (BitVec.setWidth 64 u).toNat = e) (h : u.ult low = true) : e < low.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq] at h
  rw [← hr, BitVec.toNat_setWidth]
  have := u.isLt
  lia

/-- The entry's ghost state is OK. -/
theorem LS.OK.ofArgs {V : Tables2} {x : CtxArgs V} {S : BitVec 64} (hiok : StoreImgOK2 x.st x.img)
    (hvok : V.ok x.st x.img x.vi) (hvacc : V.acc S x.vi) (hlen : x.ws.length = aWords)
    (hmemo : MemoOK (ClP x.d x.vs x.st) absWalkKind x.gen x.ws) (hst : StampsLe x.gen x.ws) (hplc : PwOK x.st x.opened x.pw) :
    LS.OK x S (LS.ofArgs x) :=
  ⟨hiok, hvok, hvacc, Grow2.refl _, Ext.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws, rfl, hplc⟩

theorem LS.OK.after_go {V : Tables2} {x : CtxArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {h c r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : List (BitVec 64)} {pw' : PW}
    (hd : (ls.st.decodeE h).isSome) (hrun : clGoF2 x.d x.vs h c ls.st = some (r, st'))
    (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img')
    (hlen : ws'.length = aWords) (hmemo : MemoOK (ClP x.d x.vs st') absWalkKind x.gen ws')
    (hst : StampsLe x.gen ws') (hlive : ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen ls.ws x.gen ws') (hpt : pw'.fix = ls.pw.fix) (hpp : PwOK st' x.opened pw') :
    LS.OK x S ⟨st', img', vi', ws', pw'⟩ ∧ (st'.decodeE r).isSome ∧ Ext ls.st st' := by
  have hg := cl_grows x.d x.vs h c ls.st r st' hls.img.wf hd hrun
  exact ⟨⟨hok, hvok, hvacc, grow_tr hls.grow hgr, Ext.trans hls.ext hg.2.1, hlen, hmemo, hst,
    fun k hk hne => (hls.live k hk hne).trans (hlive k hk hne), hpt.trans hls.ptop, hpp⟩, hg.2.2, hg.2.1⟩

/-- **After a maker call** from the ghost state `ls` (the area untouched): the new ghost state is OK. -/
theorem LS.OK.after_mk {V : Tables2} {x : CtxArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hx : Ext ls.st st') (hok : StoreImgOK2 st' img')
    (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img') :
    LS.OK x S ⟨st', img', vi', ls.ws, ls.pw⟩ :=
  ⟨hok, hvok, hvacc, grow_tr hls.grow hgr, Ext.trans hls.ext hx, hls.len,
    hls.memo.mono (fun _ _ hp => ClP.mono hls.img.wf hx hok.wf hp), hls.stamps, hls.live, hls.ptop, hls.plc.ext hls.img.wf hok.wf hx⟩

/-- A run of `clEnterF2` (cut or walk) from a decodable handle grows the store and its result decodes. -/
theorem clE_grows' {d : Nat} {vs : List Handle} {x : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hd : (st.decodeE x).isSome) (h : clEnterF2 d vs x c st = some (r, st1)) :
    st1.WF ∧ Ext st st1 ∧ (st1.decodeE r).isSome :=
  clE_grows d vs hwf hd h

end ConLecheX86.F2.Prove.Walk.CtxGo
