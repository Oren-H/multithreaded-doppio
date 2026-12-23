import ConLecheX86.Prove.F5.InstLiftGoRBvar
import ConLecheX86.F2.Prove.F5.InstLiftGoRBvar

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

theorem il_grow_tr {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
  exact ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩⟩

/-- The ghost values of a recursive visit made from the ghost state `ls`: its store, image, tables, area and
generation; the area base, stack limit and range cells of the call. -/
def GoArgs.sub {V : Tables2} (x : GoArgs V) (ls : LS V) : GoArgs V :=
  ⟨ls.st, ls.img, ls.vi, ls.ws, x.wbase, ls.gen, x.lim, x.cs, x.top⟩

@[simp] theorem GoArgs.sub_vs {V : Tables2} (x : GoArgs V) (ls : LS V) : (GoArgs.sub x ls).vs = x.vs := rfl
@[simp] theorem GoArgs.sub_st {V : Tables2} (x : GoArgs V) (ls : LS V) : (GoArgs.sub x ls).st = ls.st := rfl
@[simp] theorem GoArgs.sub_img {V : Tables2} (x : GoArgs V) (ls : LS V) : (GoArgs.sub x ls).img = ls.img := rfl
@[simp] theorem GoArgs.sub_vi {V : Tables2} (x : GoArgs V) (ls : LS V) : (GoArgs.sub x ls).vi = ls.vi := rfl
@[simp] theorem GoArgs.sub_ws {V : Tables2} (x : GoArgs V) (ls : LS V) : (GoArgs.sub x ls).ws = ls.ws := rfl
@[simp] theorem GoArgs.sub_gen {V : Tables2} (x : GoArgs V) (ls : LS V) : (GoArgs.sub x ls).gen = ls.gen := rfl
@[simp] theorem GoArgs.sub_wbase {V : Tables2} (x : GoArgs V) (ls : LS V) : (GoArgs.sub x ls).wbase = x.wbase := rfl
@[simp] theorem GoArgs.sub_lim {V : Tables2} (x : GoArgs V) (ls : LS V) : (GoArgs.sub x ls).lim = x.lim := rfl
@[simp] theorem GoArgs.sub_cs {V : Tables2} (x : GoArgs V) (ls : LS V) : (GoArgs.sub x ls).cs = x.cs := rfl
@[simp] theorem GoArgs.sub_top {V : Tables2} (x : GoArgs V) (ls : LS V) : (GoArgs.sub x ls).top = x.top := rfl

/-- The entry's ghost state is OK. -/
theorem LS.OK.ofArgs {V : Tables2} {x : GoArgs V} {S : BitVec 64} (hiok : StoreImgOK2 x.st x.img)
    (hvok : V.ok x.st x.img x.vi) (hvacc : V.acc S x.vi) (hlen : x.ws.length = aWords)
    (hmemo : MemoOK (ILiftP x.vs x.st) ilKind x.gen.own x.ws) (hst : ILStamps x.gen x.ws) :
    LS.OK x S (LS.ofArgs x) :=
  ⟨hiok, hvok, hvacc, Grow2.refl _, Ext.refl _, hlen, hmemo, hst,
    fun k _ _ _ => LiveFrom.refl k x.gen.walk x.ws⟩

theorem LS.OK.after_go {V : Tables2} {x : GoArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {h c r : Nat} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {gen' : Gens}
    {ws' : List (BitVec 64)} (hvs : VsOK ls.st x.vs) (hd : (ls.st.decodeE h).isSome)
    (hrun : ilw x.vs h c ls.st = some (r, st'))
    (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img')
    (hlen : ws'.length = aWords) (hmemo : MemoOK (ILiftP x.vs st') ilKind gen'.own ws')
    (hst : ILStamps gen' ws')
    (hlive : ∀ k, k < 16 → k ≠ liftKind → k ≠ ilKind → LiveFrom k ls.gen.walk ls.ws gen'.walk ws') :
    LS.OK x S ⟨st', img', vi', gen', ws'⟩ ∧ (st'.decodeE r).isSome ∧ Ext ls.st st' := by
  have hg := ilw_grows x.vs h c ls.st r st' hls.img.wf hvs hd hrun
  exact ⟨⟨hok, hvok, hvacc, il_grow_tr hls.grow hgr, Ext.trans hls.ext hg.2.1, hlen, hmemo, hst,
    fun k hk h3 h4 => (hls.live k hk h3 h4).trans (hlive k hk h3 h4)⟩, hg.2.2, hg.2.1⟩

/-- **After a maker call** from the ghost state `ls` (the area and the generation untouched): the new ghost
state is OK. -/
theorem LS.OK.after_mk {V : Tables2} {x : GoArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hvs : VsOK ls.st x.vs) (hx : Ext ls.st st')
    (hok : StoreImgOK2 st' img') (hvok : V.ok st' img' vi') (hvacc : V.acc S vi') (hgr : Grow2 ls.img img') :
    LS.OK x S ⟨st', img', vi', ls.gen, ls.ws⟩ :=
  ⟨hok, hvok, hvacc, il_grow_tr hls.grow hgr, Ext.trans hls.ext hx, hls.len,
    hls.memo.mono (fun _ _ hp => ILiftP.mono hls.img.wf hvs hx hok.wf hp), hls.stamps, hls.live⟩

/-- A run of `ilwE` (cut or walk) from a decodable handle grows the store and its result decodes. -/
theorem ilwE_grows' {vs : Array Handle} {y : Handle} {c : Nat} {st : Store} {r : Handle} {st1 : Store}
    (hwf : st.WF) (hvs : VsOK st vs) (hd : (st.decodeE y).isSome) (h : ilwE vs y c st = some (r, st1)) :
    st1.WF ∧ Ext st st1 ∧ (st1.decodeE r).isSome :=
  ilwE_grows vs hwf hvs hd h

/-- The values of the call decode in every ghost state reached from it. -/
theorem LS.OK.vsOK {V : Tables2} {x : GoArgs V} {S : BitVec 64} {ls : LS V} (hls : LS.OK x S ls)
    (hvs : VsOK x.st x.vs) : VsOK ls.st x.vs :=
  hvs.mono hls.ext

end ConLecheX86.F2.Prove.F5.InstLift.Go
