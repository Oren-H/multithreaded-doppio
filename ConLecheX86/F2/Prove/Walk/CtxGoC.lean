import ConLecheX86.F2.Prove.Walk.ClModel
import ConLecheX86.F2.Prove.Walk.ClMemo
import ConLecheX86.F2.Prove.Ctx.PlaceTab
import ConLecheX86.F2.Prove.Ctx.CtxRel
import ConLecheX86.F2.Prove.Walk.CtxCode
import ConLecheX86.F2.Prove.Walk.AbsGoC
import ConLecheX86.F2.Prove.Walk.AbsGoFacts
import ConLecheX86.F2.Prove.Walk.AbsGoStep
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

/-- **What a live slot of kind 2 holds** at the store `st`, for the nest `vs`: the memo-free walk from `st` returns the slot's result for the visit the key encodes, and
leaves `st` as it is. -/
def ClP (d : Nat) (vs : List Handle) (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop :=
  ∀ e c, e < 2 ^ 32 → c < 2 ^ 31 → key = absKey e c → StableC d vs st e c res.toNat

/-- The entries of the open context. -/
def ctxN : Nat := 65536

/-- The variable `w` is in the nest of `n` binders from `d` on by its place word: the entry at that place holds it, and the place is one of the nest's. -/
def InPlace (us cw : List (BitVec 32)) (d n w : Nat) : Prop :=
  (us.getD (w + 5) 0#32).toNat < ctxN ∧ (cw.getD (4 * (us.getD (w + 5) 0#32).toNat) 0#32).toNat = w ∧ d ≤ (us.getD (w + 5) 0#32).toNat ∧
    (us.getD (w + 5) 0#32).toNat < d + n

/-- **The place word of the variable `w` of number `idx` tells the truth about the nest `vs`**: in the nest by its place, it is the nest's variable number `p - d`,
and has a name; otherwise it is none of the nest's named variables. -/
def PlaceOK (us cw : List (BitVec 32)) (d : Nat) (vs : List Handle) (w idx : Nat) : Prop :=
  (InPlace us cw d vs.length w ∧ farNum idx = false ∧ vs.idxOf? w = some ((us.getD (w + 5) 0#32).toNat - d)) ∨
  (¬ InPlace us cw d vs.length w ∧ (farNum idx = true ∨ vs.idxOf? w = none))

structure PW where
  top : BitVec 64
  first : BitVec 32
  left : BitVec 32
  ser : BitVec 64
  sers : List (BitVec 64)
  tab : List (BitVec 64)
  nst : Wn.NumSt
  d : Nat
  vs : List Handle

def PW.fix (pw : PW) := (pw.top, pw.d, pw.vs, pw.nst.num, pw.nst.old, pw.nst.wn, pw.nst.wk.mark)

theorem PW.top_of {a b : PW} (h : a.fix = b.fix) : a.top = b.top := congrArg Prod.fst h

def PwCells (S lim : BitVec 64) (pw : PW) : SepProp := ((S + 3672#64) ↦₆₄ pw.top) ∗ ConLecheX86.F2.Prove.Ctx.PlaceFl S lim pw.first pw.left pw.ser pw.sers pw.tab ∗
  Wn.NumCells S pw.nst

def PwCellsB (S : BitVec 64) (pw : PW) : SepProp := ((S + 3672#64) ↦₆₄ pw.top) ∗ ConLecheX86.F2.Prove.Ctx.PlaceCells S pw.first pw.left pw.ser pw.sers pw.tab ∗
  Wn.NumCells S pw.nst

structure PwOK (st : Store) (opened : List Handle) (pw : PW) : Prop where
  tab : ConLecheX86.F2.Prove.Ctx.PlaceTab st opened pw.ser pw.sers pw.tab
  num : Wn.NumOK pw.nst
  pos : 1 ≤ pw.nst.num
  inv : Wn.Key.Second (ClQ pw.d pw.vs opened st pw.nst.num) pw.nst.wk

theorem PwOK.asks {st : Store} {opened : List Handle} {pw : PW} (h : PwOK st opened pw) (a b : BitVec 32) : PwOK st opened { pw with first := a, left := b } :=
  ⟨h.tab, h.num, h.pos, h.inv⟩

theorem PwOK.asked {st : Store} {opened : List Handle} {pw : PW} (h : PwOK st opened pw) {ser : BitVec 64} {sers tab : List (BitVec 64)} {w : ConLecheX86.Hand.Kept.WkTab.WkSt}
    (ht : ConLecheX86.F2.Prove.Ctx.PlaceTab st opened ser sers tab) (hw : ConLecheX86.Hand.Kept.WkTab.WkOK pw.nst.num w)
    (hi : Wn.Key.Second (ClQ pw.d pw.vs opened st pw.nst.num) w) (a b : BitVec 32) :
    PwOK st opened ⟨pw.top, a, b, ser, sers, tab, Wn.Look.setWk pw.nst w, pw.d, pw.vs⟩ :=
  ⟨ht, ⟨h.num.num, h.num.old, h.num.len, h.num.fresh, hw⟩, h.pos, hi⟩

theorem PW.fix_asked {pw : PW} {ser : BitVec 64} {sers tab : List (BitVec 64)} {w : ConLecheX86.Hand.Kept.WkTab.WkSt} (hm : w.mark = pw.nst.wk.mark) (a b : BitVec 32) :
    PW.fix ⟨pw.top, a, b, ser, sers, tab, Wn.Look.setWk pw.nst w, pw.d, pw.vs⟩ = pw.fix := by
  show (pw.top, pw.d, pw.vs, pw.nst.num, pw.nst.old, pw.nst.wn, w.mark) = _
  rw [hm]; rfl

/-- **The store grows.** -/
theorem PwOK.ext {st st' : Store} {opened : List Handle} {pw : PW} (hwf : st.WF) (hwf' : st'.WF) (hx : Ext st st') (h : PwOK st opened pw) : PwOK st' opened pw :=
  ⟨h.tab.ext hwf hx, h.num, h.pos, h.inv.mono (ClQ.ext hwf hwf' hx)⟩

/-- The ghost values of a call of `ctx_go`: `b`, `bi` the store and its image at the closing's beginning; `vs` the nest, opened from the depth `d` on; `low` the word
of the cut; `cw` the open context's entries, four units each; `opened`, `lows` the names given; `pw` the words of the largest places. -/
structure CtxArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  d : Nat
  vs : List Handle
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64
  b : Store
  bi : StoreImg2
  low : BitVec 32
  cw : List (BitVec 32)
  opened : List Handle
  lows : List Nat
  pw : PW

/-- The walk's words, the cut's word and the open context's entries. -/
def CxCells (S lim : BitVec 64) (gen : BitVec 32) (wbase : BitVec 64) (ws : List (BitVec 64)) (low : BitVec 32) (cw : List (BitVec 32)) (pw : PW) : SepProp :=
  LiftCells S lim gen wbase ws ∗ (((S + 3680#64) ↦₃₂ low) ∗ X86WP.Heap.pointsToWords32 (S + 277872640#64) cw ∗ PwCells S lim pw)

def CxCellsB (S lim : BitVec 64) (gen : BitVec 32) (wbase : BitVec 64) (ws : List (BitVec 64)) (low : BitVec 32) (cw : List (BitVec 32)) (pw : PW) : SepProp :=
  LiftCells S lim gen wbase ws ∗ (((S + 3680#64) ↦₃₂ low) ∗ X86WP.Heap.pointsToWords32 (S + 277872640#64) cw ∗ PwCellsB S pw)

theorem CxCells.bytes (S lim : BitVec 64) (gen : BitVec 32) (wbase : BitVec 64) (ws : List (BitVec 64)) (low : BitVec 32) (cw : List (BitVec 32)) (pw : PW) :
    CxCells S lim gen wbase ws low cw pw ⊢ CxCellsB S lim gen wbase ws low cw pw :=
  SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
    (ConLecheX86.F2.Prove.Ctx.PlaceFl_cells S lim _ _ _ _ _)))))

variable [XHost]

/-- **The places are right** for every variable of the term `h`, `c` binders passed: `h` is a term of the store `b` that the closing began with. -/
structure Nest {V : Tables2} (x : CtxArgs V) (S : BitVec 64) (h c : Nat) : Prop where
  bok : StoreImgOK2 x.b x.bi
  ext : Ext x.b x.st
  grow : Grow2 x.bi x.img
  dec : (x.b.decodeE h).isSome
  low : CtxGo.LowOK x.d x.vs x.low.toNat
  len : x.cw.length = 4 * ctxN
  rd : RdOK (S + 277872640#64) (4 * (4 * ctxN))
  places : ∀ (w idx ty : Nat), x.b.viewE? w = some (.fvar idx ty) → PlaceOK x.bi.us x.cw x.d x.vs w idx
  /-- a node has three units or more, and a part is older than the whole -/
  deep : 3 * c + h < 2 ^ 32
  ctab : ConLecheX86.F2.Prove.Ctx.CtxTab x.b x.opened x.lows x.pw.top x.cw
  cpl : ConLecheX86.F2.Prove.Ctx.CtxPlaces x.opened x.bi.us
  /-- the nest is open -/
  opn : 0 < x.vs.length → x.d < ctxN → min (x.d + x.vs.length) ctxN ≤ x.opened.length
  plc : PwOK x.st x.opened x.pw
  pacc : ConLecheX86.F2.Prove.Ctx.PlaceAcc S
  wacc : ConLecheX86.Hand.Kept.WkTab.WkAcc S

/-- **The contract of `ctx_go`** at the reservation `dd`, the makers' reservation `m`. -/
def ctxGoC (V : Tables2) (m dd : Nat) : Contract (CtxArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    CxCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.r13.toBitVec.toNat = x.d + x.vs.length * 2 ^ 32 ∧ x.d < 2 ^ 32 ∧ (x.vs.length < 2 ^ 32 ∧ Nest x t.regs.r14.toBitVec t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    t.regs.rsi.toBitVec.toNat < absLim ∧ fvCut x.st t.regs.rdi.toBitVec.toNat = false ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    MemoOK (ClP x.d x.vs x.st) absWalkKind x.gen x.ws ∧ StampsLe x.gen x.ws ∧
    48 + m ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64), ∃∗ pw' : PW,
    ⌜clGoF2 x.d x.vs t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ MemoOK (ClP x.d x.vs st') absWalkKind x.gen ws' ∧ StampsLe x.gen ws' ∧
      (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws x.gen ws') ∧ pw'.fix = x.pw.fix ∧ PwOK st' x.opened pw'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      CxCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws' x.low x.cw pw')
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords)

/-- The term is the same in the store the closing began with. -/
theorem Nest.view {V : Tables2} {x : CtxArgs V} {S : BitVec 64} {h c : Nat} (hn : Nest x S h c) {v : NodeE} (hv : x.st.viewE? h = some v) :
    x.b.viewE? h = some v := by
  obtain ⟨v', hv'⟩ := view_of_isSome hn.dec
  have := hn.ext.viewE? hv'
  rw [hv] at this
  cases this
  exact hv'

/-- The variable's place word is what it was. -/
theorem Nest.word {V : Tables2} {x : CtxArgs V} {S : BitVec 64} {h c i ty : Nat} (hn : Nest x S h c) (hv : x.st.viewE? h = some (.fvar i ty)) :
    x.img.us.getD (h + 5) 0#32 = x.bi.us.getD (h + 5) 0#32 ∧ PlaceOK x.bi.us x.cw x.d x.vs h i := by
  have hb := hn.view hv
  refine ⟨?_, hn.places h i ty hb⟩
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (node?_of_viewE hb)
  have hspan := (hn.bok.wf2.span h ent hent).2
  rw [hev] at hspan
  have hu : (Node.e (.fvar i ty)).units = 6 := rfl
  rw [hu] at hspan
  refine hn.grow.old (h + 5) ?_
  rw [hn.bok.top]
  simp only [Handle] at hspan ⊢
  lia

end ConLecheX86.F2.Prove.Walk
