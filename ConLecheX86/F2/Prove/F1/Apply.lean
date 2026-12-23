import ConLecheX86.M5.Parse
import ConLecheX86.M5.LinkSpec
import ConLecheX86.M1.LinkIntern
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F1.IdMaps
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F1.Apply

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply

/-- **The image of the parse state**: the store's image, the three maps, and every handle of a map decodes. -/
structure ImgOK (p : PState) (img : StoreImg2) (ids : IdImg) : Prop where
  st : StoreImgOK2 p.st img
  nm : MapOK p.names ids.nm ids.nn ids.cap
  lv : MapOK p.levels ids.lv ids.nl ids.cap
  ex : MapOK p.exprs ids.ex ids.ne ids.cap
  cap : ids.cap ≤ 2 ^ 32
  nmDec : Link.Parse.AllDec p.st.decodeN p.names
  lvDec : Link.Parse.AllDec p.st.decodeL p.levels
  exDec : Link.Parse.AllDec p.st.decodeE p.exprs

/-! ## The contract form -/

variable [XHost]

structure Args (V : Tables2) (R : Type) where
  p : PState
  img : StoreImg2
  vi : V.Img
  ids : IdImg
  i : Nat
  r : R

variable {V : Tables2} {R : Type}

/-- **The contract of an applier** of M5's step `entry` (`exprEntry`, `levelEntry`, `nameEntry`), whose record
the registers carry as `regs` says (`rdi` = the line's own index). -/
def applyC (V : Tables2) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop) :
    Contract (Args V R) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ IdCells t.regs.r14.toBitVec x.ids)
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ IdCells t.regs.r14.toBitVec ids'))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids

/-! ## Lean-level facts of the maps -/

theorem ImgOK.pushE {p : PState} {img : StoreImg2} {ids : IdImg} (hok : ImgOK p img ids) {st' : Store}
    {img' : StoreImg2} (hx : Store.Ext p.st st') (hok' : StoreImgOK2 st' img') {h : Handle}
    (hh : (st'.decodeE h).isSome) (hn : ids.ne < ids.cap) {v : BitVec 32} (hv : v.toNat = h) :
    ImgOK { p with st := st', exprs := p.exprs.push h } img'
      { ids with ex := ⟨ids.ex.base, ids.ex.cells.set ids.ne v⟩, ne := ids.ne + 1 } :=
  ⟨hok', hok.nm, hok.lv, ConLecheX86.Prove.F1.Apply.MapOK.push hok.ex hn hv, hok.cap, ConLecheX86.Prove.F1.Apply.AllDec.extN hx hok.nmDec, ConLecheX86.Prove.F1.Apply.AllDec.extL hx hok.lvDec,
    ConLecheX86.Prove.F1.Apply.AllDec.push (ConLecheX86.Prove.F1.Apply.AllDec.extE hx hok.exDec) hh⟩

theorem ImgOK.pushL {p : PState} {img : StoreImg2} {ids : IdImg} (hok : ImgOK p img ids) {st' : Store}
    {img' : StoreImg2} (hx : Store.Ext p.st st') (hok' : StoreImgOK2 st' img') {h : Handle}
    (hh : (st'.decodeL h).isSome) (hn : ids.nl < ids.cap) {v : BitVec 32} (hv : v.toNat = h) :
    ImgOK { p with st := st', levels := p.levels.push h } img'
      { ids with lv := ⟨ids.lv.base, ids.lv.cells.set ids.nl v⟩, nl := ids.nl + 1 } :=
  ⟨hok', hok.nm, ConLecheX86.Prove.F1.Apply.MapOK.push hok.lv hn hv, hok.ex, hok.cap, ConLecheX86.Prove.F1.Apply.AllDec.extN hx hok.nmDec,
    ConLecheX86.Prove.F1.Apply.AllDec.push (ConLecheX86.Prove.F1.Apply.AllDec.extL hx hok.lvDec) hh, ConLecheX86.Prove.F1.Apply.AllDec.extE hx hok.exDec⟩

/-- **A name entry made**: the same for the name map. -/
theorem ImgOK.pushN {p : PState} {img : StoreImg2} {ids : IdImg} (hok : ImgOK p img ids) {st' : Store}
    {img' : StoreImg2} (hx : Store.Ext p.st st') (hok' : StoreImgOK2 st' img') {h : Handle}
    (hh : (st'.decodeN h).isSome) (hn : ids.nn < ids.cap) {v : BitVec 32} (hv : v.toNat = h) :
    ImgOK { p with st := st', names := p.names.push h } img'
      { ids with nm := ⟨ids.nm.base, ids.nm.cells.set ids.nn v⟩, nn := ids.nn + 1 } :=
  ⟨hok', ConLecheX86.Prove.F1.Apply.MapOK.push hok.nm hn hv, hok.lv, hok.ex, hok.cap, ConLecheX86.Prove.F1.Apply.AllDec.push (ConLecheX86.Prove.F1.Apply.AllDec.extN hx hok.nmDec) hh,
    ConLecheX86.Prove.F1.Apply.AllDec.extL hx hok.lvDec, ConLecheX86.Prove.F1.Apply.AllDec.extE hx hok.exDec⟩

/-! ## Opening a callee's post and ending a run -/

/-- An end of an applier at an exit, the caller's frame kept. -/
theorem out_end {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop} {d : Nat}
    {x : Args V R} {F : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (ha : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (applyC V entry regs).Outcome d x F ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-- A return of an applier: what the contract's outcome asks, from the new state's image and the memory. -/
theorem out_ret {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop} {d : Nat}
    (hd : d ≤ 2 ^ 64) {x : Args V R} {F : SepProp} {ra : Int64} {t st : MachineData}
    (p' : PState) (img' : StoreImg2) (vi' : V.Img) (ids' : IdImg)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids')
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ IdCells t.regs.r14.toBitVec ids')) ∗ F)) :
    (applyC V entry regs).Outcome d x F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hd
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right p' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ids' (SepProp.pure_intro hres))))

end ConLecheX86.F2.Prove.F1.Apply
