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

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.Apply

/-- **The image of the parse state**: the store's image, the three maps, and every handle of a map decodes. -/
structure ImgOK (p : PState) (img : StoreImg) (ids : IdImg) : Prop where
  st : StoreImgOK p.st img
  nm : MapOK p.names ids.nm ids.nn ids.cap
  lv : MapOK p.levels ids.lv ids.nl ids.cap
  ex : MapOK p.exprs ids.ex ids.ne ids.cap
  cap : ids.cap ≤ 2 ^ 32
  nmDec : Link.Parse.AllDec p.st.decodeN p.names
  lvDec : Link.Parse.AllDec p.st.decodeL p.levels
  exDec : Link.Parse.AllDec p.st.decodeE p.exprs

/-! ## The contract form -/

variable [XHost]

structure Args (V : Tables) (R : Type) where
  p : PState
  img : StoreImg
  vi : V.Img
  ids : IdImg
  i : Nat
  r : R

variable {V : Tables} {R : Type}

/-- **The contract of an applier** of M5's step `entry` (`exprEntry`, `levelEntry`, `nameEntry`), whose record
the registers carry as `regs` says (`rdi` = the line's own index). -/
def applyC (V : Tables) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop) :
    Contract (Args V R) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ IdCells t.regs.r14.toBitVec x.ids)
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow x.img img' ∧
      StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids'⌝ ∗
      (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ IdCells t.regs.r14.toBitVec ids'))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids

/-- The equation lemma of `applyC` is made here, once, so that two modules that unfold `applyC` can be imported
together (each would otherwise make its own copy of `applyC.eq_1`). -/
example : True := by have := @applyC.eq_1; trivial

/-! ## Lean-level facts of the maps -/

/-- The machine's write of the next entry. -/
theorem MapOK.push {a : Array Handle} {m : MapImg} {n cap : Nat} (h : MapOK a m n cap) (hn : n < cap)
    {v : BitVec 32} {hh : Handle} (hv : v.toNat = hh) :
    MapOK (a.push hh) ⟨m.base, m.cells.set n v⟩ (n + 1) cap := by
  refine ⟨by rw [Array.size_push, h.size], by rw [List.length_set, h.len], hn, ?_⟩
  intro k hk
  rw [Array.size_push] at hk
  have hsz := h.size
  simp only [Array.getElem_push]
  rcases Nat.lt_or_ge k a.size with hlt | hge
  · rw [dite_eq_left hlt, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact h.cell k hlt
  · have hk' : k = a.size := by omega
    subst hk'
    rw [dite_eq_right (Nat.lt_irrefl _), List.getD_eq_getElem?_getD, hsz, List.getElem?_set_self (by have := h.len; omega)]
    exact hv

/-- A map is kept when another map's cells change. -/
theorem AllDec.push {α : Type} {d : Handle → Option α} {a : Array Handle} (ha : Link.Parse.AllDec d a)
    {h : Handle} (hh : (d h).isSome) : Link.Parse.AllDec d (a.push h) := by
  intro g hg
  rcases Array.mem_push.1 hg with hg | rfl
  · exact ha g hg
  · exact hh

theorem AllDec.extE {st st' : Store} (hx : Store.Ext st st') {a : Array Handle}
    (ha : Link.Parse.AllDec st.decodeE a) : Link.Parse.AllDec st'.decodeE a := by
  intro g hg
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (ha g hg)
  rw [Link.decodeE_ext hx he]; rfl

theorem AllDec.extL {st st' : Store} (hx : Store.Ext st st') {a : Array Handle}
    (ha : Link.Parse.AllDec st.decodeL a) : Link.Parse.AllDec st'.decodeL a := by
  intro g hg
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (ha g hg)
  rw [Link.decodeL_ext hx he]; rfl

theorem AllDec.extN {st st' : Store} (hx : Store.Ext st st') {a : Array Handle}
    (ha : Link.Parse.AllDec st.decodeN a) : Link.Parse.AllDec st'.decodeN a := by
  intro g hg
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (ha g hg)
  rw [Link.decodeN_ext hx he]; rfl

theorem ImgOK.pushE {p : PState} {img : StoreImg} {ids : IdImg} (hok : ImgOK p img ids) {st' : Store}
    {img' : StoreImg} (hx : Store.Ext p.st st') (hok' : StoreImgOK st' img') {h : Handle}
    (hh : (st'.decodeE h).isSome) (hn : ids.ne < ids.cap) {v : BitVec 32} (hv : v.toNat = h) :
    ImgOK { p with st := st', exprs := p.exprs.push h } img'
      { ids with ex := ⟨ids.ex.base, ids.ex.cells.set ids.ne v⟩, ne := ids.ne + 1 } :=
  ⟨hok', hok.nm, hok.lv, hok.ex.push hn hv, hok.cap, AllDec.extN hx hok.nmDec, AllDec.extL hx hok.lvDec,
    AllDec.push (AllDec.extE hx hok.exDec) hh⟩

theorem ImgOK.pushL {p : PState} {img : StoreImg} {ids : IdImg} (hok : ImgOK p img ids) {st' : Store}
    {img' : StoreImg} (hx : Store.Ext p.st st') (hok' : StoreImgOK st' img') {h : Handle}
    (hh : (st'.decodeL h).isSome) (hn : ids.nl < ids.cap) {v : BitVec 32} (hv : v.toNat = h) :
    ImgOK { p with st := st', levels := p.levels.push h } img'
      { ids with lv := ⟨ids.lv.base, ids.lv.cells.set ids.nl v⟩, nl := ids.nl + 1 } :=
  ⟨hok', hok.nm, hok.lv.push hn hv, hok.ex, hok.cap, AllDec.extN hx hok.nmDec,
    AllDec.push (AllDec.extL hx hok.lvDec) hh, AllDec.extE hx hok.exDec⟩

/-- **A name entry made**: the same for the name map. -/
theorem ImgOK.pushN {p : PState} {img : StoreImg} {ids : IdImg} (hok : ImgOK p img ids) {st' : Store}
    {img' : StoreImg} (hx : Store.Ext p.st st') (hok' : StoreImgOK st' img') {h : Handle}
    (hh : (st'.decodeN h).isSome) (hn : ids.nn < ids.cap) {v : BitVec 32} (hv : v.toNat = h) :
    ImgOK { p with st := st', names := p.names.push h } img'
      { ids with nm := ⟨ids.nm.base, ids.nm.cells.set ids.nn v⟩, nn := ids.nn + 1 } :=
  ⟨hok', hok.nm.push hn hv, hok.lv, hok.ex, hok.cap, AllDec.push (AllDec.extN hx hok.nmDec) hh,
    AllDec.extL hx hok.lvDec, AllDec.extE hx hok.exDec⟩

/-- A cell of a map read at a register's index, as the handle it holds. -/
theorem MapOK.cell_at {a : Array Handle} {m : MapImg} {n cap : Nat} (h : MapOK a m n cap) (hcap : cap ≤ 2 ^ 32)
    {r : BitVec 64} {j : Nat} (hr : r.toNat = j) (hj : j < a.size) :
    (BitVec.setWidth 64 (m.cells.getD ((r * 4#64).toNat / 4) 0#32)).toNat = a[j] := by
  have hs := h.size
  have hle := h.le
  have i1 : (r * 4#64).toNat / 4 = j := by
    rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
  rw [i1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (m.cells.getD j 0#32).isLt; omega)]
  exact h.cell j hj

/-! ## Opening a callee's post and ending a run -/

omit [XHost] in
/-- The memory after a call whose post opens two ghost values under a pure fact. -/
theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

/-- `sat_open2` under a WP judgement: the stepping goes on with the two ghost values and their fact. -/
theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

/-- An end of an applier at an exit, the caller's frame kept. -/
theorem out_end {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop} {d : Nat}
    {x : Args V R} {F : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (ha : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (applyC V entry regs).Outcome d x F ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
/-- Every part but the frame `R` is dropped into `anyHeap`. -/
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
/-- Three parts before the frame are dropped into `anyHeap`. -/
theorem drop3 {A B C R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ (B ∗ (C ∗ R))) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc, ← sepConj_assoc] at hm; exact any_frame hm

/-- A return of an applier: what the contract's outcome asks, from the new state's image and the memory. -/
theorem out_ret {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop} {d : Nat}
    (hd : d ≤ 2 ^ 64) {x : Args V R} {F : SepProp} {ra : Int64} {t st : MachineData}
    (p' : PState) (img' : StoreImg) (vi' : V.Img) (ids' : IdImg)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow x.img img' ∧
      StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids')
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      ((StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ IdCells t.regs.r14.toBitVec ids')) ∗ F)) :
    (applyC V entry regs).Outcome d x F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hd
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right p' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ids' (SepProp.pure_intro hres))))

omit [XHost] in
/-- One part next to `anyHeap` is absorbed into it. -/
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- The callee's stack at a call made 16 bytes below the applier's entry (`subq $8, %rsp; callq`): its grant `d`
and its return cell lie in the applier's grant `d + 16`. -/
theorem StackAt.call16 {d : Nat} {r : BitVec 64} (h : StackAt (d + 16) r) (hd : d + 16 < 2 ^ 64) :
    StackAt d (r - 16#64) := by
  have e : r - 16#64 - BitVec.ofNat 64 d = r - BitVec.ofNat 64 (d + 16) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; bv_omega
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

/-- `Kept` through a callee entered at `c` (whose machine constants are the caller's). -/
theorem Kept.trans' {t s : MachineData} (h1 h2 : Kept t s) (c : MachineData := t) : Kept t s :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

end ConLecheX86.Prove.F1.Apply
