import ConLecheX86.Hand.Kept.FrLpu
import ConLecheX86.Hand.Kept.FrLx
import ConLecheX86.Hand.Kept.FrWsc
import ConLecheX86.Hand.Kept.FrLlq
import ConLecheX86.Hand.Kept.FrPwm
import ConLecheX86.Hand.Kept.FrXs
import ConLecheX86.Hand.Kept.FrCtx
import ConLecheX86.Hand.Kept.FrAsk
import ConLecheX86.Hand.Kept.FrHome
import ConLecheX86.Hand.Kept.FrLater
import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Model.Layout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F0.Layout (zeroAreas at' words64_zero zbytes_add at'_add)

namespace ConLecheX86.F2.Prove.Kept.MemoTable

open ConLecheX86.Hand.Kept

/-- **The free range's tenants' image.** -/
structure FrImg where
  lpu : FrLpu.Img
  lx : FrLx.Img
  wsc : FrWsc.Img
  llq : FrLlq.Img
  pwm : FrPwm.Img
  xs : FrXs.Img
  ctx : FrCtx.Img
  ask : FrAsk.Img
  home : FrHome.Img
  later : FrLater.Img
  deriving Inhabited

/-- Its cells at the state block `S`. -/
def frCells (S : BitVec 64) (f : FrImg) : SepProp :=
  FrLpu.cells S f.lpu ∗ FrLx.cells S f.lx ∗ FrWsc.cells S f.wsc ∗ FrLlq.cells S f.llq ∗ FrPwm.cells S f.pwm ∗
    FrXs.cells S f.xs ∗ FrCtx.cells S f.ctx ∗ FrAsk.cells S f.ask ∗ FrHome.cells S f.home ∗ FrLater.cells S f.later

/-- The tenants' cells without the explicit stack's. -/
def frCellsNS (S : BitVec 64) (f : FrImg) : SepProp :=
  FrLpu.cells S f.lpu ∗ FrLx.cells S f.lx ∗ FrWsc.cells S f.wsc ∗ FrLlq.cells S f.llq ∗ FrPwm.cells S f.pwm ∗
    FrXs.tabCells S f.xs ∗ FrCtx.cells S f.ctx ∗ FrAsk.cells S f.ask ∗ FrHome.cells S f.home ∗ FrLater.cells S f.later

/-- **The tenants' cells are the explicit stack's beside the rest.** -/
theorem frCells_eq_stk (S : BitVec 64) (f : FrImg) : frCells S f = frCellsNS S f ∗ FrXs.stkCells S f.xs := by
  simp only [frCells, frCellsNS, FrXs.cells]
  ac_rfl

theorem frCells_noro (S : BitVec 64) (f : FrImg) : (frCells S f).NoRO :=
  NoRO.sepConj (FrLpu.cells_noro S f.lpu) (NoRO.sepConj (FrLx.cells_noro S f.lx)
    (NoRO.sepConj (FrWsc.cells_noro S f.wsc) (NoRO.sepConj (FrLlq.cells_noro S f.llq)
      (NoRO.sepConj (FrPwm.cells_noro S f.pwm) (NoRO.sepConj (FrXs.cells_noro S f.xs) (NoRO.sepConj (FrCtx.cells_noro S f.ctx) (NoRO.sepConj (FrAsk.cells_noro S f.ask) (NoRO.sepConj (FrHome.cells_noro S f.home) (FrLater.cells_noro S f.later)))))))))

/-- The place a knot call keeps. -/
def FrSame (a b : FrImg) : Prop :=
  FrLpu.Same a.lpu b.lpu ∧ FrLx.Same a.lx b.lx ∧ FrWsc.Same a.wsc b.wsc ∧ FrLlq.Same a.llq b.llq ∧
    FrPwm.Same a.pwm b.pwm ∧ FrXs.Same a.xs b.xs ∧ FrCtx.Same a.ctx b.ctx ∧ FrAsk.Same a.ask b.ask ∧ FrHome.Same a.home b.home ∧ FrLater.Same a.later b.later

/-- The tenants' invariants at the state. -/
def FrOK (fe : EnvV) (σ : RState) (f : FrImg) : Prop :=
  FrLpu.OK fe σ f.lpu ∧ FrLx.OK fe σ f.lx ∧ FrWsc.OK fe σ f.wsc ∧ FrLlq.OK fe σ f.llq ∧ FrPwm.OK fe σ f.pwm ∧
    FrXs.OK fe σ f.xs ∧ FrCtx.OK fe σ f.ctx ∧ FrAsk.OK fe σ f.ask ∧ FrLater.OK fe σ f.later

/-- The image the flush's zero side leaves. -/
def frZero (f : FrImg) : FrImg :=
  ⟨FrLpu.zero f.lpu, FrLx.zero f.lx, FrWsc.zero f.wsc, FrLlq.zero f.llq, FrPwm.zero f.pwm, FrXs.zero f.xs, FrCtx.zero f.ctx, FrAsk.zero f.ask, f.home, FrLater.zero f.later⟩

/-- The image at the entry: PWM's base `pb` (the value the entry layout writes at `S + 1576`), the explicit stack from
`xb` to `xl` (the values it writes at `S + 680` and `S + 688`), the table of the states met before at `ab` (the value it writes at `S + 3688`), the pairs' second home at `hb` (the value it writes at `S + 3864`). -/
def frEntry (pb xb xl ab hb : BitVec 64) : FrImg :=
  ⟨FrLpu.entry, FrLx.entry, FrWsc.entry, FrLlq.entry, FrPwm.entry pb, FrXs.entry xb xl, FrCtx.entry, FrAsk.entry ab, FrHome.entry hb, FrLater.entry⟩

theorem FrSame.refl (f : FrImg) : FrSame f f :=
  ⟨FrLpu.Same.refl _, FrLx.Same.refl _, FrWsc.Same.refl _, FrLlq.Same.refl _, FrPwm.Same.refl _, FrXs.Same.refl _, FrCtx.Same.refl _, FrAsk.Same.refl _, FrHome.Same.refl _, FrLater.Same.refl _⟩

theorem FrSame.trans {a b c : FrImg} (h1 : FrSame a b) (h2 : FrSame b c) : FrSame a c :=
  ⟨FrLpu.Same.trans h1.1 h2.1, FrLx.Same.trans h1.2.1 h2.2.1, FrWsc.Same.trans h1.2.2.1 h2.2.2.1,
    FrLlq.Same.trans h1.2.2.2.1 h2.2.2.2.1, FrPwm.Same.trans h1.2.2.2.2.1 h2.2.2.2.2.1,
    FrXs.Same.trans h1.2.2.2.2.2.1 h2.2.2.2.2.2.1,
    FrCtx.Same.trans h1.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1, FrAsk.Same.trans h1.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1, FrHome.Same.trans h1.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.1, FrLater.Same.trans h1.2.2.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2.2.2⟩

theorem FrSame.zero (f : FrImg) : FrSame f (frZero f) :=
  ⟨FrLpu.Same.zero _, FrLx.Same.zero _, FrWsc.Same.zero _, FrLlq.Same.zero _, FrPwm.Same.zero _, FrXs.Same.zero _, FrCtx.Same.zero _, FrAsk.Same.zero _, FrHome.Same.refl _, FrLater.Same.zero _⟩

/-- A store step of the knot (a growth of the well-formed store, the environment view unchanged) keeps the clause. -/
theorem FrOK.ext {fe : EnvV} {σ : RState} {st' : Store} {f : FrImg} (h : FrOK fe σ f) (hwf : σ.store.WF)
    (hx : Ext σ.store st') (hd : st'.decl = σ.store.decl) : FrOK fe { σ with store := st' } f :=
  ⟨FrLpu.OK.ext h.1 hwf hx hd, FrLx.OK.ext h.2.1 hwf hx hd, FrWsc.OK.ext h.2.2.1 hwf hx hd,
    FrLlq.OK.ext h.2.2.2.1 hwf hx hd, FrPwm.OK.ext h.2.2.2.2.1 hwf hx hd, h.2.2.2.2.2.1.of_hm rfl,
    FrCtx.OK.ext h.2.2.2.2.2.2.1 hwf hx hd, h.2.2.2.2.2.2.2.1.ext hx, h.2.2.2.2.2.2.2.2.ext hx⟩

/-- The names given and the opening's flag are the same in two states: what the seventh tenant reads besides the store. -/
def CtxSame (σ σ' : RState) : Prop := σ'.strict = σ.strict ∧ σ'.opened = σ.opened ∧ σ'.lows = σ.lows

/-- A state above the state of a store step keeps the clause: the store is the same, `lsimp` only grows (the LLQ tenant
reads `lsimp`, PWM's reads every later state), the head machine's words are the same (the sixth and the eighth tenant read them), and so are
the names given (the seventh); the other three read only the store. -/
theorem FrOK.lsUp {fe : EnvV} {σ σ' : RState} {f : FrImg} (h : FrOK fe { σ with store := σ'.store } f)
    (hls : ∀ u v, σ.lsimp.get? u = some v → σ'.lsimp.get? u = some v) (hhm : σ'.hm = σ.hm) (hcx : CtxSame σ σ') : FrOK fe σ' f :=
  ⟨h.1, h.2.1, h.2.2.1, FrLlq.OK.lsUp h.2.2.2.1 hls, FrPwm.OK.lsUp h.2.2.2.2.1 hls, h.2.2.2.2.2.1.of_hm hhm,
    FrCtx.OK.of_state h.2.2.2.2.2.2.1 hcx.1 hcx.2.1 hcx.2.2 (fun _ _ hv => hv) (fun _ _ hv => hv) (fun _ hv => hv), h.2.2.2.2.2.2.2.1.of_ask (by rw [hhm]) (er := by rw [hhm]) (eh := by rw [hhm]), h.2.2.2.2.2.2.2.2⟩

/-- **Another word `hm`, another sixth and another eighth tenant**: the other six do not read the word. -/
theorem FrOK.setHm {fe : EnvV} {σ : RState} {f : FrImg} {x : FrXs.Img} {y : FrAsk.Img} {hm : HmSt} (h : FrOK fe σ f)
    (hx : FrXs.OK fe { σ with hm := hm } x) (hy : FrAsk.OK fe { σ with hm := hm } y) : FrOK fe { σ with hm := hm } { f with xs := x, ask := y } :=
  ⟨h.1, h.2.1, h.2.2.1, FrLlq.OK.lsUp (σ := σ) (σ' := { σ with hm := hm }) h.2.2.2.1 (fun _ _ hu => hu),
    FrPwm.OK.lsUp (σ := σ) (σ' := { σ with hm := hm }) h.2.2.2.2.1 (fun _ _ hu => hu), hx, h.2.2.2.2.2.2.1, hy, h.2.2.2.2.2.2.2.2⟩

/-- **Another sixth tenant**: a word `hm` with the same states met before and the same kept answers about recursors. -/
theorem FrOK.setXs {fe : EnvV} {σ : RState} {f : FrImg} {x : FrXs.Img} {hm : HmSt} (h : FrOK fe σ f)
    (hx : FrXs.OK fe { σ with hm := hm } x) (ha : hm.ask = σ.hm.ask := by first | rfl | assumption) (hr : hm.rk = σ.hm.rk := by first | rfl | assumption)
    (hh : hm.hot = σ.hm.hot := by first | rfl | assumption) :
    FrOK fe { σ with hm := hm } { f with xs := x } :=
  h.setHm hx (h.2.2.2.2.2.2.2.1.of_ask ha (er := hr) (eh := hh))

/-- **Another eighth tenant**: a word `hm` that differs in the states met before alone. -/
theorem FrOK.setAsk {fe : EnvV} {σ : RState} {f : FrImg} {y : FrAsk.Img} {m : Std.HashMap Nat AskSlot} (h : FrOK fe σ f)
    (hy : FrAsk.OK fe { σ with hm := { σ.hm with ask := m } } y) : FrOK fe { σ with hm := { σ.hm with ask := m } } { f with ask := y } :=
  h.setHm (h.2.2.2.2.2.1.of_words rfl rfl rfl rfl) hy

/-- The same for a word `hm` that differs in the kept answers about recursors alone. -/
theorem FrOK.setRk {fe : EnvV} {σ : RState} {f : FrImg} {y : FrAsk.Img} {m : Std.HashMap Nat RkSlot} (h : FrOK fe σ f)
    (hy : FrAsk.OK fe { σ with hm := { σ.hm with rk := m } } y) : FrOK fe { σ with hm := { σ.hm with rk := m } } { f with ask := y } :=
  h.setHm (h.2.2.2.2.2.1.of_words rfl rfl rfl rfl) hy

/-- The same for a word `hm` that differs in the table of the heads that come back alone. -/
theorem FrOK.setHot {fe : EnvV} {σ : RState} {f : FrImg} {y : FrAsk.Img} {ws : List (BitVec 64)} (h : FrOK fe σ f)
    (hy : FrAsk.OK fe { σ with hm := { σ.hm with hot := ws } } y) : FrOK fe { σ with hm := { σ.hm with hot := ws } } { f with ask := y } :=
  h.setHm (h.2.2.2.2.2.1.of_words rfl rfl rfl rfl) hy

/-- An install of one constant (its name not declared before) keeps the clause. -/
theorem FrOK.install {fe : EnvV} {σ : RState} {f : FrImg} {c : CInfoH} (h : FrOK fe σ f)
    (hn : σ.store.declOf c.cv.name = 0) :
    FrOK { fe with base := (EnvT.pushConst σ.store fe.base c).2 }
      { σ with store := (EnvT.pushConst σ.store fe.base c).1 } f :=
  ⟨FrLpu.OK.install h.1 hn, FrLx.OK.install h.2.1 hn, FrWsc.OK.install h.2.2.1 hn, FrLlq.OK.install h.2.2.2.1 hn,
    FrPwm.OK.install h.2.2.2.2.1 hn, h.2.2.2.2.2.1.of_hm rfl, FrCtx.OK.install h.2.2.2.2.2.2.1 hn, h.2.2.2.2.2.2.2.1.install, h.2.2.2.2.2.2.2.2.install⟩

/-- A change of the overlay (the table unchanged) keeps the clause. -/
theorem FrOK.view {fe fe' : EnvV} {σ : RState} {f : FrImg} (hb : fe'.base = fe.base) (h : FrOK fe σ f) :
    FrOK fe' σ f :=
  ⟨FrLpu.OK.view hb h.1, FrLx.OK.view hb h.2.1, FrWsc.OK.view hb h.2.2.1, FrLlq.OK.view hb h.2.2.2.1,
    FrPwm.OK.view hb h.2.2.2.2.1, h.2.2.2.2.2.1.of_hm rfl, FrCtx.OK.view hb h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1.of_ask rfl, h.2.2.2.2.2.2.2.2⟩

/-- An append of projection tables to the base (the name table and the store unchanged) keeps the clause. -/
theorem FrOK.tables {fe : EnvV} {σ : RState} {f : FrImg} (Q : List ProjTableH) (h : FrOK fe σ f) :
    FrOK { fe with base := { fe.base with tables := fe.base.tables ++ Q.toArray } } σ f :=
  ⟨FrLpu.OK.tables Q h.1, FrLx.OK.tables Q h.2.1, FrWsc.OK.tables Q h.2.2.1, FrLlq.OK.tables Q h.2.2.2.1,
    FrPwm.OK.tables Q h.2.2.2.2.1, h.2.2.2.2.2.1.of_hm rfl, FrCtx.OK.tables Q h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1.of_ask rfl, h.2.2.2.2.2.2.2.2⟩

/-- A bump of the local generation keeps the clause. -/
theorem FrOK.bumpLgen {fe : EnvV} {σ : RState} {f : FrImg} (h : FrOK fe σ f) :
    FrOK fe { σ with lgen := σ.lgen + 1 } f :=
  ⟨FrLpu.OK.bumpLgen h.1, FrLx.OK.bumpLgen h.2.1, FrWsc.OK.bumpLgen h.2.2.1, FrLlq.OK.bumpLgen h.2.2.2.1,
    FrPwm.OK.bumpLgen h.2.2.2.2.1, h.2.2.2.2.2.1.of_hm rfl, FrCtx.OK.bumpLgen h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1.of_ask rfl, h.2.2.2.2.2.2.2.2⟩

/-- A retop keeps the clause. -/
theorem FrOK.retop {fe : EnvV} {σ : RState} {f : FrImg} (t c : Nat) (hwf : σ.store.WF) (h : FrOK fe σ f) :
    FrOK fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c } f :=
  ⟨FrLpu.OK.retop t c hwf h.1, FrLx.OK.retop t c hwf h.2.1, FrWsc.OK.retop t c hwf h.2.2.1,
    FrLlq.OK.retop t c hwf h.2.2.2.1, FrPwm.OK.retop t c hwf h.2.2.2.2.1, h.2.2.2.2.2.1.of_hm rfl,
    FrCtx.OK.retop t c hwf h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1.retop t c hwf, h.2.2.2.2.2.2.2.2.retop t c hwf⟩

/-- **The clause says nothing of what is open now.** -/
theorem FrOK.withCtx {fe : EnvV} {σ : RState} {f : FrImg} (hwf : σ.store.WF) (h : FrOK fe σ f) (G : List Handle) :
    FrOK fe { σ with store := σ.store.withCtx G } f :=
  ⟨FrLpu.OK.withCtx hwf h.1 G, FrLx.OK.withCtx h.2.1 G, FrWsc.OK.withCtx h.2.2.1 G, FrLlq.OK.withCtx h.2.2.2.1 G,
    FrPwm.OK.withCtx h.2.2.2.2.1 G, h.2.2.2.2.2.1.of_hm rfl, FrCtx.OK.withCtx h.2.2.2.2.2.2.1 G, h.2.2.2.2.2.2.2.1.of_ask rfl, h.2.2.2.2.2.2.2.2.withCtx G⟩

/-- The flush: the clause at the old state, the flush's facts, the head machine's words with the masks and the states met before emptied, the opening's flag unchanged and no
name left give the clause at the new state for `frZero f`. -/
theorem FrOK.flush {fe fe' : EnvV} {σ σ' : RState} {f : FrImg} {P Z : Nat} (h : FrOK fe σ f)
    (hk : FlushKeep σ.store σ'.store P Z) (hhm : σ'.hm = σ.hm.flush) (hs : σ'.strict = σ.strict)
    (ho : σ'.opened = []) (hw : σ'.lows = []) : FrOK fe' σ' (frZero f) :=
  ⟨FrLpu.OK.flush h.1 hk, FrLx.OK.flush h.2.1 hk, FrWsc.OK.flush h.2.2.1 hk, FrLlq.OK.flush h.2.2.2.1 hk,
    FrPwm.OK.flush h.2.2.2.2.1 hk, h.2.2.2.2.2.1.zero hhm, FrCtx.OK.flush h.2.2.2.2.2.2.1 hs ho hw,
    h.2.2.2.2.2.2.2.1.zero (by rw [hhm]; rfl) (by rw [hhm]; rfl) (by rw [hhm]; rfl), h.2.2.2.2.2.2.2.2.zero⟩

/-- The entry's image holds the clause, at a PWM base and a base of the states' table whose tables do not wrap and a state whose words of the head
machine are the entry's, which has no names and whose flag is down. -/
theorem FrOK.entry {pb xb xl ab hb : BitVec 64} (hpb : pb.toNat + 8 * FrPwm.PWM_WORDS < 2 ^ 64) (hab : ab.toNat + 33554432 < 2 ^ 64) (fe : EnvV) (σ : RState)
    (hhm : σ.hm = HmSt.entry (xl.toNat - xb.toNat)) (hs : σ.strict = false) (ho : σ.opened = []) (hw : σ.lows = []) :
    FrOK fe σ (frEntry pb xb xl ab hb) :=
  ⟨FrLpu.OK.entry fe σ, FrLx.OK.entry fe σ, FrWsc.OK.entry fe σ, FrLlq.OK.entry fe σ, FrPwm.OK.entry hpb fe σ,
    FrXs.OK.entry fe hhm, FrCtx.OK.entry fe hs ho hw, FrAsk.OK.entry hab fe (by rw [hhm]; rfl) (by rw [hhm]; rfl) (by rw [hhm]; rfl), FrLater.OK.entry fe σ⟩

/-! ## The carve's split at the front's post -/

/-- The free range's offset from `W'` and its size in bytes: 264 MiB and 56 MiB. -/
def FR_BASE : Nat := 276824064
def FR_BYTES : Nat := 58720256

/-- The windows: the first tenant's `3 * 2^20` words from 264 MiB, the second's `2^22` words from 288 MiB. -/
abbrev FR_LPU_WORDS : Nat := FrLpu.winWords
abbrev FR_LX_BASE : Nat := FrLx.WIN_BASE
abbrev FR_LX_WORDS : Nat := FrLx.WIN_WORDS

/-- **The free range's zero bytes are the two windows' zero words.** -/
theorem fr_zero_split (S : BitVec 64) :
    zeroAreas S [(FR_BASE, FR_BYTES)] =
      ((at' S FR_BASE ↦₆₄* List.replicate FR_LPU_WORDS (0 : BitVec 64)) ∗
        (at' S FR_LX_BASE ↦₆₄* List.replicate FR_LX_WORDS (0 : BitVec 64))) := by
  rw [zeroAreas, zeroAreas, sepConj_emp, words64_zero, words64_zero,
    show FR_BYTES = 8 * FR_LPU_WORDS + 8 * FR_LX_WORDS from by decide, zbytes_add, at'_add,
    show FR_BASE + 8 * FR_LPU_WORDS = FR_LX_BASE from by decide]

/-- **The third memo table's zero words** (LONGV, 18,432 words at `S + 2490368`). -/
def longWords (S : BitVec 64) : SepProp := (S + 2490368#64) ↦₆₄* List.replicate 18432 0#64

/-- Its zero bytes give them. -/
theorem long_entry_words (S : BitVec 64) : zeroAreas S [(2490368, 147456)] ⊢ longWords S ∗ anyHeap := by
  rw [zeroAreas, zeroAreas, sepConj_emp, show 147456 = 8 * 18432 from rfl, ← words64_zero]
  refine entails_trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right (entails_anyHeap _))

/-- The entry's zero bytes of the free range, of the two tables and of the third memo table, with LX's base word, are
the first four tenants' entry cells, the tags' zero words and the third memo table's; what no tenant names
goes to `anyHeap`. -/
theorem fr4_entry_cells (S : BitVec 64) :
    zeroAreas S [(FR_BASE, FR_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC,
        ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ,
        ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (2490368, 147456)] ∗ FrLx.entryExtra S ⊢
      ((FrLpu.cells S FrLpu.entry ∗ FrLx.cells S FrLx.entry ∗ FrWsc.cells S FrWsc.entry ∗ FrLlq.cells S FrLlq.entry) ∗
        FrLpu.tagWords S ∗ FrLpu.ctxWords S ∗ longWords S) ∗ anyHeap := by
  have e : zeroAreas S [(FR_BASE, FR_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC,
        ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ,
        ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (2490368, 147456)] =
      zeroAreas S [(FR_BASE, FR_BYTES)] ∗ (zeroAreas S [(ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES)] ∗
        (zeroAreas S [(ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES)] ∗ zeroAreas S [(2490368, 147456)])) := by
    simp only [zeroAreas, sepConj_emp]
  rw [e, fr_zero_split, show FR_BASE = FrLpu.dictOff from rfl]
  refine entails_trans (Entails.of_eq (show (((at' S FrLpu.dictOff ↦₆₄* List.replicate FR_LPU_WORDS (0 : BitVec 64)) ∗
        (at' S FR_LX_BASE ↦₆₄* List.replicate FR_LX_WORDS (0 : BitVec 64))) ∗
        (zeroAreas S [(ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES)] ∗
          (zeroAreas S [(ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES)] ∗ zeroAreas S [(2490368, 147456)]))) ∗
        FrLx.entryExtra S =
      (at' S FrLpu.dictOff ↦₆₄* List.replicate FR_LPU_WORDS (0 : BitVec 64)) ∗
        ((at' S FR_LX_BASE ↦₆₄* List.replicate FR_LX_WORDS (0 : BitVec 64)) ∗ FrLx.entryExtra S) ∗
        zeroAreas S [(ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES)] ∗
          zeroAreas S [(ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES)] ∗ zeroAreas S [(2490368, 147456)]
      by ac_rfl)) ?_
  refine entails_trans (sepConj_mono (FrLpu.cells_entry_ctx S) (sepConj_mono (FrLx.cells_entry S)
    (sepConj_mono (FrWsc.cells_entry S) (sepConj_mono (FrLlq.cells_entry S) (long_entry_words S))))) ?_
  refine entails_trans (Entails.of_eq (show ((FrLpu.cells S FrLpu.entry ∗ FrLpu.tagWords S ∗ FrLpu.ctxWords S) ∗ anyHeap) ∗
      (FrLx.cells S FrLx.entry ∗ anyHeap) ∗ (FrWsc.cells S FrWsc.entry ∗ anyHeap) ∗
      (FrLlq.cells S FrLlq.entry ∗ anyHeap) ∗ (longWords S ∗ anyHeap) =
      ((FrLpu.cells S FrLpu.entry ∗ FrLx.cells S FrLx.entry ∗ FrWsc.cells S FrWsc.entry ∗ FrLlq.cells S FrLlq.entry) ∗
        FrLpu.tagWords S ∗ FrLpu.ctxWords S ∗ longWords S) ∗ (anyHeap ∗ anyHeap ∗ anyHeap ∗ anyHeap ∗ anyHeap) by
    ac_rfl)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

/-- The open context's zero words of the window's hole and the seventh tenant's own zero words are its cells at the entry. -/
theorem ctx_entry_cells (S : BitVec 64) : FrLpu.ctxWords S ∗ FrCtx.entryExtra S ⊢ FrCtx.cells S FrCtx.entry ∗ anyHeap := by
  unfold FrLpu.ctxWords
  rw [FrLpu.words64_zero_halves, show 2 * 131072 = FrCtx.CTX_WORDS from FrCtx.CTX_WORDS_eq.symm]
  exact FrCtx.cells_entry S

/-- **The carve's step at the front's post**: the zero areas of the counts' and the masks' tables, the entry's zero bytes of the free range, of
the two tables and of the third memo table, with LX's base word, PWM's zero table at its base `pb` with PWM's two words, the open context's zero words, the single words' and the zero table
of the states met before at its base `ab` with its word and the zero area of the pairs' second home at its base `hb` with its three words and the zero words of the questions asked later are the entry image's cells without the explicit stack's, the tags' zero words and the third memo table's;
what no tenant names goes to `anyHeap`. -/
theorem fr_entry_cells (S pb xb xl ab hb : BitVec 64) :
    zeroAreas S [(ConLecheX86.Hand.Prove.F0.CellsLayout.W_LVCNT, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LVCNT_BYTES),
        (ConLecheX86.Hand.Prove.F0.CellsLayout.W_FMASK, ConLecheX86.Hand.Prove.F0.CellsLayout.C_FMASK_BYTES)] ∗
      ((zeroAreas S [(FR_BASE, FR_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC,
        ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ,
        ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (2490368, 147456)] ∗ FrLx.entryExtra S) ∗
      ((pb ↦₆₄* List.replicate FrPwm.PWM_WORDS 0#64) ∗ FrPwm.entryExtra S pb)) ∗ (FrCtx.entryExtra S ∗ FrXs.entryExtra S) ∗
      (((ab ↦₆₄* List.replicate FrAsk.ASK_WORDS 0#64) ∗ FrAsk.entryExtra S ab) ∗ ((hb ↦₆₄* List.replicate FrHome.HOME_WORDS 0#64) ∗ FrHome.entryExtra S hb) ∗
        FrLater.entryZ S) ⊢
      (frCellsNS S (frEntry pb xb xl ab hb) ∗ FrLpu.tagWords S ∗ longWords S) ∗ anyHeap := by
  refine entails_trans (sepConj_mono_right (sepConj_mono (sepConj_mono (fr4_entry_cells S) (FrPwm.cells_entry S pb))
    (sepConj_mono_right (sepConj_mono (FrAsk.cells_entry S ab) (sepConj_mono (FrHome.cells_entry S hb) (FrLater.cells_entry S)))))) ?_
  refine entails_trans (Entails.of_eq ((fun Z P C E K => by ac_rfl : ∀ Z P C E K : SepProp, Z ∗ P ∗ (C ∗ E) ∗ K = (Z ∗ E) ∗ P ∗ C ∗ K) _ _ _ _ _)) ?_
  rw [FrXs.cnt_entry S xb xl]
  refine entails_trans (Entails.of_eq (show FrXs.tabCells S (FrXs.entry xb xl) ∗
      ((((FrLpu.cells S FrLpu.entry ∗ FrLx.cells S FrLx.entry ∗
      FrWsc.cells S FrWsc.entry ∗ FrLlq.cells S FrLlq.entry) ∗ FrLpu.tagWords S ∗ FrLpu.ctxWords S ∗ longWords S) ∗ anyHeap) ∗
        (FrPwm.cells S (FrPwm.entry pb) ∗ anyHeap)) ∗ FrCtx.entryExtra S ∗ ((FrAsk.cells S (FrAsk.entry ab) ∗ anyHeap) ∗ (FrHome.cells S (FrHome.entry hb) ∗ anyHeap) ∗ (FrLater.cells S FrLater.entry ∗ anyHeap)) =
      (FrLpu.ctxWords S ∗ FrCtx.entryExtra S) ∗ (FrXs.tabCells S (FrXs.entry xb xl) ∗ (FrLpu.cells S FrLpu.entry ∗ FrLx.cells S FrLx.entry ∗
      FrWsc.cells S FrWsc.entry ∗ FrLlq.cells S FrLlq.entry) ∗ FrPwm.cells S (FrPwm.entry pb) ∗ FrAsk.cells S (FrAsk.entry ab) ∗ FrHome.cells S (FrHome.entry hb) ∗ FrLater.cells S FrLater.entry ∗ FrLpu.tagWords S ∗
      longWords S) ∗ (anyHeap ∗ anyHeap ∗ anyHeap ∗ anyHeap ∗ anyHeap) by
    ac_rfl)) ?_
  refine entails_trans (sepConj_mono_left (ctx_entry_cells S)) ?_
  refine entails_trans (Entails.of_eq (show _ = (frCellsNS S (frEntry pb xb xl ab hb) ∗ FrLpu.tagWords S ∗ longWords S) ∗ (anyHeap ∗ anyHeap ∗ anyHeap ∗ anyHeap ∗ anyHeap ∗ anyHeap) by
    simp only [frCellsNS, frEntry]; ac_rfl)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

variable [XHost]

/-- The tenants' access and place facts at the state block `S`. -/
def FrAcc (S : BitVec 64) (f : FrImg) : Prop :=
  FrLpu.Acc S f.lpu ∧ FrLx.Acc S f.lx ∧ FrWsc.Acc S f.wsc ∧ FrLlq.Acc S f.llq ∧ FrPwm.Acc S f.pwm ∧
    FrXs.Acc S f.xs ∧ FrCtx.Acc S f.ctx ∧ FrAsk.Acc S f.ask ∧ FrHome.Acc S f.home ∧ FrLater.Acc S f.later

theorem FrAcc.same {S : BitVec 64} {a b : FrImg} (hs : FrSame a b) (h : FrAcc S a) : FrAcc S b :=
  ⟨FrLpu.Acc.same hs.1 h.1, FrLx.Acc.same hs.2.1 h.2.1, FrWsc.Acc.same hs.2.2.1 h.2.2.1,
    FrLlq.Acc.same hs.2.2.2.1 h.2.2.2.1, FrPwm.Acc.same hs.2.2.2.2.1 h.2.2.2.2.1,
    FrXs.Acc.same hs.2.2.2.2.2.1 h.2.2.2.2.2.1, FrCtx.Acc.same hs.2.2.2.2.2.2.1 h.2.2.2.2.2.2.1,
    FrAsk.Acc.same hs.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1, FrHome.Acc.same hs.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1, FrLater.Acc.same hs.2.2.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2.2.2⟩

/-- The entry's access facts, from the work region's: the free range and the two tables lie in
`[S, S + CELLS_END)`, which is writable and does not wrap, and `S` is 8-aligned; PWM's table at `pb` is writable
and `pb` is 8-aligned; the explicit stack's area from `xb` to `xl` is writable,
stands high enough, is 8-aligned and does not stand at the end of the addresses; the table of the states met before at `ab` is writable and
`ab` is 8-aligned; the area of the pairs' second home is writable. -/
theorem FrAcc.entry {S pb xb xl ab hb' : BitVec 64} (hw : WrOK S ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END)
    (hb : S.toNat + ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END ≤ 2 ^ 64)
    (hal : S.toNat % 8 = 0) (hpw : WrOK pb FrPwm.C_PWM_BYTES) (hpal : pb.toNat % 8 = 0)
    (hxle : xb.toNat ≤ xl.toNat) (hxw : WrOK xb (xl.toNat - xb.toNat)) (hxlow : FrXs.LOW ≤ xb.toNat) (hx8 : xb.toNat % 8 = 0)
    (hxend : xl.toNat + 134217728 ≤ 2 ^ 64) (haw : WrOK ab 33554432) (haal : ab.toNat % 8 = 0) (hhw : WrOK hb' (8 * FrHome.HOME_WORDS)) :
    FrAcc S (frEntry pb xb xl ab hb') := by
  have pre : ∀ n, n ≤ ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END → WrOK S n := fun n hn => by
    have := WrOK.sub hw 0 n (by omega)
    simpa using this
  have h1 : FrLpu.tbl2Off + 8 * FrLpu.tbl2Words ≤ ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END := by decide
  have h2 : FrLx.WIN_BASE + 8 * FrLx.WIN_WORDS ≤ ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END := by decide
  have h3 : ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC + ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES ≤
      ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END := by decide
  have h4 : ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ + ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES ≤
      ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END := by decide
  have h5 : 278921216 ≤ ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END := by decide
  have h8 : 67108864 ≤ ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END := by decide
  have h6 : WrOK (FrAsk.rkBase S) 1048576 := WrOK.sub hw 56623104 1048576 (by decide)
  have h7 : WrOK (FrAsk.hotBase S) ConLecheX86.Hand.Prove.F0.CellsLayout.C_HOT_BYTES := WrOK.sub hw ConLecheX86.Hand.Prove.F0.CellsLayout.W_HOT _ (by decide)
  exact ⟨FrLpu.Acc.entry (pre _ h1) (by omega) hal, FrLx.Acc.entry (pre _ h2) (by omega),
    FrWsc.Acc.entry (pre _ h3) (by omega) hal, FrLlq.Acc.entry (pre _ h4) (by omega) hal, FrPwm.Acc.entry hpw hpal,
    FrXs.Acc.entry hw hxle hxw hxlow hx8 hxend, FrCtx.Acc.entry (pre _ h5) (by omega), FrAsk.Acc.entry haw haal h6 h7, FrHome.Acc.entry hhw, FrLater.Acc.entry (pre _ h8) (by omega)⟩

end ConLecheX86.F2.Prove.Kept.MemoTable
