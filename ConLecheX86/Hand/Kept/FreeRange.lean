import ConLecheX86.Hand.Kept.FrLpu
import ConLecheX86.Hand.Kept.FrLx
import ConLecheX86.Hand.Kept.FrWsc
import ConLecheX86.Hand.Kept.FrLlq
import ConLecheX86.Hand.Kept.FrPwm
import ConLecheX86.Hand.Kept.FrXs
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
  deriving Inhabited

/-- Its cells at the state block `S`. -/
def frCells (S : BitVec 64) (f : FrImg) : SepProp :=
  FrLpu.cells S f.lpu ∗ FrLx.cells S f.lx ∗ FrWsc.cells S f.wsc ∗ FrLlq.cells S f.llq ∗ FrPwm.cells S f.pwm ∗
    FrXs.cells S f.xs

/-- The tenants' cells without the explicit stack's. -/
def frCellsNS (S : BitVec 64) (f : FrImg) : SepProp :=
  FrLpu.cells S f.lpu ∗ FrLx.cells S f.lx ∗ FrWsc.cells S f.wsc ∗ FrLlq.cells S f.llq ∗ FrPwm.cells S f.pwm ∗
    FrXs.cntCells S f.xs

/-- **The tenants' cells are the explicit stack's beside the rest.** -/
theorem frCells_eq_stk (S : BitVec 64) (f : FrImg) : frCells S f = frCellsNS S f ∗ FrXs.stkCells S f.xs := by
  simp only [frCells, frCellsNS, FrXs.cells, sepConj_assoc]

theorem frCells_noro (S : BitVec 64) (f : FrImg) : (frCells S f).NoRO :=
  NoRO.sepConj (FrLpu.cells_noro S f.lpu) (NoRO.sepConj (FrLx.cells_noro S f.lx)
    (NoRO.sepConj (FrWsc.cells_noro S f.wsc) (NoRO.sepConj (FrLlq.cells_noro S f.llq)
      (NoRO.sepConj (FrPwm.cells_noro S f.pwm) (FrXs.cells_noro S f.xs)))))

/-- The place a knot call keeps. -/
def FrSame (a b : FrImg) : Prop :=
  FrLpu.Same a.lpu b.lpu ∧ FrLx.Same a.lx b.lx ∧ FrWsc.Same a.wsc b.wsc ∧ FrLlq.Same a.llq b.llq ∧
    FrPwm.Same a.pwm b.pwm ∧ FrXs.Same a.xs b.xs

/-- The tenants' invariants at the state. -/
def FrOK (fe : EnvV) (σ : RState) (f : FrImg) : Prop :=
  FrLpu.OK fe σ f.lpu ∧ FrLx.OK fe σ f.lx ∧ FrWsc.OK fe σ f.wsc ∧ FrLlq.OK fe σ f.llq ∧ FrPwm.OK fe σ f.pwm ∧
    FrXs.OK fe σ f.xs

/-- The image the flush's zero side leaves. -/
def frZero (f : FrImg) : FrImg :=
  ⟨FrLpu.zero f.lpu, FrLx.zero f.lx, FrWsc.zero f.wsc, FrLlq.zero f.llq, FrPwm.zero f.pwm, FrXs.zero f.xs⟩

/-- The image at the entry: PWM's base `pb` (the value the entry layout writes at `S + 1576`), the explicit stack from
`xb` to `xl` (the values it writes at `S + 680` and `S + 688`). -/
def frEntry (pb xb xl : BitVec 64) : FrImg :=
  ⟨FrLpu.entry, FrLx.entry, FrWsc.entry, FrLlq.entry, FrPwm.entry pb, FrXs.entry xb xl⟩

theorem FrSame.refl (f : FrImg) : FrSame f f :=
  ⟨FrLpu.Same.refl _, FrLx.Same.refl _, FrWsc.Same.refl _, FrLlq.Same.refl _, FrPwm.Same.refl _, FrXs.Same.refl _⟩

theorem FrSame.trans {a b c : FrImg} (h1 : FrSame a b) (h2 : FrSame b c) : FrSame a c :=
  ⟨FrLpu.Same.trans h1.1 h2.1, FrLx.Same.trans h1.2.1 h2.2.1, FrWsc.Same.trans h1.2.2.1 h2.2.2.1,
    FrLlq.Same.trans h1.2.2.2.1 h2.2.2.2.1, FrPwm.Same.trans h1.2.2.2.2.1 h2.2.2.2.2.1,
    FrXs.Same.trans h1.2.2.2.2.2 h2.2.2.2.2.2⟩

theorem FrSame.zero (f : FrImg) : FrSame f (frZero f) :=
  ⟨FrLpu.Same.zero _, FrLx.Same.zero _, FrWsc.Same.zero _, FrLlq.Same.zero _, FrPwm.Same.zero _, FrXs.Same.zero _⟩

/-- A store step of the knot (a growth of the well-formed store, the environment view unchanged) keeps the clause. -/
theorem FrOK.ext {fe : EnvV} {σ : RState} {st' : Store} {f : FrImg} (h : FrOK fe σ f) (hwf : σ.store.WF)
    (hx : Ext σ.store st') (hd : st'.decl = σ.store.decl) : FrOK fe { σ with store := st' } f :=
  ⟨FrLpu.OK.ext h.1 hwf hx hd, FrLx.OK.ext h.2.1 hwf hx hd, FrWsc.OK.ext h.2.2.1 hwf hx hd,
    FrLlq.OK.ext h.2.2.2.1 hwf hx hd, FrPwm.OK.ext h.2.2.2.2.1 hwf hx hd, h.2.2.2.2.2.of_hm rfl⟩

/-- A state above the state of a store step keeps the clause: the store is the same, `lsimp` only grows (the LLQ tenant
reads `lsimp`, PWM's reads every later state), and the head machine's words are the same (the sixth tenant reads them);
the other three read only the store. -/
theorem FrOK.lsUp {fe : EnvV} {σ σ' : RState} {f : FrImg} (h : FrOK fe { σ with store := σ'.store } f)
    (hls : ∀ u v, σ.lsimp.get? u = some v → σ'.lsimp.get? u = some v) (hhm : σ'.hm = σ.hm) : FrOK fe σ' f :=
  ⟨h.1, h.2.1, h.2.2.1, FrLlq.OK.lsUp h.2.2.2.1 hls, FrPwm.OK.lsUp h.2.2.2.2.1 hls, h.2.2.2.2.2.of_hm hhm⟩

/-- **Another sixth tenant and another word `hm`**: the clause for the image with the tenant replaced at the state with the
word replaced; the other five read neither. -/
theorem FrOK.setXs {fe : EnvV} {σ : RState} {f : FrImg} {x : FrXs.Img} {hm : HmSt} (h : FrOK fe σ f)
    (hx : FrXs.OK fe { σ with hm := hm } x) : FrOK fe { σ with hm := hm } { f with xs := x } :=
  ⟨h.1, h.2.1, h.2.2.1, FrLlq.OK.lsUp (σ := σ) (σ' := { σ with hm := hm }) h.2.2.2.1 (fun _ _ hu => hu),
    FrPwm.OK.lsUp (σ := σ) (σ' := { σ with hm := hm }) h.2.2.2.2.1 (fun _ _ hu => hu), hx⟩

/-- An install of one constant (its name not declared before) keeps the clause. -/
theorem FrOK.install {fe : EnvV} {σ : RState} {f : FrImg} {c : CInfoH} (h : FrOK fe σ f)
    (hn : σ.store.declOf c.cv.name = 0) :
    FrOK { fe with base := (EnvT.pushConst σ.store fe.base c).2 }
      { σ with store := (EnvT.pushConst σ.store fe.base c).1 } f :=
  ⟨FrLpu.OK.install h.1 hn, FrLx.OK.install h.2.1 hn, FrWsc.OK.install h.2.2.1 hn, FrLlq.OK.install h.2.2.2.1 hn,
    FrPwm.OK.install h.2.2.2.2.1 hn, h.2.2.2.2.2.of_hm rfl⟩

/-- A change of the overlay (the table unchanged) keeps the clause. -/
theorem FrOK.view {fe fe' : EnvV} {σ : RState} {f : FrImg} (hb : fe'.base = fe.base) (h : FrOK fe σ f) :
    FrOK fe' σ f :=
  ⟨FrLpu.OK.view hb h.1, FrLx.OK.view hb h.2.1, FrWsc.OK.view hb h.2.2.1, FrLlq.OK.view hb h.2.2.2.1,
    FrPwm.OK.view hb h.2.2.2.2.1, h.2.2.2.2.2.of_hm rfl⟩

/-- An append of projection tables to the base (the name table and the store unchanged) keeps the clause. -/
theorem FrOK.tables {fe : EnvV} {σ : RState} {f : FrImg} (Q : List ProjTableH) (h : FrOK fe σ f) :
    FrOK { fe with base := { fe.base with tables := fe.base.tables ++ Q.toArray } } σ f :=
  ⟨FrLpu.OK.tables Q h.1, FrLx.OK.tables Q h.2.1, FrWsc.OK.tables Q h.2.2.1, FrLlq.OK.tables Q h.2.2.2.1,
    FrPwm.OK.tables Q h.2.2.2.2.1, h.2.2.2.2.2.of_hm rfl⟩

/-- A bump of the local generation keeps the clause. -/
theorem FrOK.bumpLgen {fe : EnvV} {σ : RState} {f : FrImg} (h : FrOK fe σ f) :
    FrOK fe { σ with lgen := σ.lgen + 1 } f :=
  ⟨FrLpu.OK.bumpLgen h.1, FrLx.OK.bumpLgen h.2.1, FrWsc.OK.bumpLgen h.2.2.1, FrLlq.OK.bumpLgen h.2.2.2.1,
    FrPwm.OK.bumpLgen h.2.2.2.2.1, h.2.2.2.2.2.of_hm rfl⟩

/-- A retop keeps the clause. -/
theorem FrOK.retop {fe : EnvV} {σ : RState} {f : FrImg} (t c : Nat) (hwf : σ.store.WF) (h : FrOK fe σ f) :
    FrOK fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c } f :=
  ⟨FrLpu.OK.retop t c hwf h.1, FrLx.OK.retop t c hwf h.2.1, FrWsc.OK.retop t c hwf h.2.2.1,
    FrLlq.OK.retop t c hwf h.2.2.2.1, FrPwm.OK.retop t c hwf h.2.2.2.2.1, h.2.2.2.2.2.of_hm rfl⟩

/-- The zero side at the old state: the clause for `frZero f` at the same state. -/
theorem FrOK.zero {fe : EnvV} {σ : RState} {f : FrImg} (h : FrOK fe σ f) : FrOK fe σ (frZero f) :=
  ⟨FrLpu.OK.zero h.1, FrLx.OK.zero h.2.1, FrWsc.OK.zero h.2.2.1, FrLlq.OK.zero h.2.2.2.1, FrPwm.OK.zero h.2.2.2.2.1,
    h.2.2.2.2.2⟩

/-- The flush: the clause at the old state, the flush's facts and the head machine's words unchanged give the clause at
the new state for `frZero f`. -/
theorem FrOK.flush {fe fe' : EnvV} {σ σ' : RState} {f : FrImg} {P Z : Nat} (h : FrOK fe σ f)
    (hk : FlushKeep σ.store σ'.store P Z) (hhm : σ'.hm = σ.hm) : FrOK fe' σ' (frZero f) :=
  ⟨FrLpu.OK.flush h.1 hk, FrLx.OK.flush h.2.1 hk, FrWsc.OK.flush h.2.2.1 hk, FrLlq.OK.flush h.2.2.2.1 hk,
    FrPwm.OK.flush h.2.2.2.2.1 hk, h.2.2.2.2.2.of_hm hhm⟩

/-- The entry's image holds the clause, at a PWM base whose table does not wrap and a state whose words of the head
machine are the entry's. -/
theorem FrOK.entry {pb xb xl : BitVec 64} (hpb : pb.toNat + 8 * FrPwm.PWM_WORDS < 2 ^ 64) (fe : EnvV) (σ : RState)
    (hhm : σ.hm = HmSt.entry (xl.toNat - xb.toNat)) : FrOK fe σ (frEntry pb xb xl) :=
  ⟨FrLpu.OK.entry fe σ, FrLx.OK.entry fe σ, FrWsc.OK.entry fe σ, FrLlq.OK.entry fe σ, FrPwm.OK.entry hpb fe σ,
    FrXs.OK.entry fe hhm⟩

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
        FrLpu.tagWords S ∗ longWords S) ∗ anyHeap := by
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
  refine entails_trans (sepConj_mono (FrLpu.cells_entry_tags S) (sepConj_mono (FrLx.cells_entry S)
    (sepConj_mono (FrWsc.cells_entry S) (sepConj_mono (FrLlq.cells_entry S) (long_entry_words S))))) ?_
  refine entails_trans (Entails.of_eq (show ((FrLpu.cells S FrLpu.entry ∗ FrLpu.tagWords S) ∗ anyHeap) ∗
      (FrLx.cells S FrLx.entry ∗ anyHeap) ∗ (FrWsc.cells S FrWsc.entry ∗ anyHeap) ∗
      (FrLlq.cells S FrLlq.entry ∗ anyHeap) ∗ (longWords S ∗ anyHeap) =
      ((FrLpu.cells S FrLpu.entry ∗ FrLx.cells S FrLx.entry ∗ FrWsc.cells S FrWsc.entry ∗ FrLlq.cells S FrLlq.entry) ∗
        FrLpu.tagWords S ∗ longWords S) ∗ (anyHeap ∗ anyHeap ∗ anyHeap ∗ anyHeap ∗ anyHeap) by
    ac_rfl)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

/-- **The carve's step at the front's post**: the counts' table's zero area, the entry's zero bytes of the free range, of the
two tables and of the third memo table, with LX's base word, and PWM's zero table at its base `pb` with PWM's two words are
the entry image's cells without the explicit stack's, the tags' zero words and the third memo table's; what no tenant names
goes to `anyHeap`. -/
theorem fr_entry_cells (S pb xb xl : BitVec 64) :
    zeroAreas S [(ConLecheX86.Hand.Prove.F0.CellsLayout.W_LVCNT, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LVCNT_BYTES)] ∗
      ((zeroAreas S [(FR_BASE, FR_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC,
        ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ,
        ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (2490368, 147456)] ∗ FrLx.entryExtra S) ∗
      ((pb ↦₆₄* List.replicate FrPwm.PWM_WORDS 0#64) ∗ FrPwm.entryExtra S pb)) ⊢
      (frCellsNS S (frEntry pb xb xl) ∗ FrLpu.tagWords S ∗ longWords S) ∗ anyHeap := by
  rw [FrXs.cnt_entry S xb xl]
  refine entails_trans (sepConj_mono_right (sepConj_mono (fr4_entry_cells S) (FrPwm.cells_entry S pb))) ?_
  refine entails_trans (Entails.of_eq (show FrXs.cntCells S (FrXs.entry xb xl) ∗
      ((((FrLpu.cells S FrLpu.entry ∗ FrLx.cells S FrLx.entry ∗
      FrWsc.cells S FrWsc.entry ∗ FrLlq.cells S FrLlq.entry) ∗ FrLpu.tagWords S ∗ longWords S) ∗ anyHeap) ∗
        (FrPwm.cells S (FrPwm.entry pb) ∗ anyHeap)) =
      (frCellsNS S (frEntry pb xb xl) ∗ FrLpu.tagWords S ∗ longWords S) ∗ (anyHeap ∗ anyHeap) by
    simp only [frCellsNS, frEntry]; ac_rfl)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

variable [XHost]

/-- The tenants' access and place facts at the state block `S`. -/
def FrAcc (S : BitVec 64) (f : FrImg) : Prop :=
  FrLpu.Acc S f.lpu ∧ FrLx.Acc S f.lx ∧ FrWsc.Acc S f.wsc ∧ FrLlq.Acc S f.llq ∧ FrPwm.Acc S f.pwm ∧
    FrXs.Acc S f.xs

theorem FrAcc.same {S : BitVec 64} {a b : FrImg} (hs : FrSame a b) (h : FrAcc S a) : FrAcc S b :=
  ⟨FrLpu.Acc.same hs.1 h.1, FrLx.Acc.same hs.2.1 h.2.1, FrWsc.Acc.same hs.2.2.1 h.2.2.1,
    FrLlq.Acc.same hs.2.2.2.1 h.2.2.2.1, FrPwm.Acc.same hs.2.2.2.2.1 h.2.2.2.2.1,
    FrXs.Acc.same hs.2.2.2.2.2 h.2.2.2.2.2⟩

/-- The entry's access facts, from the work region's: the free range and the two tables lie in
`[S, S + CELLS_END)`, which is writable and does not wrap, and `S` is 8-aligned; PWM's table at `pb` is writable
and `pb` is 8-aligned; the explicit stack's area from `xb` to `xl` is writable,
stands high enough, is 8-aligned and does not stand at the end of the addresses. -/
theorem FrAcc.entry {S pb xb xl : BitVec 64} (hw : WrOK S ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END)
    (hb : S.toNat + ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END ≤ 2 ^ 64)
    (hal : S.toNat % 8 = 0) (hpw : WrOK pb FrPwm.C_PWM_BYTES) (hpal : pb.toNat % 8 = 0)
    (hxle : xb.toNat ≤ xl.toNat) (hxw : WrOK xb (xl.toNat - xb.toNat)) (hxlow : FrXs.LOW ≤ xb.toNat) (hx8 : xb.toNat % 8 = 0)
    (hxend : xl.toNat + 65536 ≤ 2 ^ 64) :
    FrAcc S (frEntry pb xb xl) := by
  have pre : ∀ n, n ≤ ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END → WrOK S n := fun n hn => by
    have := WrOK.sub hw 0 n (by omega)
    simpa using this
  have h1 : FrLpu.tbl2Off + 8 * FrLpu.tbl2Words ≤ ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END := by decide
  have h2 : FrLx.WIN_BASE + 8 * FrLx.WIN_WORDS ≤ ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END := by decide
  have h3 : ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC + ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES ≤
      ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END := by decide
  have h4 : ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ + ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES ≤
      ConLecheX86.Hand.Prove.F0.CellsLayout.CELLS_END := by decide
  exact ⟨FrLpu.Acc.entry (pre _ h1) (by omega) hal, FrLx.Acc.entry (pre _ h2) (by omega),
    FrWsc.Acc.entry (pre _ h3) (by omega) hal, FrLlq.Acc.entry (pre _ h4) (by omega) hal, FrPwm.Acc.entry hpw hpal,
    FrXs.Acc.entry hw hxle hxw hxlow hx8 hxend⟩

end ConLecheX86.F2.Prove.Kept.MemoTable
