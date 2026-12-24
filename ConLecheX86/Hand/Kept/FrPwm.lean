import ConLecheX86.Hand.Kept.FlushKeep
import ConLecheX86.Hand.Kept.PwRun
import ConLecheX86.M3k.Model
import ConLecheX86.M4a.Env
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.Cap16.ZeroSide.Defs
import ConLecheX86.F2.Flush.SideEmpty
import ConLecheX86.F2.Prove.Kept.PwmPutProbe
import ConLecheX86.Hand.Prove.F0.PwmLayout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.Kept.MemoTable (FlushKeep)
open ConLecheX86.Prove.F0.Layout (zeroAreas at' words64_zero)
open ConLecheX86.Prove.Store (SideImg SideOK)
open ConLecheX86.F2.Prove.Kept.PwmPut (PwmCells PwmOK)
open ConLecheX86.Hand.Kept.PwRun (PwRun)

namespace ConLecheX86.Hand.Kept.FrPwm

/-- PWM's slots: `2 ^ C_PWM_LOG`. -/
abbrev PWM_WORDS : Nat := ConLecheX86.Hand.Prove.F0.PwmLayout.PWM_WORDS

/-- PWM's bytes: `C_PWM_BYTES`. -/
abbrev C_PWM_BYTES : Nat := ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES

theorem pwm_bytes : C_PWM_BYTES = 8 * PWM_WORDS := ConLecheX86.Hand.Prove.F0.PwmLayout.pwm_bytes

/-- The tenant's image: PWM as a side table. -/
abbrev Img : Type := SideImg

instance : Inhabited Img := ⟨{ base := 0#64, lg := 21, count := 0, limit := 2 ^ 20, slots := [] }⟩

/-- The tenant's cells at the state block `S`: PWM's base word, count word and slots. -/
def cells (S : BitVec 64) (f : Img) : SepProp := PwmCells S f

theorem cells_def (S : BitVec 64) (f : Img) :
    cells S f = ((S + 1576#64) ↦₆₄ f.base) ∗ ((S + 1584#64) ↦₆₄ BitVec.ofNat 64 f.count) ∗ (f.base ↦₆₄* f.slots) :=
  rfl

theorem cells_noro (S : BitVec 64) (f : Img) : (cells S f).NoRO :=
  NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.pointsToWords64 _ _))

/-- What a knot call keeps: the base, `lg`, the limit and the slots' length. -/
def Same (a b : Img) : Prop :=
  a.base = b.base ∧ a.lg = b.lg ∧ a.limit = b.limit ∧ a.slots.length = b.slots.length

/-- **The tenant's clause**: PWM's facts, and every occupied slot valid at the state. -/
def OK (fe : EnvV) (σ : RState) (f : Img) : Prop :=
  PwmOK f ∧ ∀ i, i < f.n → f.slot i ≠ 0 → PwRun fe σ (f.key i) (f.val i)

/-- The flush's zero side: every slot 0 and the count 0. -/
def zero (f : Img) : Img := f.zero

/-- The entry's image at the base `b`: `2 ^ 21` zero slots, the count 0, the limit `2 ^ 20`. -/
def entry (b : BitVec 64) : Img :=
  { base := b, lg := 21, count := 0, limit := 2 ^ 20, slots := List.replicate PWM_WORDS 0#64 }

/-- The cells besides the table that the entry gives this tenant: the base word at `b` and the count word 0. -/
def entryExtra (S b : BitVec 64) : SepProp := ((S + 1576#64) ↦₆₄ b) ∗ ((S + 1584#64) ↦₆₄ 0#64)

/-! ## The facts of the images without an occupied slot -/

theorem entry_slot (b : BitVec 64) (i : Nat) : (entry b).slot i = 0 := by
  simp [entry, SideImg.slot, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem entry_occ (b : BitVec 64) : (entry b).occ = 0 := by
  simp [SideImg.occ, entry_slot]

theorem pwmOK_zero {f : Img} (h : PwmOK f) : PwmOK (FrPwm.zero f) where
  side :=
    { lg_pos := h.side.lg_pos
      lg_le := h.side.lg_le
      len := by
        show (List.replicate f.slots.length (0 : BitVec 64)).length = f.n
        rw [List.length_replicate]; exact h.side.len
      count := by
        show f.zero.count = f.zero.occ
        rw [SideImg.zero_occ]; rfl
      limit := Nat.zero_le _
      limit_lt := h.side.limit_lt
      key_pos := fun i _ hs => absurd (SideImg.zero_slot f i) hs
      wrap := by
        show f.base.toNat + 8 * (List.replicate f.slots.length (0 : BitVec 64)).length < 2 ^ 64
        rw [List.length_replicate]; exact h.side.wrap }
  lg := h.lg
  limit := h.limit
  sh := h.sh

theorem pwmOK_entry {b : BitVec 64} (hb : b.toNat + 8 * PWM_WORDS < 2 ^ 64) : PwmOK (entry b) where
  side :=
    { lg_pos := by show 4 ≤ 21; decide
      lg_le := by show 21 ≤ 31; decide
      len := by
        show (List.replicate PWM_WORDS 0#64).length = 2 ^ 21
        rw [List.length_replicate]; rfl
      count := by rw [entry_occ]; rfl
      limit := Nat.zero_le _
      limit_lt := by show 2 ^ 20 < 2 ^ 21; exact Nat.pow_lt_pow_right (by decide) (by decide)
      key_pos := fun i _ hs => absurd (entry_slot b i) hs
      wrap := by
        show b.toNat + 8 * (List.replicate PWM_WORDS 0#64).length < 2 ^ 64
        rw [List.length_replicate]; exact hb }
  lg := rfl
  limit := rfl
  sh := rfl

/-! ## The laws -/

/-- **The entry's zero table and the entry's two words are the entry image's cells**, the rest to `anyHeap`. -/
theorem cells_entry (S b : BitVec 64) :
    (b ↦₆₄* List.replicate PWM_WORDS 0#64) ∗ entryExtra S b ⊢ cells S (FrPwm.entry b) ∗ anyHeap := by
  have he : cells S (FrPwm.entry b) = (b ↦₆₄* List.replicate PWM_WORDS 0#64) ∗ entryExtra S b := by
    show ((S + 1576#64) ↦₆₄ b) ∗ ((S + 1584#64) ↦₆₄ 0#64) ∗ (b ↦₆₄* List.replicate PWM_WORDS 0#64) =
      (b ↦₆₄* List.replicate PWM_WORDS 0#64) ∗ (((S + 1576#64) ↦₆₄ b) ∗ ((S + 1584#64) ↦₆₄ 0#64))
    ac_rfl
  rw [he]
  exact entails_trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right (entails_anyHeap _))

theorem Same.refl (f : Img) : Same f f := ⟨rfl, rfl, rfl, rfl⟩

theorem Same.trans {a b c : Img} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem Same.zero (f : Img) : Same f (FrPwm.zero f) :=
  ⟨rfl, rfl, rfl, (List.length_replicate ..).symm⟩

theorem OK.ext {fe : EnvV} {σ : RState} {st' : Store} {f : Img} (h : OK fe σ f) (hwf : σ.store.WF)
    (hx : Ext σ.store st') (hd : st'.decl = σ.store.decl) : OK fe { σ with store := st' } f :=
  ⟨h.1, fun i hi hs => (h.2 i hi hs).ext hwf hx hd⟩

/-- A state above the state of a store step keeps the clause: the store is the same and `lsimp` only grows. -/
theorem OK.lsUp {fe : EnvV} {σ σ' : RState} {f : Img} (h : OK fe { σ with store := σ'.store } f)
    (hls : ∀ u v, σ.lsimp.get? u = some v → σ'.lsimp.get? u = some v) : OK fe σ' f :=
  ⟨h.1, fun i hi hs => (h.2 i hi hs).lsUp hls⟩

/-- An install of one constant (its name not declared before) keeps the clause. -/
theorem OK.install {fe : EnvV} {σ : RState} {f : Img} {c : CInfoH} (h : OK fe σ f)
    (hn : σ.store.declOf c.cv.name = 0) :
    OK { fe with base := (EnvT.pushConst σ.store fe.base c).2 }
      { σ with store := (EnvT.pushConst σ.store fe.base c).1 } f :=
  ⟨h.1, fun i hi hs => (h.2 i hi hs).install hn⟩

/-- A change of the overlay (the table unchanged) keeps the clause. -/
theorem OK.view {fe fe' : EnvV} {σ : RState} {f : Img} (hb : fe'.base = fe.base) (h : OK fe σ f) :
    OK fe' σ f :=
  ⟨h.1, fun i hi hs => (h.2 i hi hs).view hb⟩

/-- An append of projection tables to the base keeps the clause. -/
theorem OK.tables {fe : EnvV} {σ : RState} {f : Img} (Q : List ProjTableH) (h : OK fe σ f) :
    OK { fe with base := { fe.base with tables := fe.base.tables ++ Q.toArray } } σ f :=
  ⟨h.1, fun i hi hs => (h.2 i hi hs).tables Q⟩

/-- A bump of the local generation keeps the clause. -/
theorem OK.bumpLgen {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) :
    OK fe { σ with lgen := σ.lgen + 1 } f :=
  ⟨h.1, fun i hi hs => (h.2 i hi hs).bumpLgen⟩

/-- A retop keeps the clause. -/
theorem OK.retop {fe : EnvV} {σ : RState} {f : Img} (t c : Nat) (hwf : σ.store.WF) (h : OK fe σ f) :
    OK fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c } f :=
  ⟨h.1, fun i hi hs => (h.2 i hi hs).retop t c hwf⟩

/-- The clause says nothing of what is open now. -/
theorem OK.withCtx {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) (G : List Handle) :
    OK fe { σ with store := σ.store.withCtx G } f :=
  ⟨h.1, fun i hi hs => (h.2 i hi hs).withCtx G⟩

/-- The flush: the zero image holds the clause at the new state (no slot occupied). -/
theorem OK.flush {fe fe' : EnvV} {σ σ' : RState} {f : Img} {P Z : Nat} (h : OK fe σ f)
    (_hk : FlushKeep σ.store σ'.store P Z) : OK fe' σ' (FrPwm.zero f) :=
  ⟨pwmOK_zero h.1, fun i _ hs => absurd (SideImg.zero_slot f i) hs⟩

/-- The entry's image holds the clause (no slot occupied), at a base whose table does not wrap. -/
theorem OK.entry {b : BitVec 64} (hb : b.toNat + 8 * PWM_WORDS < 2 ^ 64) (fe : EnvV) (σ : RState) :
    OK fe σ (FrPwm.entry b) :=
  ⟨pwmOK_entry hb, fun i _ hs => absurd (entry_slot b i) hs⟩

open ConLecheX86.Prove.Cap16.ZeroSide (Area) in
def tblArea (_S : BitVec 64) (f : Img) : Area := ⟨f.base, f.slots⟩

/-- **The zero side's post gives the zero image**: the base word as it was, the count word 0, the zeroed area. -/
theorem cells_zs_post (S : BitVec 64) (f : Img) :
    ((S + 1576#64) ↦₆₄ f.base) ∗ ((S + 1584#64) ↦₆₄ 0#64) ∗ (tblArea S f).zeroed = cells S (FrPwm.zero f) := rfl

theorem tblArea_n (S : BitVec 64) {f : Img} (hw : f.slots.length = PWM_WORDS) : (tblArea S f).n = 16777216 := by
  simp [tblArea, ConLecheX86.Prove.Cap16.ZeroSide.Area.n, hw, PWM_WORDS, ConLecheX86.Hand.Prove.F0.PwmLayout.PWM_WORDS]

theorem len_of_ok {f : Img} (hok : PwmOK f) : f.slots.length = PWM_WORDS := by
  rw [hok.side.len]; show 2 ^ f.lg = 2 ^ 21; rw [hok.lg]

/-- What `cap_zero_words` needs of the table (`Area.OK`), from PWM's facts and an 8-aligned base. -/
theorem tblArea_OK {S : BitVec 64} {f : Img} (hok : PwmOK f) (hal : f.base.toNat % 8 = 0) : (tblArea S f).OK := by
  have hw := len_of_ok hok
  refine ⟨hal, ⟨262144, by decide, ?_⟩, ?_⟩
  · show f.slots.length = 8 * 262144
    rw [hw]; rfl
  · exact Nat.le_of_lt hok.side.wrap

/-! ## Access facts -/

variable [XHost]

/-- The tenant's access facts: the slots are writable (`pwm_put`'s access) and the base is 8-aligned. -/
def Acc (_S : BitVec 64) (f : Img) : Prop := WrOK f.base (8 * f.slots.length) ∧ f.base.toNat % 8 = 0

theorem Acc.tbl {S : BitVec 64} {f : Img} (h : Acc S f) : WrOK (tblArea S f).p (tblArea S f).n := h.1

theorem Acc.tblOK {fe : EnvV} {σ : RState} {S : BitVec 64} {f : Img} (h : Acc S f) (hok : OK fe σ f) :
    (tblArea S f).OK :=
  tblArea_OK hok.1 h.2

theorem Acc.same {S : BitVec 64} {a b : Img} (hs : Same a b) (h : Acc S a) : Acc S b :=
  ⟨by rw [← hs.1, ← hs.2.2.2]; exact h.1, by rw [← hs.1]; exact h.2⟩

/-- The entry's access facts, from the table's: its bytes are writable and its base is 8-aligned. -/
theorem Acc.entry {S b : BitVec 64} (hw : WrOK b C_PWM_BYTES) (hal : b.toNat % 8 = 0) : Acc S (FrPwm.entry b) := by
  refine ⟨?_, hal⟩
  show WrOK b (8 * (List.replicate PWM_WORDS 0#64).length)
  rw [List.length_replicate, ← pwm_bytes]
  exact hw

end ConLecheX86.Hand.Kept.FrPwm
