import ConLecheX86.Prove.F10.FrMainCC16
import ConLecheX86.Prove.F1.ApplyBI

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F10

namespace ConLecheX86.Prove.Twin

/-! ## The kept geometry of an id image -/

/-- **The id maps' places kept**: the three u32 arrays stay at their addresses and the capacity does not change.
The CELLS are free — a parse line writes them, and that is what the call is for. This is the id side's
counterpart of `Grow`, whose `tabs` keeps the store's hot tables' bases, and of `RestView.keep`. -/
structure IdKeep (a b : IdImg) : Prop where
  nm : b.nm.base = a.nm.base
  lv : b.lv.base = a.lv.base
  ex : b.ex.base = a.ex.base
  cap : b.cap = a.cap

/-- A call that returns the image it was given keeps it. -/
theorem IdKeep.refl' (a : IdImg) : IdKeep a a := ⟨rfl, rfl, rfl, rfl⟩

theorem IdKeep.trans' {a b c : IdImg} (h1 : IdKeep a b) (h2 : IdKeep b c) : IdKeep a c where
  nm := h2.nm.trans h1.nm
  lv := h2.lv.trans h1.lv
  ex := h2.ex.trans h1.ex
  cap := h2.cap.trans h1.cap

section Makers

variable [XHost] {V : Tables} {R : Type}

/-! ## 1. The three maker contracts' twins -/

def applyCT (V : Tables) (entry : PState → Nat → R → Except Exit PState)
    (regs : R → MachineData → Prop) : Contract (Args V R) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ IdCells t.regs.r14.toBitVec x.ids)
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow x.img img' ∧
      StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      IdKeep x.ids ids'⌝ ∗
      (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ IdCells t.regs.r14.toBitVec ids'))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids

/-- **`applyBC` with the id image's places kept** — the buffer appliers (PaConst,
PaNStr). -/
def applyBCT (V : Tables) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop)
    (B Bout : R → MachineData → SepProp) (bacc : R → MachineData → Prop) : Contract (Args V R) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ (IdCells t.regs.r14.toBitVec x.ids ∗ B x.r t))
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow x.img img' ∧
      StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      IdKeep x.ids ids'⌝ ∗
      (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ Bout x.r t)))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids ∧ bacc x.r t

/-- **`applyBIC` with the id image's places kept** — the interning appliers
(PaNatVal, PaStrVal). `IdKeep` comes AFTER `inv p'`, so the pure block has NINE components here and eight in the
other two twins. -/
def applyBICT (V : Tables) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop)
    (B Bout : R → MachineData → SepProp) (bacc : R → MachineData → Prop) (inv : PState → Prop) :
    Contract (Args V R) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ (IdCells t.regs.r14.toBitVec x.ids ∗ B x.r t))
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t ∧
    inv x.p
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow x.img img' ∧
      StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      inv p' ∧ IdKeep x.ids ids'⌝ ∗
      (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ Bout x.r t)))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids ∧ bacc x.r t

/-! ## 2. The three exits, written once here -/

end Makers

section Parse

variable [XHost]

/-! ## 3. One line, the loop, and the whole parse -/

def pgLineCT (V : Tables) (W : RestView) (room : Room) : Contract (PgArgs V W) where
  pre x t := (x.base ↦ᵣ x.L) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.first.toNat ∧ LineAt x.L ∧
    POK V W x.p x.q
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V W,
    ⌜stepOf room x.first x.p (line x.L) = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧
      IdKeep x.q.ids q'.ids⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q')
  res x _ s := s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 ((line x.L).length + 1)
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

/-- **`psLinesC` with the id image's places kept.** This is where `IdKeep.trans'` is
used: the loop composes one line's fact with the rest, as it already composes `Grow.trans'` and `W.keep_trans`. -/
def psLinesCT (V : Tables) (W : RestView) (room : Room) : Contract (LsArgs V W) where
  pre x t := (x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧
    t.regs.rsi.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length ∧ LinesAt x.ls x.L ∧ POK V W x.p x.q
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V W,
    ⌜linesM room x.p x.ls = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧
      IdKeep x.q.ids q'.ids⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
      PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q')
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ RdOK PfNat.nilAddr 16 ∧
    PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

def frParseCT (V : Tables) (W : RestView) (room : Room) :
    Contract (ConLecheX86.Prove.F1.FrViewC16.FrArgs V W) where
  pre x t := (x.base ↦ᵣ x.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.tb) ∗
    ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ memRegion x.tb x.pb ∗
    (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.B.length ∧
    x.B.length < 2 ^ 64 ∧ POK V W x.p x.q
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V W,
    ⌜streamM room x.p (splitLines (bytesU x.B)) = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧
      IdKeep x.q.ids q'.ids⌝ ∗
    ((x.base ↦ᵣ x.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.tb) ∗
      ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ memRegion x.tb x.pb ∗
      (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q')
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.B.length ∧ RdOK (t.regs.r14.toBitVec + 744#64) 8 ∧
    RdOK (t.regs.r14.toBitVec + 2168#64) 8 ∧ RdOK x.tb x.pb ∧ WrOK x.tb x.pb ∧ RdOK PfNat.nilAddr 16 ∧
    PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

end Parse

theorem pure_mono {φ ψ : Prop} (h : φ → ψ) (P : SepProp) : (⌜φ⌝ ∗ P) ⊢ (⌜ψ⌝ ∗ P) :=
  pure_elim fun hφ => pure_intro (h hφ)

/-- An empty frame may be added on the right. The two tactics are both
needed: `rw [sepConj_emp]` leaves the goal `P ⊢ P`, which is an entailment and not an equation, so the
rewrite's own `rfl` attempt does not close it. -/
theorem entails_sepConj_emp (P : SepProp) : P ⊢ P ∗ emp := by
  rw [sepConj_emp]
  exact entails_refl _

/-- An empty frame may be dropped on the left of a turnstile. This is the
obligation `Contract.Meets.refine` leaves at the POST, where the twin's post arrives framed by `emp`. -/
theorem entails_of_sepConj_emp {B P : SepProp} (h : B ⊢ P) : (B ∗ emp) ⊢ P := by
  rw [sepConj_emp]
  exact h

section Eqs

variable [XHost]

example : True := by have := @applyCT.eq_1; trivial
example : True := by have := @applyBCT.eq_1; trivial
example : True := by have := @applyBICT.eq_1; trivial
example : True := by have := @pgLineCT.eq_1; trivial
example : True := by have := @psLinesCT.eq_1; trivial
example : True := by have := @frParseCT.eq_1; trivial

end Eqs

end ConLecheX86.Prove.Twin
