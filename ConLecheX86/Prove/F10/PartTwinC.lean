import ConLecheX86.Prove.F10.FrMainCC16
import ConLecheX86.Prove.F1.ApplyB
import ConLecheX86.Prove.Store.GenMakers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F10

namespace ConLecheX86.Prove.Twin

/-! ## The kept geometry of an id image -/

/-- **The id maps' places kept**: the arrays stay at their addresses and the capacity does not change;
the table of the level names only grows, so that a mask of before still says what it said;
the number of the expressions' masks stays.
The CELLS are free — a parse line writes them, and that is what the call is for. This is the id side's
counterpart of `Grow`, whose `tabs` keeps the store's hot tables' bases, and of `RestView.keep`. -/
structure IdKeep (a b : IdImg) : Prop where
  nm : b.nm.base = a.nm.base
  lv : b.lv.base = a.lv.base
  ex : b.ex.base = a.ex.base
  cap : b.cap = a.cap
  tab : a.tab.Le b.tab
  xl : b.xl = a.xl

/-- A call that returns the image it was given keeps it. -/
theorem IdKeep.refl' (a : IdImg) : IdKeep a a := ⟨rfl, rfl, rfl, rfl, .refl _, rfl⟩

theorem IdKeep.trans' {a b c : IdImg} (h1 : IdKeep a b) (h2 : IdKeep b c) : IdKeep a c where
  nm := h2.nm.trans h1.nm
  lv := h2.lv.trans h1.lv
  ex := h2.ex.trans h1.ex
  cap := h2.cap.trans h1.cap
  tab := h1.tab.trans h2.tab
  xl := h2.xl.trans h1.xl

/-- **The id maps' places kept over a part of the reading in which the expressions' masks may be taken away**: the arrays stay at their addresses, the table of the level names only grows, and
the two words are what they were or the masks are gone (`XlKeep`). What calls no `ps_id` keeps more: `IdKeep`. -/
structure IdKeepW (a b : IdImg) : Prop where
  nm : b.nm.base = a.nm.base
  lv : b.lv.base = a.lv.base
  ex : b.ex.base = a.ex.base
  tab : a.tab.Le b.tab
  room : ConLecheX86.Prove.F1.Apply.XlKeep a b

theorem IdKeep.wide {a b : IdImg} (h : IdKeep a b) : IdKeepW a b := ⟨h.nm, h.lv, h.ex, h.tab, .same h.xl h.cap⟩

theorem IdKeepW.refl' (a : IdImg) : IdKeepW a a := ⟨rfl, rfl, rfl, .refl _, .refl a⟩

theorem IdKeepW.off (a : IdImg) : IdKeepW a (ConLecheX86.Prove.F1.Apply.offIds a) := ⟨rfl, rfl, rfl, .refl _, .off a⟩

theorem IdKeepW.trans' {a b c : IdImg} (h1 : IdKeepW a b) (h2 : IdKeepW b c) : IdKeepW a c where
  nm := h2.nm.trans h1.nm
  lv := h2.lv.trans h1.lv
  ex := h2.ex.trans h1.ex
  tab := h1.tab.trans h2.tab
  room := h1.room.trans h2.room

/-- The maps' whole length never changes. -/
theorem IdKeepW.places {a b : IdImg} (h : IdKeepW a b) : b.cap + b.xl = a.cap + a.xl := h.room.places

section Makers

variable [XHost] {V : Tables} {R : Type}

/-! ## 1. The three maker contracts' twins -/

/-! ## 2. The three exits, written once here -/

end Makers

section Parse

variable [XHost]

/-! ## 3. One line, the loop, and the whole parse -/

end Parse

theorem pure_mono {φ ψ : Prop} (h : φ → ψ) (P : SepProp) : (⌜φ⌝ ∗ P) ⊢ (⌜ψ⌝ ∗ P) :=
  pure_elim fun hφ => pure_intro (h hφ)

section Eqs

variable [XHost]

end Eqs

end ConLecheX86.Prove.Twin
