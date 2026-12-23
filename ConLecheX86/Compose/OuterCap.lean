import ConLecheX86.Compose.Outer
import ConLecheX86.M1.Layout
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.PinsC16.Compose.Outer

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F9.IfaceWhole (St Outer)
open ConLecheX86.Model.Layout (S_SCR_BASE S_SCR_MARK S_TAPP_MARK S_TLAM_MARK S_TPI_MARK S_TGEN_MARK S_FLUSH_N
  S_PROMO_TOP S_PROMO_LIMIT S_SMALL S_ARENA_END S_ENV_SCAN
  S_INST_MASK S_INST_BASE)

namespace ConLecheX86.Compose.OuterCap

/-- **The cap words' values**, one per state word. -/
structure CapG where
  scrBase : BitVec 64
  scrMark : BitVec 64
  tappMark : BitVec 64
  tlamMark : BitVec 64
  tpiMark : BitVec 64
  tgenMark : BitVec 64
  flushN : BitVec 64
  promoTop : BitVec 64
  promoLimit : BitVec 64
  small : BitVec 64
  arenaEnd : BitVec 64
  /-- `S_ENV_SCAN` (1272): the flush's scan mark, read and written by `cap_promote`. -/
  envScan : BitVec 64
  /-- `S_INST_MASK` (640), `S_INST_BASE` (920): read by the cap16 zero side, held by no other part of the view. `S_PAIR_MASK` (592) is NOT here: it is the kept view's, in `PairCells`, with its
  value a function of the table's log. -/
  instMask : BitVec 64
  instBase : BitVec 64
  instN : Nat

/-- **What the zero side asks of the INST area**: the base 8-aligned, a positive
multiple of 8 words, no wrap, and the byte count the text computes from `S_INST_MASK` (for the area
`⟨instBase, List.replicate instN 0#64⟩`, whose `ws.length` is `instN`). No tie to `inl` and none of the
base to the map. -/
def InstOK (g : CapG) : Prop :=
  g.instBase.toNat % 8 = 0 ∧ (∃ m : Nat, 1 ≤ m ∧ g.instN = 8 * m) ∧
    g.instBase.toNat + 8 * g.instN ≤ 2 ^ 64 ∧
    (((g.instMask >>> 4) + 1#64) <<< 4).toNat = 8 * g.instN

/-- **The INST area's cells**: its facts, then its words, all zero. -/
def instCells (g : CapG) : SepProp :=
  ⌜InstOK g⌝ ∗ (g.instBase ↦₆₄* List.replicate g.instN 0#64)

/-- **The cells of the cap words** at the state block `S`: the eleven in address order, then, LAST so that the first
eleven split off as before by `rfl`, `S_ENV_SCAN`, the zero side's two words `S_INST_MASK`,
`S_INST_BASE` and the INST area with its facts. -/
def capCells (S : BitVec 64) (g : CapG) : SepProp :=
  ((S + BitVec.ofNat 64 S_SCR_BASE) ↦₆₄ g.scrBase) ∗ ((S + BitVec.ofNat 64 S_SCR_MARK) ↦₆₄ g.scrMark) ∗
    ((S + BitVec.ofNat 64 S_TAPP_MARK) ↦₆₄ g.tappMark) ∗ ((S + BitVec.ofNat 64 S_TLAM_MARK) ↦₆₄ g.tlamMark) ∗
    ((S + BitVec.ofNat 64 S_TPI_MARK) ↦₆₄ g.tpiMark) ∗ ((S + BitVec.ofNat 64 S_TGEN_MARK) ↦₆₄ g.tgenMark) ∗
    ((S + BitVec.ofNat 64 S_FLUSH_N) ↦₆₄ g.flushN) ∗ ((S + BitVec.ofNat 64 S_PROMO_TOP) ↦₆₄ g.promoTop) ∗
    ((S + BitVec.ofNat 64 S_PROMO_LIMIT) ↦₆₄ g.promoLimit) ∗ ((S + BitVec.ofNat 64 S_SMALL) ↦₆₄ g.small) ∗
    ((S + BitVec.ofNat 64 S_ARENA_END) ↦₆₄ g.arenaEnd) ∗ ((S + BitVec.ofNat 64 S_ENV_SCAN) ↦₆₄ g.envScan) ∗
    ((S + BitVec.ofNat 64 S_INST_MASK) ↦₆₄ g.instMask) ∗
    ((S + BitVec.ofNat 64 S_INST_BASE) ↦₆₄ g.instBase) ∗ instCells g

variable [XHost]

/-- **The arena-end word bounds the store**: the store's cap is at most the arena's words in the chosen map, and
those are at most `C_ARENA_WORDS` (`2^32`). -/
def CapPure (σ : St) (g : CapG) : Prop :=
  σ.rs.store.cap ≤ g.arenaEnd.toNat ∧ g.arenaEnd.toNat ≤ ConLecheX86.Model.Layout.C_ARENA_WORDS

/-- **The INST area's write grant**. Not in `InstOK`: that one is in the entry's frame
(`FrameJ5.CapLay`), which `fr_main`'s pre builds with no host grant; this one is in the view's pure part at a map
(`CapPureM`), proved at `fr_main`'s return from `GrantAcc`'s `WrOK a.work a.wlen` (`InstAccJ5.instAcc_capGJ`). -/
def InstAcc (g : CapG) : Prop := WrOK g.instBase (8 * g.instN)

/-- **The outer part of the cap words**: ghost `CapG`, cells `⌜CapPure σ g⌝ ∗ capCells S g`, an install keeps the
ghost. -/
def capOuter : Outer where
  O := CapG
  cells S _ σ g := ⌜CapPure σ g⌝ ∗ capCells S g
  grows _ g _ g' := g' = g
  grows_refl _ _ := rfl
  grows_trans h1 h2 := h2.trans h1

/-- `capOuter`'s cells, unfolded. -/
theorem capOuter_cells (S B : BitVec 64) (σ : St) (g : capOuter.O) :
    capOuter.cells S B σ g = (⌜CapPure σ g⌝ ∗ capCells S g) :=
  rfl

/-- **The part is framed over a step that keeps the store's cap** (every declaration step does). -/
theorem capOuter_cells_ext {S B : BitVec 64} {σ σ' : St} {g : CapG}
    (hc : σ'.rs.store.cap = σ.rs.store.cap) :
    capOuter.cells S B σ g ⊢ capOuter.cells S B σ' g := by
  intro m hm
  simp only [capOuter, CapPure, pure_sepConj] at hm ⊢
  exact ⟨⟨by rw [hc]; exact hm.1.1, hm.1.2⟩, hm.2⟩

/-- What an install keeps: the ghost. -/
theorem capOuter_grows {σ σ' : St} {g g' : capOuter.O} :
    capOuter.grows σ g σ' g' ↔ g' = g :=
  Iff.rfl

theorem capOuter_laws : OuterAll.Laws capOuter :=
  ⟨fun _ _ => rfl, fun h1 h2 => h2.trans h1⟩

/-- **The checker's outer parts with the cap words**: the pins', F11's and the front's parts, then this one. -/
def theOuterC (F11 Front : Outer) : Outer :=
  OuterAll.prod (OuterAll.theOuter F11 Front) capOuter

theorem theOuterC_laws {F11 Front : Outer} (hF : OuterAll.Laws F11) (hP : OuterAll.Laws Front) :
    OuterAll.Laws (theOuterC F11 Front) :=
  OuterAll.prod_laws (OuterAll.theOuter_laws hF hP) capOuter_laws

/-- `theOuterC`'s cells, unfolded: the three parts of `theOuter`, then the cap words. -/
theorem theOuterC_cells (F11 Front : Outer) (S B : BitVec 64) (σ : St) (o : (theOuterC F11 Front).O) :
    (theOuterC F11 Front).cells S B σ o =
      ((OuterAll.theOuter F11 Front).cells S B σ o.1 ∗ (⌜CapPure σ o.2⌝ ∗ capCells S o.2)) :=
  rfl

/-- `theOuterC`'s `grows`: the three parts' and the cap ghost unchanged. -/
theorem theOuterC_grows {F11 Front : Outer} {σ σ' : St} {o o' : (theOuterC F11 Front).O} :
    (theOuterC F11 Front).grows σ o σ' o' ↔
      ((OuterAll.theOuter F11 Front).grows σ o.1 σ' o'.1 ∧ o'.2 = o.2) :=
  Iff.rfl

/-- **The bit `S_SMALL` holds at `L`**, as `writesCapM` writes it: 0 on the full map (`W_END ≤ L`), 1 on the small
one. -/
def smallBit (L : Nat) : BitVec 64 := BitVec.ofNat 64 (if ConLecheX86.Model.Layout.W_END ≤ L then 0 else 1)

theorem smallBit_full {L : Nat} (h : ConLecheX86.Model.Layout.W_END ≤ L) : smallBit L = 0#64 := by
  simp [smallBit, h]

theorem smallBit_small {L : Nat} (h : L < ConLecheX86.Model.Layout.W_END) : smallBit L = 1#64 := by
  simp [smallBit, Nat.not_le.mpr h]

def CapTie (M : ConLecheX86.Prove.F0.LayoutMap.LMap) (L : Nat) (g : CapG) : Prop :=
  g.small = smallBit L ∧ g.arenaEnd = BitVec.ofNat 64 M.arenaWords ∧
    (g.small = 0#64 → g.promoTop = BitVec.ofNat 64 ConLecheX86.Model.Layout.C_ARENA_WORDS)

/-- **The pure part at a map**: `CapPure`, the tie, and the INST area's write grant. -/
def CapPureM (M : ConLecheX86.Prove.F0.LayoutMap.LMap) (L : Nat) (σ : St) (g : CapG) : Prop :=
  CapPure σ g ∧ CapTie M L g ∧ InstAcc g

/-- **The outer part of the cap words at a map**: `capOuter` with the tie in its pure part. -/
def capOuterM (M : ConLecheX86.Prove.F0.LayoutMap.LMap) (L : Nat) : Outer where
  O := CapG
  cells S _ σ g := ⌜CapPureM M L σ g⌝ ∗ capCells S g
  grows _ g _ g' := g' = g
  grows_refl _ _ := rfl
  grows_trans h1 h2 := h2.trans h1

def theOuterCM (F11 Front : Outer) (M : ConLecheX86.Prove.F0.LayoutMap.LMap) (L : Nat) : Outer :=
  OuterAll.prod (OuterAll.C16.theOuter F11 Front) (capOuterM M L)

/-- `OuterAll.Laws` and its C16 twin `OuterAll.C16.Laws` have the same two fields. -/
theorem lawsC16_of {O : Outer} (h : OuterAll.Laws O) : OuterAll.C16.Laws O := ⟨h.refl, h.trans⟩

theorem laws_of_C16 {O : Outer} (h : OuterAll.C16.Laws O) : OuterAll.Laws O := ⟨h.refl, h.trans⟩

/-- `theOuterCM`'s cells, unfolded: the three parts of `theOuter`, then the cap words with the tie. -/
theorem theOuterCM_cells (F11 Front : Outer) (M : ConLecheX86.Prove.F0.LayoutMap.LMap) (L : Nat) (S B : BitVec 64)
    (σ : St) (o : (theOuterCM F11 Front M L).O) :
    (theOuterCM F11 Front M L).cells S B σ o =
      ((OuterAll.C16.theOuter F11 Front).cells S B σ o.1 ∗ (⌜CapPureM M L σ o.2⌝ ∗ capCells S o.2)) :=
  rfl

/-- `theOuterCM`'s `grows`: the three parts' and the cap ghost unchanged. -/
theorem theOuterCM_grows {F11 Front : Outer} {M : ConLecheX86.Prove.F0.LayoutMap.LMap} {L : Nat} {σ σ' : St}
    {o o' : (theOuterCM F11 Front M L).O} :
    (theOuterCM F11 Front M L).grows σ o σ' o' ↔
      ((OuterAll.C16.theOuter F11 Front).grows σ o.1 σ' o'.1 ∧ o'.2 = o.2) :=
  Iff.rfl

end ConLecheX86.Compose.OuterCap
