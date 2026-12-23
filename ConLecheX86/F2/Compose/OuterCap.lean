import ConLecheX86.F2.Compose.Outer
import ConLecheX86.M1.Layout
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.OuterCap

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer)
open ConLecheX86.F2.Model.Layout (S_SCR_BASE S_SCR_MARK S_TAPP_MARKR S_TLAM_MARKR S_TPI_MARKR S_TGEN_MARK S_FLUSH_N
  S_PROMO_TOP S_PROMO_LIMIT S_SMALL S_ARENA_END S_ENV_SCAN)

namespace ConLecheX86.F2.Compose.OuterCap
open_if_ns ConLecheX86.Compose.OuterCap
open_if_ns ConLecheX86.Compose

def capWords (S : BitVec 64) (g : ConLecheX86.Compose.OuterCap.CapG) : SepProp :=
  ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_SCR_BASE) ↦₆₄ g.scrBase) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_SCR_MARK) ↦₆₄ g.scrMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TAPP_MARK) ↦₆₄ g.tappMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TLAM_MARK) ↦₆₄ g.tlamMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TPI_MARK) ↦₆₄ g.tpiMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TGEN_MARK) ↦₆₄ g.tgenMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_FLUSH_N) ↦₆₄ g.flushN) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_PROMO_TOP) ↦₆₄ g.promoTop) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_PROMO_LIMIT) ↦₆₄ g.promoLimit) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_SMALL) ↦₆₄ g.small) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_ARENA_END) ↦₆₄ g.arenaEnd) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_ENV_SCAN) ↦₆₄ g.envScan)

variable [XHost]
variable {L2 : ConLecheX86.Model.Lim2}

/-- **The arena-end word bounds the store**: the store's cap is at most the arena's words in the chosen map, and
those are at most `C_ARENA_WORDS` (`2^32`). -/
def CapPure (σ : St L2) (g : ConLecheX86.Compose.OuterCap.CapG) : Prop :=
  σ.rs.store.cap ≤ g.arenaEnd.toNat ∧ g.arenaEnd.toNat ≤ ConLecheX86.F2.Model.Layout.C_ARENA_WORDS

/-- **The outer part of the cap words**: ghost `CapG`, cells `⌜CapPure σ g⌝ ∗ capWords S g`, an install keeps the
ghost. -/
def capOuter : Outer L2 where
  O := ConLecheX86.Compose.OuterCap.CapG
  cells S _ σ g := ⌜CapPure σ g⌝ ∗ capWords S g
  grows _ g _ g' := g' = g
  grows_refl _ _ := rfl
  grows_trans h1 h2 := h2.trans h1

/-- `capOuter`'s cells, unfolded. -/
theorem capOuter_cells (S B : BitVec 64) (σ : St L2) (g : capOuter.O) :
    capOuter.cells S B σ g = (⌜CapPure σ g⌝ ∗ capWords S g) :=
  rfl

/-- **The part is framed over a step that keeps the store's cap** (every declaration step does). -/
theorem capOuter_cells_ext {S B : BitVec 64} {σ σ' : St L2} {g : ConLecheX86.Compose.OuterCap.CapG}
    (hc : σ'.rs.store.cap = σ.rs.store.cap) :
    capOuter.cells S B σ g ⊢ capOuter.cells S B σ' g := by
  intro m hm
  simp only [capOuter, CapPure, pure_sepConj] at hm ⊢
  exact ⟨⟨by rw [hc]; exact hm.1.1, hm.1.2⟩, hm.2⟩

/-- What an install keeps: the ghost. -/
theorem capOuter_grows {σ σ' : St L2} {g g' : capOuter.O} :
    capOuter.grows σ g σ' g' ↔ g' = g :=
  Iff.rfl

theorem capOuter_laws : OuterAll.Laws (capOuter (L2 := L2)) :=
  ⟨fun _ _ => rfl, fun h1 h2 => h2.trans h1⟩

/-- **The checker's outer parts with the cap words**: the pins', F11's and the front's parts, then this one. -/
def theOuterC (F11 Front : Outer L2) : Outer L2 :=
  OuterAll.prod (OuterAll.theOuter F11 Front) capOuter

theorem theOuterC_laws {F11 Front : Outer L2} (hF : OuterAll.Laws F11) (hP : OuterAll.Laws Front) :
    OuterAll.Laws (theOuterC F11 Front) :=
  OuterAll.prod_laws (OuterAll.theOuter_laws hF hP) capOuter_laws

/-- `theOuterC`'s cells, unfolded: the three parts of `theOuter`, then the cap words. -/
theorem theOuterC_cells (F11 Front : Outer L2) (S B : BitVec 64) (σ : St L2) (o : (theOuterC F11 Front).O) :
    (theOuterC F11 Front).cells S B σ o =
      ((OuterAll.theOuter F11 Front).cells S B σ o.1 ∗ (⌜CapPure σ o.2⌝ ∗ capWords S o.2)) :=
  rfl

/-- `theOuterC`'s `grows`: the three parts' and the cap ghost unchanged. -/
theorem theOuterC_grows {F11 Front : Outer L2} {σ σ' : St L2} {o o' : (theOuterC F11 Front).O} :
    (theOuterC F11 Front).grows σ o σ' o' ↔
      ((OuterAll.theOuter F11 Front).grows σ o.1 σ' o'.1 ∧ o'.2 = o.2) :=
  Iff.rfl

def CapTie (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : Nat) (g : ConLecheX86.Compose.OuterCap.CapG) : Prop :=
  g.small = ConLecheX86.Compose.OuterCap.smallBit L ∧ g.arenaEnd = BitVec.ofNat 64 M.arenaWords ∧
    (g.small = 0#64 → g.promoTop = BitVec.ofNat 64 ConLecheX86.F2.Model.Layout.C_ARENA_WORDS)

/-- The arena-end word's value under the tie, for a map whose arena words are at most `C_ARENA_WORDS`
(`LMap.OK.words_le`). -/
theorem CapTie.arenaEnd_toNat {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L : Nat} {g : ConLecheX86.Compose.OuterCap.CapG} (h : CapTie M L g)
    (hw : M.arenaWords ≤ ConLecheX86.F2.Model.Layout.C_ARENA_WORDS) : g.arenaEnd.toNat = M.arenaWords := by
  have hlt : M.arenaWords < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hw (by decide : ConLecheX86.F2.Model.Layout.C_ARENA_WORDS < 2 ^ 64)
  rw [h.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- **The pure part at a map**: `CapPure` and the tie. -/
def CapPureM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : Nat) (σ : St L2) (g : ConLecheX86.Compose.OuterCap.CapG) : Prop :=
  CapPure σ g ∧ CapTie M L g

/-- **The outer part of the cap words at a map**: `capOuter` with the tie in its pure part. -/
def capOuterM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : Nat) : Outer L2 where
  O := ConLecheX86.Compose.OuterCap.CapG
  cells S _ σ g := ⌜CapPureM M L σ g⌝ ∗ capWords S g
  grows _ g _ g' := g' = g
  grows_refl _ _ := rfl
  grows_trans h1 h2 := h2.trans h1

/-- `capOuterM`'s cells, unfolded. -/
theorem capOuterM_cells (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : Nat) (S B : BitVec 64) (σ : St L2)
    (g : (capOuterM M L).O) : (capOuterM M L).cells S B σ g = (⌜CapPureM M L σ g⌝ ∗ capWords S g) :=
  rfl

/-- **The part at a map is framed over a step that keeps the store's cap.** -/
theorem capOuterM_cells_ext {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L : Nat} {S B : BitVec 64} {σ σ' : St L2}
    {g : ConLecheX86.Compose.OuterCap.CapG} (hc : σ'.rs.store.cap = σ.rs.store.cap) :
    (capOuterM M L).cells S B σ g ⊢ (capOuterM M L).cells S B σ' g := by
  intro m hm
  simp only [capOuterM, CapPureM, CapPure, pure_sepConj] at hm ⊢
  exact ⟨⟨⟨by rw [hc]; exact hm.1.1.1, hm.1.1.2⟩, hm.1.2⟩, hm.2⟩

def theOuterCM (F11 Front : Outer L2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : Nat) : Outer L2 :=
  OuterAll.prod (OuterAll.C16.theOuter F11 Front) (capOuterM M L)

/-- `OuterAll.Laws` and its C16 twin `OuterAll.C16.Laws` have the same two fields. -/
theorem lawsC16_of {O : Outer L2} (h : OuterAll.Laws O) : OuterAll.C16.Laws O := ⟨h.refl, h.trans⟩

theorem laws_of_C16 {O : Outer L2} (h : OuterAll.C16.Laws O) : OuterAll.Laws O := ⟨h.refl, h.trans⟩

/-- `theOuterCM`'s cells, unfolded: the three parts of `theOuter`, then the cap words with the tie. -/
theorem theOuterCM_cells (F11 Front : Outer L2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : Nat) (S B : BitVec 64)
    (σ : St L2) (o : (theOuterCM F11 Front M L).O) :
    (theOuterCM F11 Front M L).cells S B σ o =
      ((OuterAll.C16.theOuter F11 Front).cells S B σ o.1 ∗ (⌜CapPureM M L σ o.2⌝ ∗ capWords S o.2)) :=
  rfl

/-- `theOuterCM`'s `grows`: the three parts' and the cap ghost unchanged. -/
theorem theOuterCM_grows {F11 Front : Outer L2} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L : Nat} {σ σ' : St L2}
    {o o' : (theOuterCM F11 Front M L).O} :
    (theOuterCM F11 Front M L).grows σ o σ' o' ↔
      ((OuterAll.C16.theOuter F11 Front).grows σ o.1 σ' o'.1 ∧ o'.2 = o.2) :=
  Iff.rfl

end ConLecheX86.F2.Compose.OuterCap
