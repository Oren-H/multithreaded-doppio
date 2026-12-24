import ConLecheX86.F2.Prove.F9.FlushInstTheMAt
import ConLecheX86.F2.Prove.F9.EdgeWords
import ConLecheX86.F2.Prove.View.StkWhole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Hand.Kept
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.F2.Prove.View.WholeM (keptCellsW setXs headW memNSw keptCellsW_head tblAll_eq_sw keptOKW_setXs)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLawsR topW fvW)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (VW VRW RestW PureW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushR (StartCells StartStep)

namespace ConLecheX86.F2.Prove.F9.FlushInst

def startW (w : HmWords) : HmWords := { w with mqPlace := 4294967295#32, mqCred := 0#64, mqGate := 0#64 }

/-- The kept part with those words. -/
def startK (k : KeptW) : KeptW := setXs k { k.mem.fr.xs with w := startW k.mem.fr.xs.w }

/-- The other single words' cells. -/
def OtherW (S : BitVec 64) (w : HmWords) : SepProp :=
  ((S + 3748#64) ↦₃₂ (0#32 : BitVec 32)) ∗ ((S + 3752#64) ↦₆₄ w.sumOff) ∗ ((S + 3760#64) ↦₆₄ w.deepOpen) ∗ ((S + 3768#64) ↦₆₄ w.deepSeen) ∗ ((S + 3848#64) ↦₆₄ w.headOn)

set_option maxRecDepth 4000 in
theorem hmW_split (S : BitVec 64) (w : HmWords) : HmW.cells S w = (StartCells S w.mqPlace w.mqCred w.mqGate ∗ OtherW S w) := by
  simp only [HmW.cells, StartCells, OtherW]
  ac_rfl

section
variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2)

/-- **The outer part's cells do not read the reduction state** beside its store. -/
def OuterWords : Prop := ∀ (S B : BitVec 64) (σ : St L2) (rs : RState) (o : O.O), rs.store = σ.core.store → O.cells S B { σ with core := rs } o = O.cells S B σ o

def startSt (σ : St L2) (g : DG O) : St L2 := { σ with core := { σ.core with hm := { σ.core.hm with w := startW g.w.kept.mem.fr.xs.w } } }

/-- Its layout. -/
def startLay (g : DG O) : DG O := { g with w := { g.w with kept := startK g.w.kept } }

/-- The view without the three words. -/
def StartRest (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  (((S + 1256#64) ↦₆₄ topW O S B g) ∗ ConLecheX86.Prove.Store.StoreCells2 B S g.w.img ∗ ConLecheX86.F2.Prove.View.wT.cells S g.w.tv ∗
    ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S g.w.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    headW M S g.w.kept ∗ memNSw S g.w.kept.mem ∗ OtherW S g.w.kept.mem.fr.xs.w) ∗ RestW O M S B σ g

set_option maxRecDepth 4000 in
theorem vw_start (S B : BitVec 64) (σ : St L2) (g : DG O) :
    VW O M S B σ g = (StartCells S g.w.kept.mem.fr.xs.w.mqPlace g.w.kept.mem.fr.xs.w.mqCred g.w.kept.mem.fr.xs.w.mqGate ∗ StartRest M O S B σ g) := by
  simp only [VW, VRW, keptCellsW_head, tblAll_eq_sw, hmW_split, StartRest]
  ac_rfl

variable {O} in
theorem pureW_start {S B : BitVec 64} {σ : St L2} {g : DG O} (h : PureW O M S B σ g) : PureW O M S B (startSt O σ g) (startLay O g) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ha, hr⟩ := h
  exact ⟨⟨h1, h2, h3, h4, keptOKW_setXs h5 (h5.2.mem.2.2.2.2.2.2.1.setW _)⟩, ha, hr⟩

theorem vw_start_fill (hO : OuterWords O) (S B : BitVec 64) (σ : St L2) (g : DG O) :
    StartCells S 4294967295#32 0#64 0#64 ∗ StartRest M O S B σ g ⊢ VW O M S B (startSt O σ g) (startLay O g) := by
  rw [vw_start]
  refine sepConj_mono_right (sepConj_mono_right ?_)
  unfold RestW
  rw [show O.cells S B (startSt O σ g) (startLay O g).o = O.cells S B σ g.o from hO S B σ _ g.o rfl]
  refine sepConj_mono_right (sepConj_mono_right ?_)
  exact fun h hh => ⟨hh.1, pureW_start M hh.2⟩

variable {O} in
/-- The boundary's invariant does not read the words. -/
theorem invW_start {σ : St L2} (g : DG O) (h : ConLecheX86.F2.Prove.F9.ClCheckCap.InvW σ) : ConLecheX86.F2.Prove.F9.ClCheckCap.InvW (startSt O σ g) := by
  obtain ⟨P, hB⟩ := h
  exact ⟨P, { hB with kok := ⟨hB.kok.flag, hB.kok.closed, hB.kok.up.hm _ rfl⟩ }⟩

/-- The outer part of the cap words does not read the reduction state, when its two parts do not. -/
theorem outerWords_cap {F11 Front : Outer L2} (Lw : Nat) (h1 : OuterWords F11) (h2 : OuterWords Front) : OuterWords (theOuterCM F11 Front M Lw) := by
  intro S B σ rs o h
  rw [show rs = ({ rs with store := σ.core.store } : RState) from by rw [← h]]
  have e1 := fun o => h1 S B σ { rs with store := σ.core.store } o rfl
  have e2 := fun o => h2 S B σ { rs with store := σ.core.store } o rfl
  simp only [ConLecheX86.F2.Compose.OuterCap.theOuterCM_cells, ConLecheX86.F2.Compose.OuterAll.C16.theOuter, ConLecheX86.F2.Compose.OuterAll.C16.prod, e1, e2]
  rfl

variable (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB)

def startAt (hO : OuterWords (theOuterCM F11 Front M Lw)) (DFA : DeclFacts2At M L2) : StartStep (theFlushCMAt M F11 Front Lw L DFA) where
  pl _ g := g.w.kept.mem.fr.xs.w.mqPlace
  cr _ g := g.w.kept.mem.fr.xs.w.mqCred
  gt _ g := g.w.kept.mem.fr.xs.w.mqGate
  rest S B σ g := StartRest M (theOuterCM F11 Front M Lw) S B σ g
  split S B σ g := vw_start M (theOuterCM F11 Front M Lw) S B σ g
  st σ g := startSt (theOuterCM F11 Front M Lw) σ g
  lay _ g := startLay (theOuterCM F11 Front M Lw) g
  fill S B σ g _ := vw_start_fill M (theOuterCM F11 Front M Lw) hO S B σ g
  fl σ g _ := ⟨.inr ⟨{ σ.core with hm := { σ.core.hm with w := startW g.w.kept.mem.fr.xs.w } }, startK g.w.kept, rfl, fun h => h, rfl, rfl⟩, rfl, fun hI => ⟨invW_start g hI, rfl, rfl⟩⟩
  lo _ _ _ _ h := h
  small _ _ _ _ _ := rfl

end

end ConLecheX86.F2.Prove.F9.FlushInst
