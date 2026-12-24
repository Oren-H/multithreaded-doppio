import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.Prove.PinsC16.Spec
import ConLecheX86.M6.PinsLink
import ConLecheX86.Prove.PinsC16.ReadSpec
import ConLecheX86.Compose.OuterPins

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins
open ConLecheX86.Prove.Pins hiding DeclLive DumpArgs DumpG DumpKeep DumpOK EntArgs Env EnvCells PinTabs PinTabsAcc StoreEnvOK TabDec VarArgs
open ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.F9.IfaceWhole (St Outer)

namespace ConLecheX86.Compose.OuterPins.C16

/-- The ghost of the pins' part: the buffer's address, the area's base `W`, PNSET's words, PNBUF's bytes, the
dump's cells. The pin state itself is the state's `σ.pst`. -/
structure PinsG where
  p : BitVec 64
  W : BitVec 64
  recs : List (BitVec 64)
  pb : List (BitVec 8)
  g : DumpG

variable [XHost]

def PinsAccP (σ : St) (o : PinsG) : Prop :=
  RdOK o.p σ.pst.buf.size ∧ WrOK o.W 8388608 ∧ WrOK o.g.sbase o.g.cap ∧
    RdOK ConLecheX86.Prove.F1.PsStr.clsAddr 512 ∧ PinTabsAcc

/-- The pure facts of the part at a state. The last two conjuncts are the carry the whole view's `PinsVI` needs
and nothing else supplied: the two inline handles decode
to the anonymous name and the zero level (`InlineOK`, from `bi_init`'s `WKOK`, kept as the store grows by
`InlineOK.ext`; `pnVariantC` asks it of its caller as part of `StoreOK` and hands it back), and the part's static
access facts. -/
def PinsPure (σ : St) (o : PinsG) : Prop :=
  PinOK o.p σ.pst o.recs ∧ o.pb.length = 4194304 ∧ o.W.toNat + 8388608 < 2 ^ 64 ∧ DumpOK o.g ∧
    ConLecheX86.Link.PinInv σ.rs.store σ.pst ∧ σ.pins = pinsOfBuf σ.pst.buf ∧
    ConLecheX86.Link.InlineOK σ.rs.store σ.inl.1 σ.inl.2 ∧ PinsAccP σ o

/-- The dump's cells without the literal word `S + 704` (which the whole view's kept cells hold). -/
def DumpCellsR (S W : BitVec 64) (g : DumpG) : SepProp :=
  ((S + 840#64) ↦₆₄ W) ∗ ScratchCells W g.scr ∗ ((S + 864#64) ↦₆₄* g.slot) ∗
    ((S + 1616#64) ↦₆₄ g.sbase) ∗ ((S + 2176#64) ↦₆₄ BitVec.ofNat 64 g.cap) ∗ (g.sbase ↦ₛ g.sbuf) ∗
    (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ PinTabs

/-- **The dump's cells are the literal word and the rest**. -/
theorem dumpCells_split (S W : BitVec 64) (g : DumpG) :
    DumpCellsV S W g = (ConLecheX86.Prove.Store.LitCell S g.lr ∗ DumpCellsR S W g) := by
  simp only [DumpCellsV, DumpCellsR]
  ac_rfl

/-- The memory of the part (`pnVariantC`'s pre without `WholeCells` and without `LitCell S g.lr`). -/
def PinsMem (S : BitVec 64) (σ : St) (o : PinsG) : SepProp :=
  PinWords S o.p σ.pst ∗ (o.p ↦ᵣ bitsOf σ.pst.buf) ∗ (o.W ↦₆₄* o.recs) ∗ ((o.W + 2097152#64) ↦ₛ o.pb) ∗
    DumpCellsR S o.W o.g

/-- **The cells of the part** at `(S, B)` = (r14, r15). -/
def cells (S _B : BitVec 64) (σ : St) (o : PinsG) : SepProp :=
  ⌜PinsPure σ o⌝ ∗ PinsMem S σ o

/-- **What an install keeps of the part** (reflexive and transitive: `grows_refl`, `grows_trans`). -/
def grows (σ : St) (o : PinsG) (σ' : St) (o' : PinsG) : Prop :=
  o'.p = o.p ∧ o'.W = o.W ∧ σ'.pst.buf = σ.pst.buf ∧ DumpKeep o.g o'.g

omit [XHost] in
theorem grows_refl (σ : St) (o : PinsG) : grows σ o σ o := ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

omit [XHost] in
theorem grows_trans {a b c : St} {oa ob oc : PinsG} (h1 : grows a oa b ob) (h2 : grows b ob c oc) :
    grows a oa c oc :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    ⟨h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩⟩

/-- **The pins' part as an `Outer`.** -/
def outer : Outer where
  O := PinsG
  cells := cells
  grows := grows
  grows_refl := grows_refl
  grows_trans := grows_trans

end ConLecheX86.Compose.OuterPins.C16
