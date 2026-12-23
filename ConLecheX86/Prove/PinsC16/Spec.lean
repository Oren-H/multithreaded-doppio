import ConLecheX86.Prove.Pins.View
import ConLecheX86.Prove.PinsC16.ReadSpec
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.Prove.Pins.Spec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins

variable [XHost]

/-! ## The read-only tables of the pin reader's texts (`.rodata`) -/

/-- The four tables of `pn_dump`, `pn_op`, `pn_blob`, `pn_idname` at their labels (read-only). -/
def PinTabs : SepProp :=
  ((Kraken.Labels.label! "pn_dump__lits").toBitVec ↦ᵣ Tabs.dumpLits) ∗
    ((Kraken.Labels.label! "pn_op__hoff").toBitVec ↦ᵣ Tabs.opHoff) ∗
    ((Kraken.Labels.label! "pn_op__hlen").toBitVec ↦ᵣ Tabs.opHlen) ∗
    ((Kraken.Labels.label! "pn_op__field").toBitVec ↦ᵣ Tabs.opField) ∗
    ((Kraken.Labels.label! "pn_op__lits").toBitVec ↦ᵣ Tabs.opLits) ∗
    ((Kraken.Labels.label! "pn_blob__lits").toBitVec ↦ᵣ Tabs.blobLits) ∗
    ((Kraken.Labels.label! "pn_idname__cls").toBitVec ↦ᵣ Tabs.idnameCls)

/-- The tables are readable. -/
def PinTabsAcc : Prop :=
  RdOK (Kraken.Labels.label! "pn_dump__lits").toBitVec 205 ∧
    RdOK (Kraken.Labels.label! "pn_op__hoff").toBitVec 22 ∧
    RdOK (Kraken.Labels.label! "pn_op__hlen").toBitVec 11 ∧
    RdOK (Kraken.Labels.label! "pn_op__field").toBitVec 11 ∧
    RdOK (Kraken.Labels.label! "pn_op__lits").toBitVec 407 ∧
    RdOK (Kraken.Labels.label! "pn_blob__lits").toBitVec 27 ∧
    RdOK (Kraken.Labels.label! "pn_idname__cls").toBitVec 256

/-! ## The memory of the dump reader's callees, besides the store -/

/-- Its ghost contents: the scratch (PNLL, PNTMP), the string slot `S_PN_SLOT` (2 words), the string reader's
buffer (its base word at `S + 1616`, R0 `S_STRBUF_BASE`, read-only; `2^28` bytes, R0 `C_STRBUF`) and the
literal word `S_LIT_RES` (`S + 704`). The class table `ps_str__cls` is fixed (`F1.PsStr.clsBytes`). -/
structure DumpG where
  scr : Scratch
  slot : List (BitVec 64)
  sbase : BitVec 64
  sbuf : List (BitVec 8)
  lr : BitVec 64
  cap : Nat

/-- The readers' `Env` of it, with the pin area's base `W`. -/
def envOf (W : BitVec 64) (g : DumpG) : Env := ⟨W, g.scr, g.slot, g.sbase, g.sbuf, g.lr, g.cap⟩

/-- Its cells (`W` = the pins area, `S` = the state block). -/
def DumpCells (S W : BitVec 64) (g : DumpG) : SepProp :=
  ((S + 840#64) ↦₆₄ W) ∗ ScratchCells W g.scr ∗ ((S + 864#64) ↦₆₄* g.slot) ∗
    ((S + 1616#64) ↦₆₄ᵣ g.sbase) ∗ (g.sbase ↦ₛ g.sbuf) ∗ (F1.PsStr.clsAddr ↦ᵣ F1.PsStr.clsBytes) ∗
    LitCell S g.lr ∗ ((S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 g.cap) ∗ PinTabs

/-- **`pn_variant`'s form of them**: the same cells with STRBUF's base word `S + 1616` WRITABLE. `pn_variant`
never reads or writes the word; it holds it as the program's state block does (the front's `LCells`) and lends it
read-only to `pn_dump` (`Variant.d_lend`), whose contract and callees' contracts keep the read-only form. -/
def DumpCellsV (S W : BitVec 64) (g : DumpG) : SepProp :=
  ((S + 840#64) ↦₆₄ W) ∗ ScratchCells W g.scr ∗ ((S + 864#64) ↦₆₄* g.slot) ∗
    ((S + 1616#64) ↦₆₄ g.sbase) ∗ (g.sbase ↦ₛ g.sbuf) ∗ (F1.PsStr.clsAddr ↦ᵣ F1.PsStr.clsBytes) ∗
    LitCell S g.lr ∗ ((S + 2176#64) ↦₆₄ BitVec.ofNat 64 g.cap) ∗ PinTabs

/-- Its sizes. -/
def DumpOK (g : DumpG) : Prop :=
  ScratchOK g.scr ∧ g.slot.length = 2 ∧ (g.sbuf.length = g.cap ∧ 0 < g.cap ∧ g.cap ≤ 2 ^ 28)

omit [XHost] in
/-- With the base's room, they are the readers' sizes. -/
theorem envOK_of_dump {W : BitVec 64} {g : DumpG} (hg : DumpOK g) (hW : W.toNat + 2 ^ 23 < 2 ^ 64) :
    EnvOK (envOf W g) :=
  ⟨hg.1, hg.2.1, hg.2.2, hW⟩

/-- What a call keeps of it: the read-only base word and the literal word at `S + 704` (the readers only read it;
`EnvKeep`, `EnvKeepB`), so the whole view can lend that cell and take it back unchanged. -/
def DumpKeep (g g' : DumpG) : Prop := g'.sbase = g.sbase ∧ g'.lr = g.lr ∧ g'.cap = g.cap

/-- Its access facts: the readers' (`EnvAcc`) and the tables readable. -/
def DumpAcc (S W : BitVec 64) (g : DumpG) : Prop :=
  EnvAcc S (envOf W g) ∧ PinTabsAcc

/-! ## `pn_dump` -/

/-! ## `pn_variant` -/

/-- The ghost values of a call of `pn_variant`. -/
structure VarArgs where
  st : Store
  w : WholeImg
  anonH : Handle
  lzH : Handle
  k : Nat
  /-- The pin state (M6's cursor), the buffer's address. -/
  ps : PinSt
  p : BitVec 64
  /-- The pins area `W` (`S_PN_BASE`), PNSET's words, PNBUF's bytes (4 MiB at `W + 2 MiB`). -/
  W : BitVec 64
  recs : List (BitVec 64)
  pb : List (BitVec 8)
  g : DumpG

/-- What `pn_variant` answers in `rax` for M6's answer `r`. -/
def VarRes (W : BitVec 64) (k : Nat) (r : Option PinSetH) (rax : BitVec 64) : Prop :=
  match r with
  | none => rax = 0#64
  | some _ => rax = W + BitVec.ofNat 64 (2048 * k)

end ConLecheX86.Prove.PinsC16
