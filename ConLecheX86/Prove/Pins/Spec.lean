import ConLecheX86.Prove.Pins.View
import ConLecheX86.Prove.Pins.ReadSpec
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Pins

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

/-- Its sizes. -/
def DumpOK (g : DumpG) : Prop := ScratchOK g.scr ∧ g.slot.length = 2 ∧ g.sbuf.length = 2 ^ 28

/-- What a call keeps of it: the read-only base word and the literal word at `S + 704` (the readers only read it;
`EnvKeep`, `EnvKeepB`), so the whole view can lend that cell and take it back unchanged. -/
def DumpKeep (g g' : DumpG) : Prop := g'.sbase = g.sbase ∧ g'.lr = g.lr

/-! ## `pn_dump` -/

/-- The ghost values of a call of `pn_dump`. -/
structure DumpArgs where
  st : Store
  w : WholeImg
  anonH : Handle
  lzH : Handle
  /-- PNBUF: the slice's bytes `D`, then the sentinel LF, then 15 readable bytes. -/
  buf : BitVec 64
  D : List (BitVec 8)
  pad : List (BitVec 8)
  /-- The record being filled (256 words). -/
  rp : BitVec 64
  rws : List (BitVec 64)
  W : BitVec 64
  g : DumpG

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

end ConLecheX86.Prove.Pins
