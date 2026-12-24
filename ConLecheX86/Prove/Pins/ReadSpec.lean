import ConLecheX86.Prove.Pins.View
import ConLecheX86.Prove.Pins.Fresh
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.Prove.F1.PsStr
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Pins

/-! ## The readers' memory besides the store -/

/-- The ghost values of the readers' other cells. -/
structure Env where
  W : BitVec 64
  scr : Scratch
  slot : List (BitVec 64)
  sbase : BitVec 64
  sbuf : List (BitVec 8)
  lr : BitVec 64

variable [XHost]

/-- The cells. -/
def EnvCells (S : BitVec 64) (e : Env) : SepProp :=
  ((S + 840#64) ↦₆₄ e.W) ∗ ScratchCells e.W e.scr ∗ ((S + 864#64) ↦₆₄* e.slot) ∗
    ((S + 1616#64) ↦₆₄ᵣ e.sbase) ∗ (e.sbase ↦ₛ e.sbuf) ∗ (F1.PsStr.clsAddr ↦ᵣ F1.PsStr.clsBytes) ∗
    LitCell S e.lr

/-- A declared handle is below the arena top (true of the real stores: a declared handle is a name node). With
it, a maker that makes a NEW name node (at the old top, word 2 zero) keeps `DeclWordOK`. -/
def DeclLive (st : Store) : Prop :=
  ∀ h : Handle, st.declOf h ≠ 0 → h < st.top

/-- The store facts every reader keeps besides `StoreOK`: the literal word, the declaration words, and that
declared handles are nodes below the top. -/
def StoreEnvOK (st : Store) (w : WholeImg) (e : Env) : Prop :=
  LitResOK st e.lr ∧ DeclWordOK st w.img.ws ∧ DeclLive st

/-- Every handle of a blob's table decodes at its sort (M6's link carries it as `TRel`). -/
def TabDec (st : Store) (tab : Array HVal) : Prop :=
  ∀ j (hj : j < tab.size), match tab[j] with
    | .n h => (st.decodeN h).isSome = true
    | .l h => (st.decodeL h).isSome = true
    | .e h => (st.decodeE h).isSome = true

/-! ## `pn_entry`: one entry line, read, checked and made -/

/-- The ghost values of a call of `pn_entry` (and of `pn_idname`). -/
structure EntArgs where
  p : BitVec 64
  L : List (BitVec 8)
  i : Nat
  st : Store
  w : WholeImg
  anonH : Handle
  lzH : Handle
  e : Env
  tab : Array HVal

/-! ## `pn_idname`: the name of a type pin -/

/-! ## `pn_blob`: one share table, entry by entry -/

end ConLecheX86.Prove.Pins
