import ConLecheX86.Prove.F10.FrMainCode
import ConLecheX86.Prove.F10.BiInit.Defs
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F10.PrepC
import X86WP.Heap.LendContract
import ConLecheX86.Prove.Pins.Init
import ConLecheX86.M6.BuiltinLink
import ConLecheX86.Prove.F1.PgView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.PgView
open ConLecheX86.Prove.F10.BiInit (BiTabs biInitC BiCells HCells RoCells HRel NameW2 boolW)
open ConLecheX86.Prove.F10.ResetIds (frResetC IdsRoom)
open ConLecheX86.Prove.F10.Prep (HoistSpec OrderImg OrderCells OrderAcc ofOrder prPrepC)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.Prove.F10.FrMain

/-! ## The name flags -/

/-- **The name-flag invariant** of an arena image: word 2 of every live name node is
its con-leche flag in byte 4 and 0 elsewhere (no declaration installed during the front), and every name with a
nonzero flag is in the store (so a name made later is not one of them). -/
def FlagsOK (st : Store) (ws : List (BitVec 64)) : Prop :=
  (∀ h n, st.decodeN h = some n → ws.getD (h + 2) 0#64 = BitVec.ofNat 64 ((ConLecheX86.Link.flagOf n).toNat * 2 ^ 32)) ∧
  (∀ n, ConLecheX86.Link.flagOf n ≠ 0 → ∃ h, st.decodeN h = some n)

def frV (T : BiTabs) : Tables where
  Img := T.V.Img
  cells := T.V.cells
  ok st img vi := T.V.ok st img vi ∧ FlagsOK st img.ws ∧ BiInit.ElW2 st img.ws ∧ BiInit.ConstW3 st img.ws ∧
    ∀ h, st.declOf h = 0
  acc := T.V.acc
  noro := T.V.noro

/-- What the table run leaves of the flags (M6's `biInitT_spec` on the pinned table): the FLAG list answers
`flagOf` on every live name, and every flagged name is live. -/
def BiFlags {T : BiTabs} (x : BiInit.Args T) : Prop :=
  ∀ rN, runSteps x.bs x.mws x.r0 = some rN →
    (∀ h n, rN.st.decodeN h = some n → flagT rN.flags h = (ConLecheX86.Link.flagOf n).toNat) ∧
    (∀ n, ConLecheX86.Link.flagOf n ≠ 0 → ∃ h, rN.st.decodeN h = some n)

/-! ## The prelude -/

/-! ## The contract -/

/-- The ghost values of a call: bi_init's (the store, its images, the H slots, the table), the id maps', the
reader's rest, TAIL's base, the input (`S_IN` and its bytes), the old `S_DECL_IN0`, ORDER's, the hoist area's,
the four pin words' old values. -/
structure Args (T : BiTabs) (F : RestFam) (H : HoistSpec) where
  bi : BiInit.Args T
  ids : IdImg
  wi : F.Img
  tb : BitVec 64
  inA : BitVec 64
  inB : List (BitVec 8)
  i0 : BitVec 64
  o : OrderImg
  hi : H.Img
  pa : BitVec 64
  pl : BitVec 64
  c0 : BitVec 64
  d0 : BitVec 64

variable [XHost]

/-- The `.rodata` labels of the prelude's bytes and their count. -/
abbrev preA : BitVec 64 := (Kraken.Labels.label! "fr_main__prelude_text").toBitVec
abbrev preLenA : BitVec 64 := (Kraken.Labels.label! "fr_main__prelude_len").toBitVec

/-- What pr_hoist's view may ask at fr_main's call of pr_prepare: the store's image, DECL, the name flags, every
record decoding. -/
def NeedsFrom (st : Store) (img : StoreImg) (all : Array DeclH) (d : DeclImg) : Prop :=
  StoreImgOK st img ∧ DeclsOK all d ∧ FlagsOK st img.ws ∧ ∀ r ∈ all.toList, (st.decD r).isSome

end ConLecheX86.Prove.F10.FrMain
