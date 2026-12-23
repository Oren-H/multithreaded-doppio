import ConLecheX86.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.Prove.Pins.Init
import ConLecheX86.M6.BuiltinLink
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.FrontPads2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F10.FrMainC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.F2.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open_if_ns ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F10.BiInit (HCells RoCells HRel boolW)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs biInitC BiCells NameW2)
open ConLecheX86.Prove.F1.PsView (nilBytes)
open ConLecheX86.Prove.F1.Lines (splitLines)
open ConLecheX86.Prove.F10.ResetIds (frResetC IdsRoom)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec prPrepC)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.F2.Prove.F10.FrMain
open_if_ns ConLecheX86.Prove.F10.FrMain
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.FrMain

/-! ## The name flags -/

def FlagsOK (st : Store) (us : List (BitVec 32)) : Prop :=
  (∀ h n, st.decodeN h = some n →
    us.getD (h + 4) 0 = 0 ∧ us.getD (h + 5) 0 = BitVec.ofNat 32 (ConLecheX86.Link.flagOf n).toNat) ∧
  (∀ n, ConLecheX86.Link.flagOf n ≠ 0 → ∃ h, st.decodeN h = some n)

def frV (T : BiTabs) : Tables2 where
  Img := T.V.Img
  cells := T.V.cells
  ok st img vi := T.V.ok st img vi ∧ FlagsOK st img.us ∧ ConLecheX86.F2.Prove.F10.BiInit.ElW2 st img.us ∧ ConLecheX86.F2.Prove.F10.BiInit.ConstW3 st img.us ∧
    (∀ h, st.declOf h = 0) ∧ ConLecheX86.Model.Store.FrontPads2 st img.us
  acc := T.V.acc
  noro := T.V.noro

/-- What the table run leaves of the flags (M6's `biInitT_spec` on the pinned table): the FLAG list answers
`flagOf` on every live name, and every flagged name is live. -/
def BiFlags {T : BiTabs} (x : ConLecheX86.F2.Prove.F10.BiInit.Args T) : Prop :=
  ∀ rN, runStepsF2 x.bs x.mws x.r0 = some rN →
    (∀ h n, rN.st.decodeN h = some n → flagT rN.flags h = (ConLecheX86.Link.flagOf n).toNat) ∧
    (∀ n, ConLecheX86.Link.flagOf n ≠ 0 → ∃ h, rN.st.decodeN h = some n)

/-! ## The prelude -/

/-! ## The contract -/

/-- The ghost values of a call: bi_init's (the store, its images, the H slots, the table), the id maps', the
reader's rest, TAIL's base, the input (`S_IN` and its bytes), the old `S_DECL_IN0`, ORDER's, the hoist area's,
the four pin words' old values. -/
structure Args (T : BiTabs) (F : RestFam) (H : HoistSpec) where
  bi : ConLecheX86.F2.Prove.F10.BiInit.Args T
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

/-- What pr_hoist's view may ask at fr_main's call of pr_prepare: the store's image, DECL, the name flags, every
record decoding. -/
def NeedsFrom (st : Store) (img : StoreImg2) (all : Array DeclH) (d : DeclImg) : Prop :=
  StoreImgOK2 st img ∧ DeclsOK all d ∧ FlagsOK st img.us ∧ ∀ r ∈ all.toList, (st.decD r).isSome

end ConLecheX86.F2.Prove.F10.FrMain
