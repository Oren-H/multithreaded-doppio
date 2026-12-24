import ConLecheX86.F2.Prove.F10.FrMainC
import ConLecheX86.F2.Prove.F10.FrMainFlagRead
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.M1.LinkHC
import ConLecheX86.M5.LinkEntries
import ConLecheX86.M5.PrepLink
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.Prove.F10.FrMainPure

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F10.BiInit (NameW2)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.Prep (nflag KeyFlags)
open ConLecheX86.Prove.F1 (bytesU)

namespace ConLecheX86.F2.Prove.F10.FrMain
open_if_ns ConLecheX86.Prove.F10.FrMain
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.FrMain

/-! ## Helpers -/

theorem nw_name_eq : ConLecheX86.F2.Model.Layout.NW_NAME = 6 :=
  ConLecheX86.F2.Prove.F10.FrMainLayout.flag_byte.2.2.2.2.1

theorem fm_words_of_decodeN {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle}
    (hd : (st.decodeN h).isSome) : h + 6 ≤ img.us.length :=
  nw_name_eq ▸ ConLecheX86.F2.Prove.F10.FrMainFlagRead.fm_units_of_decodeN hok hd

/-- The flag number of a decoded name, read from its node's word 2. -/
theorem fm_nflag_of {st : Store} {us : List (BitVec 32)} (hfl : FlagsOK st us) {h : Handle} {N : Name}
    (hN : st.decodeN h = some N) : nflag us h = (ConLecheX86.Link.flagOf N).toNat % 32 := by
  unfold nflag
  rw [show us.getD (h + 5) 0#32 = us.getD (h + 5) 0 from rfl, (hfl.1 h N hN).2]
  have hlt : (ConLecheX86.Link.flagOf N).toNat < 2 ^ 32 := by
    have := (ConLecheX86.Link.flagOf N).toNat_lt; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-! ## The facts -/

end ConLecheX86.F2.Prove.F10.FrMain
