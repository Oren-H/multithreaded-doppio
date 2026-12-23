import ConLecheX86.Compose.Bridge.FrPreHcells
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.FrMainPure
import ConLecheX86.Prove.F10.FrMainPure
import ConLecheX86.Prove.F9.ClPartsEL
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Model.Prep ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F10.Prep (nflag)
open ConLecheX86.Prove.F10.Hoist (HImg HCells HAcc depsA depsBytes opName opNames)
open ConLecheX86.F2.Prove.F10.Hoist (HNeeds OpFlag hoistV)
open ConLecheX86.Prove.F10.FrMain (fm_names_dec)
open ConLecheX86.F2.Prove.F10.FrMain (NeedsFrom FlagsOK fm_words_of_decodeN fm_nflag_of)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc zbytes padOf_lt wr_from wr_at)
open ConLecheX86.Prove.F9.ClCheck.EL (ElOK)
open ConLecheX86.Model.Layout (W_HOISTIX C_HOISTIX W_END W_S S_HOISTIX_BASE)
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas zeroAreas_single at')

namespace ConLecheX86.F2.Compose.Bridge.FrPreHcells
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open ConLecheX86.Compose.Bridge.FrPreHcells (hiW hiOf wk_op_flag opName_flag flagOf_op)

/-! ## The finite check on the op flags -/

/-! ## The ghost and the three facts -/

variable [XHost]

omit [XHost] in
/-- One op flag of a decoding name, from the name-flag invariant and the store's name lookup. -/
theorem opFlag_of {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) (hfl : FlagsOK st img.us) {n : Handle}
    (hd : (st.decodeN n).isSome) : OpFlag img.us st n := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.1 hd
  refine ⟨fm_words_of_decodeN hok hd, fun g hg => ?_⟩
  rw [fm_nflag_of hfl hN]
  constructor
  · intro h
    rw [← flagOf_op hg h]
    exact ConLecheX86.Link.Prep.findN?_complete hok.wf hN
  · intro h
    have h2 := ConLecheX86.Link.Prep.findN?_sound hok.wf h
    rw [hN] at h2
    cases h2
    exact opName_flag g hg

end ConLecheX86.F2.Compose.Bridge.FrPreHcells
