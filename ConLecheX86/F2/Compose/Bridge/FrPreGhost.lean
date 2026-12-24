import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Compose.Bridge.FrPreHcells
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86.Prove.F9.FrPreLCells
import ConLecheX86.Compose.Values.FrPreDecl
import ConLecheX86.Prove.F10.PartOrder
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.Bridge.FrPreGhost
import ConLecheX86.F2.Model.Layout

open Kraken.X64

open X86WP
open ConLecheX86.Check (CallArgs bytesOf)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Prove.F0.Layout (img0)
open ConLecheX86.F2.Model.Layout (W_TAIL C_BIH C_ARENA_WORDS)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.F2.Prove.F1.PgView (lineF)
open ConLecheX86.F2.Prove.F10.Hoist (hoistV)

namespace ConLecheX86.F2.Compose.Bridge.FrPreGhost
open_if_ns ConLecheX86.Compose.Bridge.FrPreGhost
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

def biG (T : BiTabs) (vi : T.V.Img) (a : CallArgs) : F2.Prove.F10.BiInit.Args T where
  st := ConLecheX86.Model.Store.empty2 C_ARENA_WORDS
  img := img0 (Wof a) a.b.size
  vi := vi
  hs := List.replicate C_BIH 0
  bt := 0#64
  bf := 0#64
  ws := ConLecheX86.Model.Builtin.biSteps.map (BitVec.ofNat 64)
  bs := ConLecheX86.Model.Builtin.biStrs
  H0 := ConLecheX86.Model.Builtin.emptyH
  fl0 := []
  g0 := ⟨ConLecheX86.Link.emptyG, []⟩

/-- **The model's step words are THE pinned table** (`runSteps x.bi.bs x.bi.mws x.bi.r0` is M6's run). -/
theorem biG_mws (T : BiTabs) (vi : T.V.Img) (a : CallArgs) :
    (biG T vi a).mws = ConLecheX86.Model.Builtin.biSteps := by
  show (ConLecheX86.Model.Builtin.biSteps.map (BitVec.ofNat 64)).map BitVec.toNat = _
  rw [List.map_map]
  conv => rhs; rw [← List.map_id ConLecheX86.Model.Builtin.biSteps]
  refine List.map_congr_left ?_
  intro w hw
  simp only [Function.comp_apply, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (ConLecheX86.Compose.Bridge.FrPreGhost.biSteps_lt w hw)

variable [XHost]

/-! ## The fields, one `rfl` each -/

section Fields
variable (T : BiTabs) (vi : CallArgs → T.V.Img) (a : CallArgs)

end Fields

end ConLecheX86.F2.Compose.Bridge.FrPreGhost

/-! ## The axioms of what this file adds -/
