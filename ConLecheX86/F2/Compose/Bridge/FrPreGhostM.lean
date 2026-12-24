import ConLecheX86.Prove.F9.FrPreWords
import ConLecheX86.Compose.Bridge.FrPreSplitM
import ConLecheX86.Compose.Bridge.FrPreSplit3M
import ConLecheX86.Prove.F10.HoistPX
import ConLecheX86.Prove.F9.RoChunks113
import ConLecheX86.Isa.DirImageBytes
import ConLecheX86.Compose.Bridge.FrPreGhost
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Compose.Bridge.FrPreIdsImg
import ConLecheX86.F2.Prove.F10.FrMainC
import ConLecheX86.F2.Prove.F9.FrPreLCellsM
import ConLecheX86.F2.Compose.Values.FrPreDeclM
import ConLecheX86.F2.Compose.Values.FrPreM
import ConLecheX86.F2.Compose.Bridge.FrPreHcellsM
import ConLecheX86.Prove.F9.FrPreLCellsM
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP
open ConLecheX86.Check (CallArgs bytesOf)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs)
open ConLecheX86.F2.Prove.F1.PgView (lineF)
open ConLecheX86.F2.Prove.F10.Hoist (hoistV)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.F0.LayoutM (img0M)

namespace ConLecheX86.F2.Compose.Bridge.FrPreGhostM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

def biGM (M : LMap) (T : BiTabs) (vi : T.V.Img) (a : CallArgs) :
    ConLecheX86.F2.Prove.F10.BiInit.Args T where
  st := ConLecheX86.Model.Store.empty2 M.arenaLimit
  img := img0M M (Wof a) a.b.size
  vi := vi
  hs := List.replicate ConLecheX86.Model.Layout.C_BIH 0
  bt := 0#64
  bf := 0#64
  ws := ConLecheX86.Model.Builtin.biSteps.map (BitVec.ofNat 64)
  bs := ConLecheX86.Model.Builtin.biStrs
  H0 := ConLecheX86.Model.Builtin.emptyH
  fl0 := []
  g0 := ⟨ConLecheX86.Link.emptyG, []⟩

/-- **The model's step words are THE pinned table**, over the map: `biGM`'s table is `biG`'s, so this is
`FrPreGhost.biG_mws` at the same words. -/
theorem biGM_mws (M : LMap) (T : BiTabs) (vi : T.V.Img) (a : CallArgs) :
    (biGM M T vi a).mws = ConLecheX86.Model.Builtin.biSteps := by
  show (ConLecheX86.Model.Builtin.biSteps.map (BitVec.ofNat 64)).map BitVec.toNat = _
  rw [List.map_map]
  conv => rhs; rw [← List.map_id ConLecheX86.Model.Builtin.biSteps]
  refine List.map_congr_left ?_
  intro w hw
  simp only [Function.comp_apply, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (ConLecheX86.Compose.Bridge.FrPreGhost.biSteps_lt w hw)

variable [XHost]

/-- **The junction ghost over the map**: `fr_main`'s ghost values at `cl_check`'s call, read off the map the
layout chose instead of the full map's constants. -/
def xg (M : LMap) (T : BiTabs) (vi : CallArgs → T.V.Img) (a : CallArgs) :
    ConLecheX86.F2.Prove.F10.FrMain.Args T lineF hoistV where
  bi := biGM M T (vi a) a
  ids := ConLecheX86.F2.Compose.Bridge.FrPreIdsM.idsImg0 M (Wof a) (ConLecheX86.Hand.Prove.F0.XlimWord.xlimM M a.b.size)
  wi := ConLecheX86.F2.Prove.F9.FrPreLCellsM.wiOf M (Wof a)
    (ConLecheX86.F2.Compose.Values.FrPreDeclM.declImg0 M (Wof a))
  tb := at' (Wof a) M.tail
  inA := a.inp
  inB := bytesOf a.b
  i0 := 0#64
  o := ConLecheX86.F2.Compose.Values.FrPreM.orderGhost M (Wof a)
  hi := ConLecheX86.Compose.Bridge.FrPreHcellsM.hiW M.toLMap (Wof a)
  pa := 0#64
  pl := 0#64
  c0 := 0#64
  d0 := 0#64

section Fields
variable (M : LMap) (T : BiTabs) (vi : CallArgs → T.V.Img) (a : CallArgs)

/-- The entry image of the ghost's `bi_init` arguments, over the map. -/
theorem xg_bi_img : (xg M T vi a).bi.img = img0M M (Wof a) a.b.size := rfl

theorem xg_bi_vi : (xg M T vi a).bi.vi = vi a := rfl

end Fields

end ConLecheX86.F2.Compose.Bridge.FrPreGhostM
