import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F1.Masks
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F1.IdMaps
import ConLecheX86.Hand.Prove.F0.MasksLayout

open Kraken.X64

open ConLecheX86.Prove.F1.Apply (IdImg)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Bridge.FrPreIdsM

def idsImg0 (M : LMap) (W : BitVec 64) (xl : Nat) : IdImg where
  nm := ⟨at' W M.nmap, List.replicate M.cIdmap 0⟩
  lv := ⟨at' W M.lmap, List.replicate (M.cIdmap - xl) 0⟩
  ex := ⟨at' W M.emap, List.replicate M.cIdmap 0⟩
  nn := 0
  nl := 0
  ne := 0
  cap := M.cIdmap - xl
  exm := List.replicate xl 0
  lvm := List.replicate ConLecheX86.Hand.Prove.F0.MasksLayout.LMSK_WORDS 0
  tab := ConLecheX86.F2.Prove.F1.Masks.NTab.empty
  xl := xl

end ConLecheX86.F2.Compose.Bridge.FrPreIdsM
