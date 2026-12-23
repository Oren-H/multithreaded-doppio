import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.Prove.F11.Tbl.Code

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2

namespace ConLecheX86.Prove.F11.Drv

theorem TabsQV_of_words [XHost] (pa : BitVec 64) (p : BlockShape) (ts : List ProjTableH) (rt rt' : BitVec 64)
    (ws : List (BitVec 64)) (hq : Tbl.TQAt pa p ts rt ws) (hlen : 8 * ws.length = rt'.toNat - rt.toNat)
    (hrd : RdOK rt (8 * ws.length)) :
    Tbl.TQCells rt ws ⊢ TabsQV pa p rt ts rt rt' := by
  refine Entails.sepExists_right ws ?_
  intro hh hp
  rw [pure_sepConj]
  exact ⟨⟨hq, hlen, rfl, hrd⟩, hp⟩

end ConLecheX86.Prove.F11.Drv
