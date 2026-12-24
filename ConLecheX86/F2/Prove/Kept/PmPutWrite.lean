import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.View
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import ConLecheX86.Prove.Kept.PairView
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.PmPut

open ConLecheX86.Prove.Kept

variable [XHost]

def putV (p : PairImg) (a b : Nat) (v : BitVec 64) : PairImg :=
  let j := 4 * p.set a b
  { p with ws := (((p.ws.set (j + 2) (p.word j)).set (j + 3) (p.word (j + 1))).set j (PairImg.key a b)).set (j + 1) v }

/-! ## From `pm_put__skip`: a key's bit stays set -/

end ConLecheX86.F2.Prove.Kept.PmPut
