import ConLecheX86.M4a.ResWalk
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.GiveUp
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.Prove.Kept.Fresh

/-! ## The views -/

def NameOK (st : Store) (V : EnvV) (ws : List (BitVec 64)) : Prop :=
  ∀ n : Handle, (st.decodeN n).isSome → ((ws.getD (n + 2) 0#64).toNat % 2 ^ 32 ≠ 0 ↔ (V.findV st n).isSome)

/-- **What the walk does to the words**: the length is kept; every word is unchanged or is the header of a live
node with bit 10 (F_NRES) cleared. -/
def FreshW (st : Store) (ws ws' : List (BitVec 64)) : Prop :=
  ws'.length = ws.length ∧ ∀ j : Nat, ws'.getD j 0#64 = ws.getD j 0#64 ∨
    ((st.node? j).isSome ∧ ws'.getD j 0#64 = ws.getD j 0#64 &&& ~~~1024#64)

variable [XHost]

end ConLecheX86.Prove.Kept.Fresh
