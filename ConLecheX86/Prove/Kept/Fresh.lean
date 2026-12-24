import ConLecheX86.Prove.Kept.ResWalkDefs
import ConLecheX86.Prove.Store.Acc

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.Prove.Kept.Fresh

def kfB0 : Program := ⸨prog|
kr_fresh:
    cmpq $0, 536(%r14)
    jne kr_fresh__phase
    subq $8, %rsp
    callq res_walk
    addq $8, %rsp
    xorl $1, %eax
    retq⸩

def freshStore (st : Store) (V : EnvV) (h : Handle) : Option Store :=
  if V.ovl.isEmpty then (resMarkH st V st.natRes st.strRes h).map (·.2) else some st

/-- The ghost of a call of `kr_fresh`: the store and its image, the view, the words `S_OVL_N`, `S_LIT_RES`,
`S_STACK_LIMIT`, the stack area's lowest byte and the node. -/
structure FArgs where
  st : Store
  img : StoreImg
  V : EnvV
  ovl : BitVec 64
  lit : BitVec 64
  lim : BitVec 64
  lo : BitVec 64
  h : Handle

variable [XHost]

end ConLecheX86.Prove.Kept.Fresh
