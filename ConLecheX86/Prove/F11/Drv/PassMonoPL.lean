import ConLecheX86.Prove.F11.Drv.PassSpecE
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.ExtKeep.Tier
import ConLecheX86.Prove.F11.ExtKeep.EnvDecOK
import ConLecheX86.Prove.F11.DgenLiveQ

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv

variable [XHost]

def TailStoreP : PassLive := fun st q =>
  TailStore st q ∧ ∀ h ∈ q.params, LiveE st h

def TailStoreX : PassLive := fun st q =>
  TailStore st q ∧ (∀ h ∈ q.params, LiveE st h) ∧ (∀ e ∈ q.tbl, Dgen.NfLive st e) ∧
    (∀ M ∈ q.cls, Dgen.TmLiveG st M) ∧ ∀ sl ∈ q.rd.slots, Dgen.SlotLive st sl

end ConLecheX86.Prove.F11.Drv
