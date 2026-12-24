import ConLecheX86.Prove.F11.Drv.MemberFlagsSpec
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Lvl.Zeroness

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Prove.F11.Drv.BlockFlagsCheck

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.Store ConLecheX86.Prove.Env

/-- **The classes of an RD**: `Ms` as `RD_NCLS` TMAJ records from
`RD_MS`, 64 bytes each, with the fields `ib_block_flags_check` reads: `TMAJ_IND`, `TMAJ_MEMBER`, `TMAJ_NCTORS` and
the constructors' CS entries at `TMAJ_CTORS` (`CS_NF`). -/
def RdMsIn (R : RO) (rd : BitVec 64) (Ms : List TargetMajor) : Prop :=
  ∃ rdw : List (BitVec 64), InRO R rd rdw ∧ rdw.length = 4 ∧ (hi32 rdw 0).toNat = Ms.length ∧
    ∀ j (hj : j < Ms.length), ∃ tw cw : List (BitVec 64),
      InRO R (rdw.getD 3 0#64 + BitVec.ofNat 64 (64 * j)) tw ∧ tw.length = 8 ∧ TmInd Ms[j] tw ∧
        TmMemberS Ms[j] tw ∧ TmNCtorsS Ms[j] tw ∧ InRO R (tmCtorsS tw) cw ∧ CsAt Ms[j].ctors cw

/-- The ghost values of a call. -/
structure BFArgs (σ : Type) [IndCtx σ] where
  /-- the model state (its store is `st`) -/
  s : σ
  S : BitVec 64
  B : BitVec 64
  st : Store
  img : StoreImg
  /-- the environment's image and view (the overlay as the caller has it: the pass's `env1`) -/
  e : EnvImg
  fe : EnvV
  /-- the stack area's lowest byte and the limit word -/
  lo : BitVec 64
  lim : BitVec 64
  /-- the result sort's level -/
  l : ConLeche.Level
  R : RO
  p : BlockShape
  a : BitVec 64
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  cw : List (BitVec 64)
  isRec : Bool
  rd : BitVec 64
  Ms : List TargetMajor

variable {σ : Type} [IndCtx σ]

variable [XHost]

end ConLecheX86.Prove.F11.Drv.BlockFlagsCheck
