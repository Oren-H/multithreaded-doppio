import ConLecheX86.Prove.F11.DpinsRecords
import ConLecheX86.Prove.F11.DpinsCallees
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M4b.RecCheck

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11

/-- The ghost arguments of `ib_target_pins`: the block's shape and the block, the SHAPE's address and header
words (the arrays, the lists and BLOCK are under the read-only views' existentials). -/
structure PinsA where
  p : BlockShape
  block : List CInfoH
  pa : BitVec 64
  hdr : List (BitVec 64)

/-- The member names are live name nodes (`st_mk_nstr`'s pre at the names `T_m.rec`). -/
def PinsLive (st : Store) (a : PinsA) : Prop := ∀ ms ∈ a.p.members, (st.decodeN ms.cvT.name).isSome

variable [XHost]

/-- **The records lent read-only** (handed over and back): the SHAPE header, its member, CS and RS arrays (with
the recursors' and constructors' LPS lists), the block's LPS list, the block in BLOCK. -/
def pinsCells (a : PinsA) : SepProp :=
  ShapeRO a.pa a.p a.hdr ∗ MembRO (shMembers a.hdr) a.p ∗ CsRO (shCtors a.hdr) a.p.allCtors ∗
    RsRO (shRecs a.hdr) a.p ∗ LpsRO (shLps a.hdr) a.p.lps ∗ BlockRO (shBlock a.hdr) a.block

/-- The signature of `ib_target_pins(rdi p)`: nothing returned. -/
def pinsSig (nd : Nat) : ISig PinsA Unit where
  regs σ a t := t.regs.rdi.toBitVec = a.pa ∧ PinsLive σ.store a
  res _ _ _ := True
  xcells := pinsCells
  need := nd + 80

variable (T : TierI)

end ConLecheX86.Prove.F11.Pins
