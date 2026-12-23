import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.StreamForm

open Kraken.X64

open X86WP X86WP.Heap

namespace ConLecheX86.Prove.F11.Drv

open ConLecheX86.Prove.F11 ConLecheX86.Model ConLecheX86.Model.Ind

/-! ## SHAPE -/

/-- `SH_BITS` bit 1 (`SHB_ISPROP`, byte 24): `p.isProp`. -/
def ShIsProp (p : BlockShape) (hdr : List (BitVec 64)) : Prop := (lo32 hdr 3).getLsbD 1 = p.isProp

/-! ## The member array (5 words per member) -/

/-- `MS_DTYPE` of member `t` (byte 8): the declared type. -/
abbrev msDType (mw : List (BitVec 64)) (t : Nat) : BitVec 32 := lo32 mw (5 * t + 1)

/-- `MS_LPS` of member `t` (byte 24, u64): the address of its level-parameter list (an LPS). -/
abbrev msLps (mw : List (BitVec 64)) (t : Nat) : BitVec 64 := mw.getD (5 * t + 3) 0#64

/-- `MS_FLAGS` of member `t` (byte 32): the declared feature flags (`CIF_*`). -/
abbrev msFlags (mw : List (BitVec 64)) (t : Nat) : BitVec 32 := lo32 mw (5 * t + 4)

/-- **The `CIF_*` bits of a flags word** (R0: `CIF_IMPRED` 512, `CIF_K` 1024, `CIF_PROJ` 2048, `CIF_ETA` 4096,
`CIF_LARGE` 8192). -/
def FlagsBits (f : ConLeche.IndFlags) (w : BitVec 32) : Prop :=
  w.getLsbD 9 = f.isImpredicative ∧ w.getLsbD 10 = f.isK ∧ w.getLsbD 11 = f.hasProjections ∧
    w.getLsbD 12 = f.hasEta ∧ w.getLsbD 13 = f.hasLargeElim

/-- `CS_NAME` of CS entry `c` (byte 0). -/
abbrev csName (cw : List (BitVec 64)) (c : Nat) : BitVec 32 := lo32 cw (3 * c)

/-- `CS_NF` of CS entry `c` (byte 8). -/
abbrev csNF (cw : List (BitVec 64)) (c : Nat) : BitVec 32 := lo32 cw (3 * c + 1)

/-- **Member `t` of the SHAPE** (words `5t .. 5t + 4` of `mw`) stands for `ms`: its name (the declared former's and
the reduced one's), its type at its telescope, its declared type, its index count, its constructors as the CS
entries `MS_CTOR0 ..` of the block's CS words `cw` (name and field count), its level parameters an LPS list in
`R` (the declared former's and the reduced one's). -/
structure MsEntry (R : RO) (mw cw : List (BitVec 64)) (t : Nat) (ms : MemberShape) : Prop where
  name : (msName mw t).toNat = ms.cvT.name
  dname : ms.declared.name = ms.cvT.name
  type : (msType mw t).toNat = ms.cvT.type
  dtype : (msDType mw t).toNat = ms.declared.type
  nidx : (msNIdx mw t).toNat = ms.nIdx
  nctors : (msNCtors mw t).toNat = ms.ctors.length
  cbound : 3 * ((msCtor0 mw t).toNat + ms.ctors.length) ≤ cw.length
  ctor : ∀ j (hj : j < ms.ctors.length),
    (csName cw ((msCtor0 mw t).toNat + j)).toNat = (ms.ctors[j]).1.name ∧
      (csNF cw ((msCtor0 mw t).toNat + j)).toNat = (ms.ctors[j]).2
  lps : LpsIn R (msLps mw t) ms.cvT.levelParams
  dlps : ms.declared.levelParams = ms.cvT.levelParams

/-- **A SHAPE at `a` in the read-only chunks `R` stands for `p`**: the header `hdr` (9 words), the member array
`mw` at `SH_MEMBERS`, the CS words `cw` at `SH_CTORS`, the RS entries at `SH_RECS`; every field the eight drivers
read. -/
structure ShapeIn (R : RO) (a : BitVec 64) (p : BlockShape) (hdr mw cw : List (BitVec 64)) : Prop where
  hdrIn : InRO R a hdr
  hlen : hdr.length = shWords
  mwIn : InRO R (shMembers hdr) mw
  mlen : mw.length = 5 * p.k
  cwIn : InRO R (shCtors hdr) cw
  k : ShK p hdr
  nc : ShNC p hdr
  np : ShNP p hdr
  nr : ShNR p hdr
  resSort : ShResSort p hdr
  large : ShLarge p hdr
  isProp : ShIsProp p hdr
  flags : ShFlags p hdr
  mem : ∀ t (ht : t < p.members.length), MsEntry R mw cw t p.members[t]
  fl : ∀ fl, p.flags = some fl → fl.length = p.k ∧ ∀ t (ht : t < fl.length), FlagsBits fl[t] (msFlags mw t)
  recs : ∀ j (hj : j < p.recs.length), RsIn R (shRecs hdr + BitVec.ofNat 64 (48 * j)) p.recs[j]

/-- The handles of a SHAPE that the drivers hand to the core are live expression nodes of the store: each member's
type at its telescope and declared type, each constructor's type, each recursor's type, the result sort a level. -/
def ShapeLive (st : Store) (p : BlockShape) : Prop :=
  (∀ ms ∈ p.members, F7.LiveE st ms.cvT.type ∧ F7.LiveE st ms.declared.type ∧
    ∀ c ∈ ms.ctors, F7.LiveE st c.1.type) ∧
  (∀ rc ∈ p.recs, F7.LiveE st rc.cvR.type) ∧ (st.viewL? p.resSort).isSome

end ConLecheX86.Prove.F11.Drv
