import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.G4T.MinorSlotSpec

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits)

namespace ConLecheX86.Prove.F11

/-! ## CCT (rows CCT_*, 3 words: name | nF, tyD | tyN, kinds address) -/

/-- The words `cw` of a CCT stand for the generated constructor `x` (its KIND words are `CctRO`'s cells). -/
structure CctOK (x : ClassCtor) (cw : List (BitVec 64)) : Prop where
  len : cw.length = 3
  name : (lo32 cw 0).toNat = x.cv.name
  nf : (hi32 cw 0).toNat = x.nF
  tyD : (lo32 cw 1).toNat = x.tyD
  tyN : (hi32 cw 1).toNat = x.tyN
  nkinds : x.kinds.length = x.nF
  kinds : KindsOK x.kinds

/-- `CCT_KINDS` (word 2): the address of the nF KIND words. -/
abbrev cctKinds (cw : List (BitVec 64)) : BitVec 64 := cw.getD 2 0#64

/-- **A CCT read-only at `a` for `x`**: its 3 words and its KIND words. -/
def CctRO [XHost] (a : BitVec 64) (x : ClassCtor) : SepProp :=
  ∃∗ cw : List (BitVec 64), ⌜CctOK x cw ∧ RdOK a 24 ∧ RdOK (cctKinds cw) (8 * x.kinds.length)⌝ ∗
    (a ↦₆₄ᵣ* cw) ∗ (cctKinds cw ↦₆₄ᵣ* x.kinds.map kindWord)

/-- CCTs contiguous from `a` (`CCT_BYTES` = 24 each). -/
def cctArrRO [XHost] : BitVec 64 → List ClassCtor → SepProp
  | _, [] => emp
  | a, x :: xs => CctRO a x ∗ cctArrRO (a + 24#64) xs

/-- **A CCTL read-only at `a`** (a class's generated constructors): the u64 count `CCTL_N`, then the CCTs from
`CCTL_FIRST`. -/
def CctlRO [XHost] (a : BitVec 64) (xs : List ClassCtor) : SepProp :=
  ⌜RdOK a 8 ∧ xs.length < 2 ^ 64⌝ ∗ (a ↦₆₄ᵣ BitVec.ofNat 64 xs.length) ∗ cctArrRO (a + 8#64) xs

/-- CCTLs at the addresses `as`, one per class. -/
def cctlsRO [XHost] : List (BitVec 64) → List (List ClassCtor) → SepProp
  | a :: as, xs :: xss => CctlRO a xs ∗ cctlsRO as xss
  | _, _ => emp

/-- **G_CTORS**: the u64 array of CCTL addresses read-only at `A`, one per class, with the CCTLs. -/
def CtorsRO [XHost] (A : BitVec 64) (xss : List (List ClassCtor)) : SepProp :=
  ∃∗ as : List (BitVec 64), ⌜as.length = xss.length ∧ RdOK A (8 * as.length)⌝ ∗ (A ↦₆₄ᵣ* as) ∗ cctlsRO as xss

/-! ## G (rows G_*, 8 words) -/

/-- `G_PARAMS` (word 1). -/
abbrev gParams (gw : List (BitVec 64)) : BitVec 64 := gw.getD 1 0#64
/-- `G_MS` (word 2). -/
abbrev gMS (gw : List (BitVec 64)) : BitVec 64 := gw.getD 2 0#64
/-- `G_FORMERS` (word 3). -/
abbrev gFormers (gw : List (BitVec 64)) : BitVec 64 := gw.getD 3 0#64
/-- `G_RD` (word 4). -/
abbrev gRD (gw : List (BitVec 64)) : BitVec 64 := gw.getD 4 0#64
/-- `G_CTORS` (word 5). -/
abbrev gCtors (gw : List (BitVec 64)) : BitVec 64 := gw.getD 5 0#64
/-- `G_PRE` (word 7). -/
abbrev gPre (gw : List (BitVec 64)) : BitVec 64 := gw.getD 7 0#64

structure GOK (g : ClassGen) (gw : List (BitVec 64)) : Prop where
  len : gw.length = 8
  np : (lo32 gw 0).toNat = g.nP
  ncls : (hi32 gw 0).toNat = g.cls.length
  elim : (lo32 gw 6).toNat = g.elim
  npre : (hi32 gw 6).toNat = g.pre.length
  nparams : g.params.length = g.nP
  nformers : g.formerTys.length = g.cls.length
  nctors : g.ctors.length = g.cls.length

/-- **A G read-only at `a` for `g`**, given its words `gw` and the RD's cells: the words,
params, MS, formerTys, the RD, the CCTLs, pre; the access facts of the words, the RD's 24 bytes and the SLOT array
(24 bytes a slot: `RdRO` carries none). -/
def GROw [XHost] (a : BitVec 64) (g : ClassGen) (gw : List (BitVec 64)) (rd : ClassRead) (SA RC : BitVec 64)
    (Ps : List (BitVec 64)) : SepProp :=
  ⌜GOK g gw ∧ RdOK a 64 ∧ rd.slots = g.slots ∧ RdFits rd Ps ∧ RdOK (gRD gw) 24 ∧
      RdOK SA (24 * rd.slots.length)⌝ ∗ (a ↦₆₄ᵣ* gw) ∗ HsRO (gParams gw) g.params ∗
    msRO (gMS gw) g.cls ∗ HsRO (gFormers gw) g.formerTys ∗ RdRO (gRD gw) rd g.cls.length SA RC Ps ∗
    CtorsRO (gCtors gw) g.ctors ∗ HsRO (gPre gw) g.pre

/-- The ghost of a G read-only: its words and its RD's (`GROw`'s arguments after `g`). -/
structure GGhost where
  gw : List (BitVec 64)
  rd : ClassRead
  SA : BitVec 64
  RC : BitVec 64
  Ps : List (BitVec 64)

/-- **A G read-only at `a` for `g`** at the ghost `q`. -/
abbrev GRO [XHost] (a : BitVec 64) (g : ClassGen) (q : GGhost) : SepProp :=
  GROw a g q.gw q.rd q.SA q.RC q.Ps

/-! ## IHP (rows IHP_*, 3 words: xs address, idx address, nidx): made by `ib_gen_ih_parts` -/

structure IhpOK (xs idx : List Handle) (iw : List (BitVec 64)) : Prop where
  len : iw.length = 3
  nidx : (iw.getD 2 0#64).toNat = idx.length

/-- `IHP_XS` (word 0). -/
abbrev ihpXs (iw : List (BitVec 64)) : BitVec 64 := iw.getD 0 0#64
/-- `IHP_IDX` (word 1). -/
abbrev ihpIdx (iw : List (BitVec 64)) : BitVec 64 := iw.getD 1 0#64

/-- **An IHP read-only at `a`** for the parts `(xs, idx)`: its words and its two lists. -/
def IhpRO [XHost] (a : BitVec 64) (xs idx : List Handle) : SepProp :=
  ∃∗ iw : List (BitVec 64), ⌜IhpOK xs idx iw ∧ RdOK a 24⌝ ∗ (a ↦₆₄ᵣ* iw) ∗ HsRO (ihpXs iw) xs ∗
    HsRO (ihpIdx iw) idx

end ConLecheX86.Prove.F11
