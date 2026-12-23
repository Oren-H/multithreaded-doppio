import ConLecheX86.Prove.F11.Records
import ConLecheX86.M4b.StreamRecs

open Kraken.X64

open X86WP X86WP.Heap

namespace ConLecheX86.Prove.F11

open ConLecheX86.Model ConLecheX86.Model.Ind

/-! ## SHAPE -/

/-- `SH_BITS` bit 2 (`SHB_FLAGS`, byte 24): the members' records carry feature flags (`p.flags = some _`). -/
def ShFlags (p : BlockShape) (hdr : List (BitVec 64)) : Prop :=
  (lo32 hdr 3).getLsbD 2 = p.flags.isSome

/-! ## RS entry (6 words) -/

/-- The words of a stored recursor's entry. -/
def rsWords : Nat := 6

/-- `RS_TYPE` (byte 4): the recursor's type. -/
def RsType (rc : RecShape) (e : List (BitVec 64)) : Prop := (hi32 e 0).toNat = rc.cvR.type

/-- `RS_MI` (byte 8): the major's index. -/
def RsMI (rc : RecShape) (e : List (BitVec 64)) : Prop := (lo32 e 1).toNat = rc.mI

def RsRP (rc : RecShape) (e : List (BitVec 64)) : Prop := (hi32 e 1).toNat = rc.rP

/-- `RS_NRULES` (byte 20): the rule count. -/
def RsNRules (rc : RecShape) (e : List (BitVec 64)) : Prop := (hi32 e 2).toNat = rc.rules.length

/-- `RS_RULES` (byte 32, u64): the address of the first rule (CREC rule form). -/
abbrev rsRules (e : List (BitVec 64)) : BitVec 64 := e.getD 4 0#64

def RsIsK (rc : RecShape) (e : List (BitVec 64)) : Prop := (lo32 e 5).toNat = rc.isK.toNat

/-! ## The rules (CREC rule form, 2 words each) -/

/-- The rules' words `rw` are the stored rules `rs`, 2 words per rule: the constructor (byte 0), the field count
(byte 4), the right-hand side (byte 8). -/
def RulesAt (rs : List RecRuleH) (rw : List (BitVec 64)) : Prop :=
  rw.length = 2 * rs.length ∧
    ∀ j (hj : j < rs.length), (lo32 rw (2 * j)).toNat = (rs[j]).ctor ∧
      (hi32 rw (2 * j)).toNat = (rs[j]).nfields ∧ (lo32 rw (2 * j + 1)).toNat = (rs[j]).rhs

/-! ## TMAJ (8 words) -/

/-- The words of a TMAJ record. -/
def tmWordsS : Nat := 8

/-- `TMAJ_MEMBER` (byte 16): the member index, `0xFFFFFFFF` = none. -/
def TmMemberS (M : TargetMajor) (tw : List (BitVec 64)) : Prop :=
  match M.member with
  | none => lo32 tw 2 = 0xFFFFFFFF#32
  | some i => (lo32 tw 2).toNat = i ∧ i < 0xFFFFFFFF

/-- `TMAJ_CTORS` (byte 32, u64): the address of the first CS entry. -/
abbrev tmCtorsS (tw : List (BitVec 64)) : BitVec 64 := tw.getD 4 0#64

/-- `TMAJ_NCTORS` (byte 56): the constructor count. -/
def TmNCtorsS (M : TargetMajor) (tw : List (BitVec 64)) : Prop := (lo32 tw 7).toNat = M.ctors.length

/-! ## CS entries (3 words each) -/

/-- The CS entries' words `cw` are the class's constructors `cs`, 3 words each: the name (byte 0), the field count
(byte 8). -/
def CsAt (cs : List (CValH × Nat)) (cw : List (BitVec 64)) : Prop :=
  cw.length = 3 * cs.length ∧
    ∀ j (hj : j < cs.length), (lo32 cw (3 * j)).toNat = (cs[j]).1.name ∧ (lo32 cw (3 * j + 1)).toNat = (cs[j]).2

/-! ## OUT and its entries OE (4 words each) -/

/-- The words of an OUT entry. -/
def oeWordsS : Nat := 4

/-- `OE_TYPE` (byte 4): the generated recursor's type. -/
def OeType (g : CValH × TargetMajor × List Handle) (e : List (BitVec 64)) : Prop := (hi32 e 0).toNat = g.1.type

/-- `OE_LPS` (byte 8, u64): the address of the generated recursor's level parameters (a counted u32 list). -/
abbrev oeLps (e : List (BitVec 64)) : BitVec 64 := e.getD 1 0#64

/-- `OE_TMAJ` (byte 16, u64): the address of the generated recursor's class. -/
abbrev oeTmaj (e : List (BitVec 64)) : BitVec 64 := e.getD 2 0#64

/-- `OE_RHSS` (byte 24, u64): the address of the generated right-hand sides (u32 handles). -/
abbrev oeRhss (e : List (BitVec 64)) : BitVec 64 := e.getD 3 0#64

end ConLecheX86.Prove.F11
