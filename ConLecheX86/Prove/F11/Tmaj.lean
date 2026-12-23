import ConLecheX86.Prove.F11.Records
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.M4b.GenRec

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11

/-- A counted level-parameter list. -/
def LpsRO [XHost] (A : BitVec 64) (l : List Handle) : SepProp :=
  ∃∗ vs : List (BitVec 32), ⌜vs.map BitVec.toNat = l ∧ l.length < 2 ^ 32 ∧ RdOK A (4 * (l.length + 1))⌝ ∗
    (A ↦₃₂ᵣ* (BitVec.ofNat 32 l.length :: vs))

/-! ## CS entries (rows CS_*, 3 words: name | type, nF | member, lps LPS address) -/

/-- `CS_NAME` (byte 0 of the entry `j`). -/
abbrev csName (cw : List (BitVec 64)) (j : Nat) : BitVec 32 := lo32 cw (3 * j)
/-- `CS_TYPE` (byte 4). -/
abbrev csType (cw : List (BitVec 64)) (j : Nat) : BitVec 32 := hi32 cw (3 * j)
/-- `CS_LPS` (byte 16): the address of the constructor's counted LPS list. -/
abbrev csLps (cw : List (BitVec 64)) (j : Nat) : BitVec 64 := cw.getD (3 * j + 2) 0#64

def CsRep (cs : List (CValH × Nat)) (cw : List (BitVec 64)) : Prop :=
  cw.length = 3 * cs.length ∧ ∀ j (hj : j < cs.length),
    (csName cw j).toNat = (cs[j]).1.name ∧ (csType cw j).toNat = (cs[j]).1.type ∧
      (lo32 cw (3 * j + 1)).toNat = (cs[j]).2

def CsLps (Loc : BitVec 64 → List Handle → Prop) (cs : List (CValH × Nat)) (cw : List (BitVec 64)) : Prop :=
  ∀ j (hj : j < cs.length), Loc (csLps cw j) (cs[j]).1.lps

/-- A CS array read-only at `C` for the constructors `cs` (the entries' words only), its LPS lists placed by
`Loc` (default: nothing said). -/
def CsRO [XHost] (C : BitVec 64) (cs : List (CValH × Nat))
    (Loc : BitVec 64 → List Handle → Prop := fun _ _ => True) : SepProp :=
  ∃∗ cw : List (BitVec 64), ⌜CsRep cs cw ∧ CsLps Loc cs cw ∧ RdOK C (8 * cw.length)⌝ ∗ (C ↦₆₄ᵣ* cw)

/-! ## NFS cells -/

/-- The words `nw` of an NFS cell stand for `e` (its ds list beside it). -/
structure NfsOK (e : NestCtorNf) (nw : List (BitVec 64)) : Prop where
  len : nw.length = 5
  ctor : (lo32 nw 1).toNat = e.ctor
  lvls : (hi32 nw 1).toNat = e.lvls
  nds : (lo32 nw 3).toNat = e.ds.length
  ty : (lo32 nw 4).toNat = e.ty

/-- One NFS cell read-only at `a` for `e`: its five words and its ds list (`NFS_DS`). -/
def NfsRO [XHost] (a : BitVec 64) (e : NestCtorNf) : SepProp :=
  ∃∗ nw : List (BitVec 64), ⌜NfsOK e nw ∧ RdOK a 40⌝ ∗ (a ↦₆₄ᵣ* nw) ∗ HsRO (nw.getD 2 0#64) e.ds

/-- NFS cells at the addresses `as` for the entries `es` (a table `tbl`, or a TMAJ's `nfs`), read-only. -/
def nfsCellsRO [XHost] : List (BitVec 64) → List NestCtorNf → SepProp
  | a :: as, e :: es => NfsRO a e ∗ nfsCellsRO as es
  | _, _ => emp

/-- A u64 array of NFS cell addresses read-only at `T` for the entries `es`, with the cells. -/
def NfsTblRO [XHost] (T : BitVec 64) (es : List NestCtorNf) : SepProp :=
  ∃∗ as : List (BitVec 64), ⌜as.length = es.length ∧ RdOK T (8 * as.length)⌝ ∗ (T ↦₆₄ᵣ* as) ∗ nfsCellsRO as es

/-! ## TMAJ (rows TMAJ_*, 8 words) -/

/-- `TMAJ_IND` (w0 low). -/
def TmInd (M : TargetMajor) (tm : List (BitVec 64)) : Prop := (lo32 tm 0).toNat = M.ind
/-- `TMAJ_LVLS` (w0 high). -/
def TmLvls (M : TargetMajor) (tm : List (BitVec 64)) : Prop := (hi32 tm 0).toNat = M.lvls
/-- `TMAJ_NPC` (w1 low). -/
def TmNPc (M : TargetMajor) (tm : List (BitVec 64)) : Prop := (lo32 tm 1).toNat = M.nPc
/-- `TMAJ_NIDX` (w1 high). -/
def TmNIdx (M : TargetMajor) (tm : List (BitVec 64)) : Prop := (hi32 tm 1).toNat = M.nIdx
/-- `TMAJ_NPFVS` (w2 high). -/
def TmNPfvs (M : TargetMajor) (tm : List (BitVec 64)) : Prop := (hi32 tm 2).toNat = M.pfvs.length
/-- `TMAJ_DS` (w3): the address of the ds list (`nPc` handles). -/
abbrev tmDs (tm : List (BitVec 64)) : BitVec 64 := tm.getD 3 0#64
/-- `TMAJ_NFS` (w5): the address of the NFS cell addresses. -/
abbrev tmNfs (tm : List (BitVec 64)) : BitVec 64 := tm.getD 5 0#64
/-- `TMAJ_PFVS` (w6): the address of the pfvs list. -/
abbrev tmPfvs (tm : List (BitVec 64)) : BitVec 64 := tm.getD 6 0#64
/-- `TMAJ_NNFS` (w7 high). -/
def TmNNfs (M : TargetMajor) (tm : List (BitVec 64)) : Prop := (hi32 tm 7).toNat = M.nfs.length

/-- **The fields of a TMAJ**: the 8 words `tm` stand for `M` (the inner lists' contents are `TmajRO`'s cells).
`ds` has exactly `nPc` entries (both arms of `targetMajorOf`). -/
structure TmOK (M : TargetMajor) (tm : List (BitVec 64)) : Prop where
  len : tm.length = tmWords
  ind : TmInd M tm
  lvls : TmLvls M tm
  npc : TmNPc M tm
  nidx : TmNIdx M tm
  member : TmMember M tm
  npfvs : TmNPfvs M tm
  nctors : TmNCtors M tm
  nnfs : TmNNfs M tm
  nds : M.ds.length = M.nPc

/-- **A TMAJ read-only at `a` for `M`**, given its words `tm`: the words, ds, pfvs, the CS array (its LPS lists
placed by `Loc`, `CsRO`), the NFS addresses with the cells. -/
def TmajROw [XHost] (a : BitVec 64) (M : TargetMajor) (tm : List (BitVec 64))
    (Loc : BitVec 64 → List Handle → Prop := fun _ _ => True) : SepProp :=
  ⌜TmOK M tm ∧ RdOK a 64⌝ ∗ (a ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗
    CsRO (tmCtors tm) M.ctors Loc ∗ NfsTblRO (tmNfs tm) M.nfs

/-- A TMAJ read-only at `a` for `M`. -/
def TmajRO [XHost] (a : BitVec 64) (M : TargetMajor)
    (Loc : BitVec 64 → List Handle → Prop := fun _ _ => True) : SepProp :=
  ∃∗ tm : List (BitVec 64), TmajROw a M tm Loc

/-- **An MS** (List TargetMajor): the records contiguous from `a`, TMAJ `i` at `a + 64 i`, read-only. -/
def msRO [XHost] (a : BitVec 64) (ms : List TargetMajor)
    (Loc : BitVec 64 → List Handle → Prop := fun _ _ => True) : SepProp :=
  match ms with
  | [] => emp
  | M :: ms => TmajRO a M Loc ∗ msRO (a + 64#64) ms Loc

/-! ## The SHAPE's member array (rows MS_*, 40 bytes = 5 words per member) -/

/-- `SH_MEMBERS` (word 6): the address of the member array. -/
abbrev shMembers (hdr : List (BitVec 64)) : BitVec 64 := hdr.getD 6 0#64
/-- `SH_CTORS` (word 7): the address of the block's CS array. -/
abbrev shCtors (hdr : List (BitVec 64)) : BitVec 64 := hdr.getD 7 0#64
/-- `SH_NP` (byte 12): the shared parameter count. -/
def ShNP (p : BlockShape) (hdr : List (BitVec 64)) : Prop := (hi32 hdr 1).toNat = p.nP
/-- `SH_LVLS` (byte 28): the level-list handle of the block's own level parameters. -/
def ShLvls (lv : Handle) (hdr : List (BitVec 64)) : Prop := (hi32 hdr 3).toNat = lv

/-- `MS_NAME` of member `t` (byte 0 of the entry). -/
abbrev msName (mw : List (BitVec 64)) (t : Nat) : BitVec 32 := lo32 mw (5 * t)
/-- `MS_TYPE` (byte 4): the member's type former at its telescope (`cvT.type`). -/
abbrev msType (mw : List (BitVec 64)) (t : Nat) : BitVec 32 := hi32 mw (5 * t)
/-- `MS_NIDX` (byte 12). -/
abbrev msNIdx (mw : List (BitVec 64)) (t : Nat) : BitVec 32 := hi32 mw (5 * t + 1)
/-- `MS_CTOR0` (byte 16): the member's first constructor in the block's CS array. -/
abbrev msCtor0 (mw : List (BitVec 64)) (t : Nat) : BitVec 32 := lo32 mw (5 * t + 2)
/-- `MS_NCTORS` (byte 20). -/
abbrev msNCtors (mw : List (BitVec 64)) (t : Nat) : BitVec 32 := hi32 mw (5 * t + 2)

def MsNames (p : BlockShape) (ms : List (BitVec 64)) : Prop :=
  ms.length = 5 * p.k ∧ ∀ t, t < p.k → (lo32 ms (5 * t)).toNat = p.memberNames.getD t 0
def MsTypes (p : BlockShape) (mw : List (BitVec 64)) : Prop :=
  mw.length = 5 * p.k ∧ ∀ t (ht : t < p.members.length), (msType mw t).toNat = (p.members[t]).cvT.type
def MsNIdx (p : BlockShape) (mw : List (BitVec 64)) : Prop :=
  mw.length = 5 * p.k ∧ ∀ t (ht : t < p.members.length), (msNIdx mw t).toNat = (p.members[t]).nIdx

/-! ## KIND words (rows KIND_*: cls + 1 | tele << 32; 0 = ordinary) -/

/-- The word of a `ClassField` (`KIND_CLS` low, `KIND_TELE` high). -/
def kindWord : ClassField → BitVec 64
  | .ordinary => 0#64
  | .recursive t n => BitVec.ofNat 64 ((t + 1) + n * 2 ^ 32)

/-- The KIND words stand for the field kinds (each count below `2^32 - 1`). -/
def KindsOK (ks : List ClassField) : Prop :=
  ∀ k ∈ ks, match k with
    | .ordinary => True
    | .recursive t n => t + 1 < 2 ^ 32 ∧ n < 2 ^ 32

/-! ## CX (rows CX_*, 8 words): the context `ib_classes_ctors` hands `ib_class_fields_agree` -/

/-- `CX_P` (w0). -/
abbrev cxP (cx : List (BitVec 64)) : BitVec 64 := cx.getD 0 0#64
/-- `CX_FT` (w1): formerTys L. -/
abbrev cxFT (cx : List (BitVec 64)) : BitVec 64 := cx.getD 1 0#64
/-- `CX_NCLS` (w2 low). -/
abbrev cxNCls (cx : List (BitVec 64)) : BitVec 32 := lo32 cx 2
/-- `CX_NF` (w2 high). -/
abbrev cxNF (cx : List (BitVec 64)) : BitVec 32 := hi32 cx 2
/-- `CX_MS` (w3). -/
abbrev cxMS (cx : List (BitVec 64)) : BitVec 64 := cx.getD 3 0#64
/-- `CX_FVS` (w4). -/
abbrev cxFvs (cx : List (BitVec 64)) : BitVec 64 := cx.getD 4 0#64
/-- `CX_ES` (w5). -/
abbrev cxEs (cx : List (BitVec 64)) : BitVec 64 := cx.getD 5 0#64
/-- `CX_NES` (w6). -/
abbrev cxNEs (cx : List (BitVec 64)) : BitVec 64 := cx.getD 6 0#64
/-- `CX_KINDS` (w7). -/
abbrev cxKinds (cx : List (BitVec 64)) : BitVec 64 := cx.getD 7 0#64

end ConLecheX86.Prove.F11
