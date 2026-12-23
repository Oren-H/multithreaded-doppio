import ConLecheX86.Prove.F11.G4T.ACallees
import ConLecheX86.Prove.F11.G4T.KSpec
import ConLecheX86.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F11.G4T.LocOf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.FieldsAgree

open ConLecheX86.Prove.F11

variable (T : TierI)

/-! ## The CX context -/

/-- The ghost of a CX record: the model's arguments of `classFieldsAgree` and the words that stand for them (the
SHAPE header `hdr` at `CX_P`, its `SH_LVLS` handle `lv`, its member array `mws`; the CX words `cw` at `cx`). -/
structure Cx where
  mode : ConLeche.CheckMode
  p : BlockShape
  lv : Handle
  hdr : List (BitVec 64)
  mws : List (BitVec 64)
  formerTys : List Handle
  ms : List TargetMajor
  fvs : List Handle
  es : List NestCtorNf
  kinds : List ClassField
  cx : BitVec 64
  cw : List (BitVec 64)

/-- **The CX words stand for the context** (rows `CX_*`), with the range facts and the SHAPE fields read. -/
structure CxOK (x : Cx) : Prop where
  len : x.cw.length = 8
  ncls : (cxNCls x.cw).toNat = x.ms.length
  nf : (cxNF x.cw).toNat = x.fvs.length
  nes : (cxNEs x.cw).toNat = x.es.length
  nkinds : x.kinds.length = x.fvs.length
  kinds : KindsOK x.kinds
  range : ∀ t n, ClassField.recursive t n ∈ x.kinds → t < x.ms.length
  shl : x.hdr.length = shWords
  shk : ShK x.p x.hdr
  shnp : ShNP x.p x.hdr
  shlv : ShLvls x.lv x.hdr
  names : MsNames x.p x.mws
  nft : x.formerTys.length = x.p.k

/-- What a class asks of the store (`ib_target_k53`'s `Mc`): its level list decodes, its `pfvs` and `ds` are live;
and (`ib_tmaj_at`'s `P1.TmLive`) its name decodes. -/
def TmLive (st : Store) (M : TargetMajor) : Prop :=
  (st.decodeLs M.lvls).isSome ∧ AllLiveH st M.pfvs ∧ AllLiveH st M.ds ∧ (st.decodeN M.ind).isSome

/-- What the context asks of the store: the fields, the entries' types and formerTys are live expression nodes,
`SH_LVLS` is the block's interned parameter levels (`ParamLvlsAt`), every class as `TmLive`. -/
def CxLive (st : Store) (x : Cx) : Prop :=
  (∀ f ∈ x.fvs, LiveE st f) ∧ (∀ e ∈ x.es, LiveE st e.ty) ∧ (∀ h ∈ x.formerTys, LiveE st h) ∧
    ParamLvlsAt st x.p.lps x.lv ∧ ∀ M ∈ x.ms, TmLive st M

/-- **The CX and the records it points to, read-only**: the CX words, the SHAPE header and member array, formerTys,
the MS, fvs, the entries' table (u64 cell addresses and the NFS cells), the KIND words; the access facts of the
raw word lists in the pure part. -/
def Cx.cells [XHost] (x : Cx) : SepProp :=
  ⌜RdOK x.cx (8 * x.cw.length) ∧ RdOK (cxKinds x.cw) (8 * x.kinds.length)⌝ ∗
    (x.cx ↦₆₄ᵣ* x.cw) ∗ ShapeRO (cxP x.cw) x.hdr x.mws ∗ HsRO (cxFT x.cw) x.formerTys ∗
    msRO (cxMS x.cw) x.ms ∗ HsRO (cxFvs x.cw) x.fvs ∗ NfsTblRO (cxEs x.cw) x.es ∗
    (cxKinds x.cw ↦₆₄ᵣ* x.kinds.map kindWord)

/-! ## `ib_class_fields_agree` -/

/-- The signature of `ib_class_fields_agree` (stack `nd`): `rdi` = CX; nothing returned; the room's new bytes any
(the callees' lists). -/
def faSig [XHost] (nd : Nat) : ISig Cx Unit where
  regs σ x t := t.regs.rdi.toBitVec = x.cx ∧ CxOK x ∧ CxLive σ.store x
  res _ _ _ := True
  xcells x := x.cells
  need := nd

/-- **THE CONTRACT OF `ib_class_fields_agree`** (stack `nd`): `classFieldsAgree mode fe p formerTys ms fvs es 0
kinds` at the tier's context and the call's view `fe`. -/
def fieldsAgreeC [XHost] (nd : Nat) : Contract (IArgs T Cx) :=
  ibC T (faSig nd) (fun x fe => @classFieldsAgree RState T.I x.mode fe x.p x.formerTys x.ms x.fvs x.es 0 x.kinds)

/-! ## `ib_class_nodes_agree` -/

/-- The ghost of a call of `ib_class_nodes_agree`: the CX, the TMAJ at `mt` (`M`, its words `tm`), the telescope
`tele` at the W_IB list `L`, the leaf, the field `i`. -/
structure Na where
  c : Cx
  mt : BitVec 64
  M : TargetMajor
  tm : List (BitVec 64)
  L : BitVec 64
  tele : List Handle
  leaf : Handle
  i : Nat

/-- `rdi` CX, `rsi` mt, `rdx` L, `rcx` = `|tele|`, `r8` = leaf, `r9` = i (each zero-extended; `|tele|` and the
leaf below `2^32`: the text packs them in one word), `i < |fvs|`; the leaf and the telescope live; the class `M`
as `ib_target_k53` asks (`TmLive`: its level list decodes, its pfvs and ds live). -/
def Na.regs (σ : RState) (x : Na) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.c.cx ∧ t.regs.rsi.toBitVec = x.mt ∧ t.regs.rdx.toBitVec = x.L ∧
    t.regs.rcx.toBitVec.toNat = x.tele.length ∧ t.regs.r8.toBitVec.toNat = x.leaf ∧
    t.regs.r9.toBitVec.toNat = x.i ∧ CxOK x.c ∧ CxLive σ.store x.c ∧ x.i < x.c.fvs.length ∧
    x.tele.length < 2 ^ 32 ∧ x.leaf < 2 ^ 32 ∧ LiveE σ.store x.leaf ∧ (∀ h ∈ x.tele, LiveE σ.store h) ∧
    TmLive σ.store x.M

/-- The signature of `ib_class_nodes_agree` (stack `nd`). -/
def naSig [XHost] (nd : Nat) : ISig Na Unit where
  regs := Na.regs
  res _ _ _ := True
  xcells x := x.c.cells ∗ TmajROw x.mt x.M x.tm ∗ HsRO x.L x.tele
  need := nd

/-- **THE CONTRACT OF `ib_class_nodes_agree`** (stack `nd`): `classNodesAgree mode fe p formerTys M tele leaf fvs
i es` at the tier's context and the call's view `fe`. -/
def nodesAgreeC [XHost] (nd : Nat) : Contract (IArgs T Na) :=
  ibC T (naSig nd) (fun x fe =>
    @classNodesAgree RState T.I x.c.mode fe x.c.p x.c.formerTys x.M x.tele x.leaf x.c.fvs x.i x.c.es)

end ConLecheX86.Prove.F11.G4T.FieldsAgree

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits payloadCellsRO)

variable (T : TierI)

/-! ## The room's new bytes: owned records and any bytes between -/

/-- **The room's bytes `[a, b)` hold the records `rs`** (address, words), in address order, owned, and any bytes
before, between and after them. -/
def RoomRecs : BitVec 64 → BitVec 64 → List (BitVec 64 × List (BitVec 64)) → SepProp
  | a, b, [] => memRegion a (b.toNat - a.toNat)
  | a, b, r :: rs => ⌜a.toNat ≤ r.1.toNat ∧ r.1.toNat + 8 * r.2.length ≤ b.toNat⌝ ∗
      memRegion a (r.1.toNat - a.toNat) ∗ (r.1 ↦₆₄* r.2) ∗ RoomRecs (r.1 + BitVec.ofNat 64 (8 * r.2.length)) b rs

/-- The words `w` of a CCT (rows `CCT_*`, 3 words) stand for the generated constructor `y`, its KIND words at
`ka`: `CCT_NAME`, `CCT_NF`, `CCT_TYD`, `CCT_TYN`, `CCT_KINDS`. -/
def CctOK (y : ClassCtor) (w : List (BitVec 64)) (ka : BitVec 64) : Prop :=
  w.length = 3 ∧ (lo32 w 0).toNat = y.cv.name ∧ (hi32 w 0).toNat = y.nF ∧ (lo32 w 1).toNat = y.tyD ∧
    (hi32 w 1).toNat = y.tyN ∧ w.getD 2 0#64 = ka

/-- The words `lw` of a CCTL (`CCTL_N`, then the CCTs) stand for a class's constructors `ys`, every CCT's KIND
words a record of `rs` (`nF` words, `y.kinds`, `KindsOK`). -/
def CctlOK (rs : List (BitVec 64 × List (BitVec 64))) (ys : List ClassCtor) (lw : List (BitVec 64)) : Prop :=
  lw.length = 1 + 3 * ys.length ∧ lw.getD 0 0#64 = BitVec.ofNat 64 ys.length ∧
    ∀ j (hj : j < ys.length), ∃ ka, CctOK ys[j] ((lw.drop (1 + 3 * j)).take 3) ka ∧
      (ka, ys[j].kinds.map kindWord) ∈ rs ∧ ys[j].kinds.length = ys[j].nF ∧ KindsOK ys[j].kinds

def CtorsAt (rs : List (BitVec 64 × List (BitVec 64))) (yss : List (List ClassCtor)) (A : BitVec 64) : Prop :=
  ∃ cw, (A, cw) ∈ rs ∧ cw.length = yss.length ∧
    (∀ c (hc : c < yss.length), ∃ lw, (cw.getD c 0#64, lw) ∈ rs ∧ CctlOK rs yss[c] lw) ∧ (A :: cw).Nodup

/-- What `ib_classes_ctors` leaves: `rax` = CTORS, the room's new bytes `[rt, rt')` the records (`RoomRecs`) with
CTORS and its CCTLs among them. -/
def ctorsOut (v : List (List ClassCtor)) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ∃∗ rs : List (BitVec 64 × List (BitVec 64)), ⌜CtorsAt rs v s.regs.rax.toBitVec⌝ ∗ RoomRecs rt rt' rs

/-! ## The arguments -/

def minorPayloadsRO [XHost] : List ClassSlot → List (BitVec 64) → SepProp
  | sl@(.minor _ _ ihs) :: sls, P :: Ps =>
      (⌜RdOK P (8 * ihs.length)⌝ ∗ payloadCellsRO sl P) ∗ minorPayloadsRO sls Ps
  | .motive _ :: sls, _ :: Ps => minorPayloadsRO sls Ps
  | _, _ => emp

/-- Every ih pair's class of every minor slot is below `n` (the range fact of `classFieldsAgree`'s
`targetMajorAt`). -/
def IhRange (rd : ClassRead) (n : Nat) : Prop :=
  ∀ c C ihs, ClassSlot.minor c C ihs ∈ rd.slots → ∀ q ∈ ihs, q.2 < n

structure Cc where
  mode : ConLeche.CheckMode
  p : BlockShape
  lv : Handle
  pa : BitVec 64
  hdr : List (BitVec 64)
  mws : List (BitVec 64)
  formerTys : List Handle
  ft : BitVec 64
  rd : ClassRead
  rda : BitVec 64
  ncls : Nat
  SA : BitVec 64
  RC : BitVec 64
  Ps : List (BitVec 64)
  ms : List TargetMajor
  msa : BitVec 64
  E : ConLecheX86.Prove.Env.EnvImg

/-- What the classes ask of the store: every constructor's type, every entry's type and parameters, every class's
parameters, formerTys live expression nodes. -/
def MsLive (st : Store) (ms : List TargetMajor) : Prop :=
  ∀ M ∈ ms, (∀ c ∈ M.ctors, LiveE st c.1.type) ∧ (∀ e ∈ M.nfs, LiveE st e.ty) ∧ FieldsAgree.TmLive st M

def Cc.regs (σ : RState) (x : Cc) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = x.ft ∧ t.regs.rdx.toBitVec = x.rda ∧
    t.regs.rcx.toBitVec = x.msa ∧ t.regs.r8.toBitVec.toNat = x.ms.length ∧ x.ms.length < 2 ^ 32 ∧
    x.hdr.length = shWords ∧ ShK x.p x.hdr ∧ ShNP x.p x.hdr ∧ ShLvls x.lv x.hdr ∧ MsNames x.p x.mws ∧
    x.p.nP + x.p.k < 2 ^ 32 ∧ x.formerTys.length = x.p.k ∧ RdFits x.rd x.Ps ∧ IhRange x.rd x.ms.length ∧
    MsLive σ.store x.ms ∧ (∀ h ∈ x.formerTys, LiveE σ.store h) ∧ ParamLvlsAt σ.store x.p.lps x.lv

/-- The cells it reads, read-only: the SHAPE header and member array, formerTys, the RD and its SLOT array, the
minor slots' ih payloads, the MS (`msROc`: every TMAJ with its lists, CS array and NFS cells, the CS entries' LPS lists placed by `LocOf E M`:
in the environment's image for an outside class, nothing said for a member class). -/
def Cc.cells [XHost] (x : Cc) : SepProp :=
  ⌜RdOK x.rda 16 ∧ RdOK x.SA (24 * x.rd.slots.length)⌝ ∗
    ShapeRO x.pa x.hdr x.mws ∗ HsRO x.ft x.formerTys ∗
    RdRO x.rda x.rd x.ncls x.SA x.RC x.Ps ∗ minorPayloadsRO x.rd.slots x.Ps ∗ msROc x.E x.msa x.ms

/-- The signature of `ib_classes_ctors` (stack `nd`); the answer: every generated constructor's declared type `tyD` a
live node of the end store. -/
def ccSig [XHost] (nd : Nat) : ISig Cc (List (List ClassCtor)) where
  regs := Cc.regs
  res v σ' _ := ∀ ys ∈ v, ∀ c ∈ ys, LiveE σ'.store c.tyD
  xcells x := x.cells
  out _ v s rt rt' := ctorsOut v s rt rt'
  need := nd

def classesCtorsC [XHost] (L : Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T Cc) :=
  ibEC T (ccSig nd) (fun x fe => @classesCtors RState T.I x.mode fe x.p x.formerTys x.rd x.ms 0 x.ms)
    (fun a => L.img a.x.env = a.a.E) (fun a _ _ x' => x'.env = a.x.env)

end ConLecheX86.Prove.F11.G4T.ClassesCtors
