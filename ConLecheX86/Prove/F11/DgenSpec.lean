import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.GenView
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.G4T.ASpec
import ConLecheX86.Prove.F11.G4T.FSpec
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.M4b.BlockTail

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11.G4T.MinorSlot (slotKind slotM slotA slotB SlotFits)

namespace ConLecheX86.Prove.F11.Dgen

open ConLecheX86.Prove.F11

/-! ## Lists and level-parameter lists in the chunks -/

/-- **u32 chunks**: `(base, u32 words)` held read-only, as `HsRO`'s own cells, so that an
odd-length u32 list needs no 8-byte word over its end (the producers hand `4 |hs|` bytes, `HsRO` / `nfsCellsRO`). -/
abbrev RO32 := List (BitVec 64 × List (BitVec 32))

/-- The u32 chunks' cells. -/
def ROCells32 : RO32 → SepProp
  | [] => emp
  | c :: R => (c.1 ↦₃₂ᵣ* c.2) ∗ ROCells32 R

/-- The u32 chunks are readable. -/
def ROAcc32 [XHost] : RO32 → Prop
  | [] => True
  | c :: R => RdOK c.1 (4 * c.2.length) ∧ ROAcc32 R

/-- A run of u32 words `ws` at `a` in one u32 chunk of `R32`. -/
def InRO32 (R32 : RO32) (a : BitVec 64) (ws : List (BitVec 32)) : Prop :=
  ∃ c ∈ R32, ∃ o : Nat, a = c.1 + BitVec.ofNat 64 (4 * o) ∧ o + ws.length ≤ c.2.length ∧
    ws = (c.2.drop o).take ws.length

/-- A u32 list of handles `hs` at `a` in the u32 chunks `R32` (v4: u32 cells, no 64-bit word split). -/
def U32In (R32 : RO32) (a : BitVec 64) (hs : List Handle) : Prop :=
  ∃ ws, InRO32 R32 a ws ∧ ws.map BitVec.toNat = hs

/-- A level-parameter list at `L` (a counted u32 list in BLOCK), in both readings the readers take: BLOCK's
(`Blk.LpsL`, what `check_constant_val` reads) and the chunks' (`LpsIn`, what the stream checks read). -/
def LpsBoth (R : RO) (b : Blk) (L : BitVec 64) (lps : List Handle) : Prop :=
  b.LpsL L lps ∧ LpsIn R L lps

/-! ## The SHAPE (rows SH_*, MS_*, CS_*, RS_*), in the chunks -/

/-- `SH_ELIM` (byte 16): the elimination level parameter's name. -/
def GShElim (p : BlockShape) (hdr : List (BitVec 64)) : Prop := (lo32 hdr 2).toNat = p.elim

/-- **Member `t`** (words `5t .. 5t+4` of the member array `mw`) stands for `m`: name, type at its telescope,
declared type, index count, first constructor (its group in the CS array is `CS[MS_CTOR0 ..)`, the members'
groups in order: `MS_CTOR0` of member `t` is the count of the constructors of the members before it), constructor
count, level parameters (in BLOCK). -/
structure GMember (R : RO) (b : Blk) (p : BlockShape) (mw : List (BitVec 64)) (t : Nat) (m : MemberShape) :
    Prop where
  name : (msName mw t).toNat = m.cvT.name
  dname : m.declared.name = m.cvT.name
  type : (msType mw t).toNat = m.cvT.type
  dtype : (lo32 mw (5 * t + 1)).toNat = m.declared.type
  nidx : (msNIdx mw t).toNat = m.nIdx
  ctor0 : (msCtor0 mw t).toNat = ((p.members.take t).map (·.ctors.length)).sum
  nctors : (msNCtors mw t).toNat = m.ctors.length
  lps : LpsBoth R b (mw.getD (5 * t + 3) 0#64) m.cvT.levelParams
  dlps : m.declared.levelParams = m.cvT.levelParams

/-- **Recursor `j`** (words `6j .. 6j+5` of the RS array `rw`) stands for `rc`: StreamForm's `RsIn` (type, major
index, rule prefix, rules, K flag), its name (`RS_NAME`), its type, major index and rule prefix on the words
(`RS_TYPE`, `RS_MI`, `RS_RP`: what `ib_class_stream_recs`, `ib_class_rec_tys_ok` and `ib_class_fe_r` read), its
target (`RS_TGT`), its level parameters at `RS_LPS` (in BLOCK). -/
structure GRec (R : RO) (b : Blk) (A : BitVec 64) (rw : List (BitVec 64)) (j : Nat) (rc : RecShape) : Prop where
  rsIn : RsIn R (A + BitVec.ofNat 64 (48 * j)) rc
  name : (lo32 rw (6 * j)).toNat = rc.cvR.name
  type : (hi32 rw (6 * j)).toNat = rc.cvR.type
  mi : (lo32 rw (6 * j + 1)).toNat = rc.mI
  rp : (hi32 rw (6 * j + 1)).toNat = rc.rP
  tgt : (lo32 rw (6 * j + 2)).toNat = rc.tgt
  lps : LpsBoth R b (rw.getD (6 * j + 3) 0#64) rc.cvR.levelParams

structure GShape (R : RO) (b : Blk) (pa : BitVec 64) (p : BlockShape) (lv : Handle) (block : List CInfoH)
    (hdr mw cw rw : List (BitVec 64)) : Prop where
  hdrIn : InRO R pa hdr
  hlen : hdr.length = shWords
  k : ShK p hdr
  nc : ShNC p hdr
  nr : ShNR p hdr
  np : ShNP p hdr
  elim : GShElim p hdr
  resSort : ShResSort p hdr
  large : ShLarge p hdr
  lvls : ShLvls lv hdr
  lps : LpsBoth R b (hdr.getD 4 0#64) p.lps
  blockAt : ∃ o, hdr.getD 5 0#64 = b.bb + BitVec.ofNat 64 (8 * o) ∧
    ConLecheX86.Prove.F1.Decl.BlockAt b.bw b.top o block
  mwIn : InRO R (shMembers hdr) mw
  mlen : mw.length = 5 * p.k
  mem : ∀ t (ht : t < p.members.length), GMember R b p mw t p.members[t]
  cwIn : InRO R (shCtors hdr) cw
  cs : CsRep p.allCtors cw
  csLps : ∀ j (hj : j < p.allCtors.length), LpsBoth R b (csLps cw j) (p.allCtors[j]).1.levelParams
  rwIn : InRO R (shRecs hdr) rw
  rlen : rw.length = 6 * p.recs.length
  recs : ∀ j (hj : j < p.recs.length), GRec R b (shRecs hdr) rw j p.recs[j]

/-! ## The classes (TMAJ, NFS) and the RD (rows TMAJ_*, NFS_*, RD_*, CSL_*), in the chunks -/

/-- **An NFS cell of `e` at `a`** in the chunks, its ds list. -/
def GNfs (R : RO) (R32 : RO32) (a : BitVec 64) (e : NestCtorNf) : Prop :=
  ∃ nw, InRO R a nw ∧ NfsOK e nw ∧ U32In R32 (nw.getD 2 0#64) e.ds

def GTm (R : RO) (R32 : RO32) (b : Blk) (E : ConLecheX86.Prove.Env.EnvImg) (a : BitVec 64) (M : TargetMajor) :
    Prop :=
  ∃ tm cw nw, InRO R a tm ∧ TmOK M tm ∧ U32In R32 (tmDs tm) M.ds ∧ U32In R32 (tmPfvs tm) M.pfvs ∧
    InRO R (tmCtors tm) cw ∧ CsRep M.ctors cw ∧
    (∀ j (hj : j < M.ctors.length), M.member.isSome → LpsBoth R b (csLps cw j) (M.ctors[j]).1.levelParams) ∧
    (∀ j (hj : j < M.ctors.length), M.member.isNone →
      Nest.LpsEnv E (csLps cw j) (M.ctors[j]).1.levelParams) ∧
    InRO R (tmNfs tm) nw ∧ nw.length = M.nfs.length ∧
    ∀ i (hi : i < M.nfs.length), GNfs R R32 (nw.getD i 0#64) M.nfs[i]

/-- **The positivity table at `T`** in the chunks: the u64 addresses `as` of its NFS cells, the cells. -/
def GTbl (R : RO) (R32 : RO32) (T : BitVec 64) (as : List (BitVec 64)) (tbl : List NestCtorNf) : Prop :=
  InRO R T as ∧ as.length = tbl.length ∧ ∀ i (hi : i < tbl.length), GNfs R R32 (as.getD i 0#64) tbl[i]

/-- An MS (a list of classes) at `a`: TMAJ `c` at `a + 64 c`. -/
def GMs (R : RO) (R32 : RO32) (b : Blk) (E : ConLecheX86.Prove.Env.EnvImg) (a : BitVec 64)
    (ms : List TargetMajor) : Prop :=
  ∀ c (hc : c < ms.length), GTm R R32 b E (a + BitVec.ofNat 64 (64 * c)) ms[c]

/-- The payload of a slot (`CSL_P`): a motive's ds (u32 handles), a minor's ih pairs (u32 field, u32 class). -/
def GPayload (R32 : RO32) (sl : ClassSlot) (P : BitVec 64) : Prop :=
  match sl with
  | .motive k => U32In R32 P k.ds
  | .minor _ _ ihs => U32In R32 P (ihs.flatMap fun q => [q.1, q.2])

/-- **The SLOT array of `slots` at `a`**, each
slot fitting its cells and its payload in the chunks. -/
def GSlots (R : RO) (R32 : RO32) (a : BitVec 64) (slots : List ClassSlot) : Prop :=
  ∃ sw, InRO R a sw ∧ sw.length = 3 * slots.length ∧
    ∀ j (hj : j < slots.length), lo32 sw (3 * j) = slotKind slots[j] ∧ hi32 sw (3 * j) = slotM slots[j] ∧
      lo32 sw (3 * j + 1) = slotA slots[j] ∧ hi32 sw (3 * j + 1) = slotB slots[j] ∧ SlotFits slots[j] ∧
      GPayload R32 slots[j] (sw.getD (3 * j + 2) 0#64)

/-- **The RD of the pre-pass's result `rd` and its classes `ms` at `o`** (4 words, rows `RD_*`): the slot count,
the class count, the SLOT array, recCls (one u32 class index per recursor), the MS. -/
def GRd (R : RO) (R32 : RO32) (b : Blk) (E : ConLecheX86.Prove.Env.EnvImg) (o : BitVec 64) (rd : ClassRead)
    (ms : List TargetMajor) : Prop :=
  ∃ rw, InRO R o rw ∧ rw.length = 4 ∧ (lo32 rw 0).toNat = rd.slots.length ∧ (hi32 rw 0).toNat = ms.length ∧
    GSlots R R32 (rw.getD 1 0#64) rd.slots ∧ U32In R32 (rw.getD 2 0#64) rd.recCls ∧
    GMs R R32 b E (rw.getD 3 0#64) ms

/-! ## The OUT (rows OUT_*, OE_*), in the chunks -/

def GOut (R : RO) (R32 : RO32) (b : Blk) (o : BitVec 64) (gs : List (CValH × TargetMajor × List Handle)) :
    Prop :=
  ∃ ow, InRO R o ow ∧ ow.length = 1 + 4 * gs.length ∧ OutN gs ow ∧
    ∀ j (hj : j < gs.length), OeIn R (o + BitVec.ofNat 64 (8 + 32 * j)) gs[j] ∧
      ∃ e, InRO R (o + BitVec.ofNat 64 (8 + 32 * j)) e ∧ e.length = 4 ∧ (lo32 e 0).toNat = (gs[j]).1.name ∧
        ∃ tm, InRO R (oeTmaj e) tm ∧ TmOK (gs[j]).2.1 tm ∧ U32In R32 (tmDs tm) (gs[j]).2.1.ds

/-! ## Owned chunks: the records made in the room -/

/-- Chunks held OWNED (records made in the room). -/
def ownCells : RO → SepProp
  | [] => emp
  | c :: R => (c.1 ↦₆₄* c.2) ∗ ownCells R

def RoomRest (Ro : RO) (rt rt' : BitVec 64) : SepProp :=
  ∃∗ J : SepProp, ⌜(ownCells Ro ∗ J) ⊢ memRegion rt (rt'.toNat - rt.toNat)⌝ ∗ J

/-! ## The contract -/

/-- **The ghost arguments of `ib_gen_rec_check`**: the check mode, the read-only chunks, BLOCK, the SHAPE's address and the block's shape (`G2.ShA`), the
model's other arguments (`nested`, the canonical parameters, the positivity table, the pre-pass's result and its
classes, the block), the four argument words (`rdx` params' L, `rcx` the table's address, `r8` its count, `r9` the
RD), the table's NFS cell addresses, `SH_LVLS` (`lv`: what `ib_classes_nfs` and `ib_classes_ctors` take). -/
structure GenA extends G2.ShA where
  nested : Bool
  params : List Handle
  tbl : List NestCtorNf
  rd : ClassRead
  ms : List TargetMajor
  block : List CInfoH
  wP : BitVec 64
  wT : BitVec 64
  wN : BitVec 64
  wR : BitVec 64
  as : List (BitVec 64)
  lv : Handle
  /-- v4: the u32 chunks (the parameters, the classes' ds / pfvs lists, the NFS ds lists, the slots' payloads,
  recCls), read-only as `HsRO`'s cells. -/
  R32 : RO32
  /-- v6: the environment's image at the call, into which the outside classes' CS_LPS words
  point (`GTm`); `ib_classes_ctors` takes it as its ghost `E`. -/
  E : ConLecheX86.Prove.Env.EnvImg

def GenIn (x : GenA) : Prop :=
  (∃ hdr mw cw rw, GShape x.R x.b x.pa x.p x.lv x.block hdr mw cw rw) ∧ GRd x.R x.R32 x.b x.E x.wR x.rd x.ms ∧
    U32In x.R32 x.wP x.params ∧ GTbl x.R x.R32 x.wT x.as x.tbl ∧
    x.params.length = x.p.nP ∧ x.wN = BitVec.ofNat 64 x.tbl.length ∧
    x.tbl.length < 2 ^ 32 ∧ x.ms.length < 2 ^ 32 ∧ x.p.nP + x.rd.slots.length < 2 ^ 32 ∧
    x.p.nP + x.p.k < 2 ^ 32 ∧ G4T.ClassesCtors.IhRange x.rd x.ms.length ∧
    x.rd.recCls.length = x.p.recs.length ∧ (∀ c ∈ x.rd.recCls, c < x.ms.length) ∧
    x.b.top ≤ x.b.bw.length ∧ x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64 ∧
    (∀ c ∈ x.rd.recCls, ∀ M, x.ms[c]? = some M → x.p.nP + x.rd.slots.length + M.nIdx + 1 < 2 ^ 32) ∧
    (∀ m ∈ x.p.members, ∀ c ∈ m.ctors, x.p.nP + x.rd.slots.length + 2 * c.2 < 2 ^ 32) ∧
    ∀ M ∈ x.ms, ∀ c ∈ M.ctors, x.p.nP + x.rd.slots.length + 2 * c.2 < 2 ^ 32

/-- A table entry's handles are of the store: the constructor a name, its level list, its type and ds
expressions. -/
def NfLive (st : Store) (e : NestCtorNf) : Prop :=
  Leaf.LiveNm st e.ctor ∧ (st.decodeLs e.lvls).isSome ∧ LiveE st e.ty ∧ ∀ h ∈ e.ds, LiveE st h

/-- A class's handles are of the store: `ind` a name and `lvls` a level list (P1's `TmLive`; for an outside
class also as nodes: `ib_class_former_ty`'s `NameNode` / `LsNode`), ds and pfvs expressions, its constructors'
common data live (`G2.CVLiveN`), its table entries' handles live. -/
def TmLiveG (st : Store) (M : TargetMajor) : Prop :=
  Leaf.LiveNm st M.ind ∧ (st.decodeLs M.lvls).isSome ∧
    (M.member = none → G4T.FSpec.NameNode st M.ind ∧ G4T.FSpec.LsNode st M.lvls) ∧
    (∀ h ∈ M.ds, LiveE st h) ∧ (∀ h ∈ M.pfvs, LiveE st h) ∧ (∀ c ∈ M.ctors, G2.CVLiveN st c.1) ∧
    ∀ e ∈ M.nfs, NfLive st e

/-- **What the function asks of the store at the entry**: every handle of its arguments is of the store: the block's, its result sort a level that decodes
(`ib_large_elim_allowed`), its recursors' common data and rules, the elimination name (`st_mk_lparam`), `SH_LVLS`
the block's interned parameter levels (`ParamLvlsAt`: `ib_classes_nfs`, `ib_classes_ctors`); the parameters; the
table's entries; the classes; the slots' handles. Names are name nodes (`decodeN`), as the callees ask. Each
survives the store's growth. -/
def GenLive (st : Store) (x : GenA) : Prop :=
  G2.ShapeLive st x.p ∧ (st.decodeL x.p.resSort).isSome ∧
    (∀ rc ∈ x.p.recs, G2.CVLiveN st rc.cvR ∧ ∀ r ∈ rc.rules, LiveE st r.rhs ∧ Leaf.LiveNm st r.ctor) ∧
    Leaf.LiveNm st x.p.elim ∧ G4T.ParamLvlsAt st x.p.lps x.lv ∧
    (∀ h ∈ x.params, LiveE st h) ∧ (∀ e ∈ x.tbl, NfLive st e) ∧ (∀ M ∈ x.ms, TmLiveG st M) ∧
    ∀ sl ∈ x.rd.slots, match sl with
      | .motive k => Leaf.LiveNm st k.ind ∧ (st.decodeLs k.lvls).isSome ∧ ∀ h ∈ k.ds, LiveE st h
      | .minor _ cn _ => Leaf.LiveNm st cn

/-- **The store facts of the answer**: every generated recursor's common data live (`G2.CVLiveN`: name and level
parameters name nodes, type an expression), its right-hand sides live expressions (StreamForm's `GLive`), its
class's handles live. -/
def GenRes (st : Store) (gs : List (CValH × TargetMajor × List Handle)) : Prop :=
  ∀ g ∈ gs, G2.CVLiveN st g.1 ∧ GLive st g ∧ TmLiveG st g.2.1

/-- The model's answer: the view after the stage and the generated family. -/
abbrev GenV := EnvV × List (CValH × TargetMajor × List Handle)

variable [XHost]

/-- **The signature of `ib_gen_rec_check`** (see the module doc). -/
def genSig (nd : Nat) : ISig GenA GenV where
  regs σ x t := t.regs.rdi.toBitVec = x.pa ∧ (t.regs.rsi.toBitVec.setWidth 32).toNat = x.nested.toNat ∧
    t.regs.rdx.toBitVec = x.wP ∧ t.regs.rcx.toBitVec = x.wT ∧ t.regs.r8.toBitVec = x.wN ∧
    t.regs.r9.toBitVec = x.wR ∧ GenIn x ∧ GenLive σ.store x
  res v σ' _ := GenRes σ'.store v.2
  xcells x := ROCells x.R ∗ ROCells32 x.R32 ∗ x.b.cells
  xacc x := ROAcc x.R ∧ ROAcc32 x.R32 ∧ x.b.acc
  out x v s rt rt' := ∃∗ Ro : RO, ⌜GOut (Ro ++ x.R) x.R32 x.b s.regs.rax.toBitVec v.2 ∧ ROAcc Ro⌝ ∗
    (ownCells Ro ∗ RoomRest Ro rt rt')
  view _ _ v := v.1
  need := nd + 128

variable (T : TierI)

/-- **The model of `ib_gen_rec_check`**: M4b's `genRecCheck` at the tier's context. -/
def genModel (x : GenA) (fe : EnvV) : RM GenV :=
  @genRecCheck RState T.I x.mode fe x.p x.nested x.params x.tbl x.rd x.ms x.block

def genRecC (L : Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T GenA) :=
  ibEC T (genSig nd) (genModel T) (fun a => L.img a.x.env = a.a.E) (fun _ _ _ _ => True)

omit [XHost] in
/-- The model is the caller's `checkBlockRec`, by `rfl`. -/
theorem genRecC_model_eq (x : GenA) (fe : EnvV) :
    genModel T x fe = @checkBlockRec RState T.I x.mode fe x.p x.nested x.params x.tbl x.rd x.ms x.block := rfl

end ConLecheX86.Prove.F11.Dgen
