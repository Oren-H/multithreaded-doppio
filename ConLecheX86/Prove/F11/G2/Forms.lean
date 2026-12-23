import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.KCallO
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.NestState
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.BlockInstall

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf

namespace ConLecheX86.Prove.F11.G2

/-! ## The SHAPE view -/

/-- **A CS entry** (3 words, R0 `CS_*`) of the constructor `c = (cv, nF)` at `a`: name (byte 0), type (byte 4),
field count (byte 8), the address of its level-parameter list in BLOCK (word 2). -/
def CsIn (R : RO) (b : Blk) (a : BitVec 64) (c : CValH × Nat) : Prop :=
  ∃ cw, InRO R a cw ∧ cw.length = 3 ∧ (lo32 cw 0).toNat = c.1.name ∧ (hi32 cw 0).toNat = c.1.type ∧
    (lo32 cw 1).toNat = c.2 ∧ b.LpsL (cw.getD 2 0#64) c.1.lps

/-- **An MS entry** (5 words, R0 `MS_*`) of the member `ms` at `a`, its constructors' group in the CS array at `cs`:
name (byte 0), the former at its telescope (byte 4), the declared former (byte 8), the index count (byte 12), the
group's first CS index (byte 16) and size (byte 20), the address of its level-parameter list in BLOCK (word 3). -/
def MsIn (R : RO) (b : Blk) (cs a : BitVec 64) (ms : MemberShape) : Prop :=
  ∃ e, InRO R a e ∧ e.length = 5 ∧ (lo32 e 0).toNat = ms.cvT.name ∧ (hi32 e 0).toNat = ms.cvT.type ∧
    (lo32 e 1).toNat = ms.declared.type ∧ (hi32 e 1).toNat = ms.nIdx ∧ (hi32 e 2).toNat = ms.ctors.length ∧
    b.LpsL (e.getD 3 0#64) ms.cvT.lps ∧
    ∀ j (hj : j < ms.ctors.length),
      CsIn R b (cs + BitVec.ofNat 64 (24 * (lo32 e 2).toNat) + BitVec.ofNat 64 (24 * j)) ms.ctors[j]

/-- The SHAPE header's MS array (word 6). -/
abbrev shMembers (hdr : List (BitVec 64)) : BitVec 64 := hdr.getD 6 0#64

/-- The SHAPE header's CS array (word 7). -/
abbrev shCtors (hdr : List (BitVec 64)) : BitVec 64 := hdr.getD 7 0#64

/-- **The SHAPE header `hdr` (9 words, R0 `SH_*`) of the block `p`**: `SH_K`, `SH_NP` (byte 12), `SH_RESSORT`,
`SH_BITS` bit 0 (`large`), `SH_LPS` (word 4, the block's level parameters in the chunks), and member `i`'s MS entry
at `SH_MEMBERS + 40 i`. -/
def ShapeHdr (R : RO) (b : Blk) (p : BlockShape) (hdr : List (BitVec 64)) : Prop :=
  hdr.length = 9 ∧ ShK p hdr ∧ (hi32 hdr 1).toNat = p.nP ∧ ShResSort p hdr ∧ ShLarge p hdr ∧
    LpsIn R (hdr.getD 4 0#64) p.lps ∧
    ∀ i (hi : i < p.members.length),
      MsIn R b (shCtors hdr) (shMembers hdr + BitVec.ofNat 64 (40 * i)) p.members[i]

/-- **The SHAPE of `p` at `pa`**, in the chunks. -/
def ShapeIn (R : RO) (b : Blk) (pa : BitVec 64) (p : BlockShape) : Prop :=
  ∃ hdr, InRO R pa hdr ∧ ShapeHdr R b p hdr

/-- The handles of a constant's common data the checks hand on: the name a node that decodes, the type an
expression node, the level parameters name nodes. -/
def CVLiveN (st : Store) (cv : CValH) : Prop :=
  CVLive st cv ∧ LiveNm st cv.name ∧ ∀ n ∈ cv.lps, LiveNm st n

/-- **The block's handles are live**: every member's former (at its telescope and as declared), every constructor's
common data, the result sort, the block's level parameters. -/
def ShapeLive (st : Store) (p : BlockShape) : Prop :=
  (∀ ms ∈ p.members, CVLiveN st ms.cvT ∧ LiveE st ms.declared.type ∧ ∀ c ∈ ms.ctors, CVLiveN st c.1) ∧
    LiveL st p.resSort ∧ ∀ n ∈ p.lps, LiveNm st n

/-! ## The callees in the F11 form `ibC` -/

section IbCallees

variable [XHost] (T : TierI)

/-- `ib_alloc(rdi n)`'s argument. -/
structure AlA where
  n : Nat

def allocIC (nd : Nat) : Contract (IArgs T AlA) :=
  ibEC T { regs := fun _ x t => t.regs.rdi.toBitVec.toNat = x.n,
           res := fun _ _ _ => True, need := nd,
           out := fun x _ s rt rt' => ⌜s.regs.rax.toBitVec = rt ∧ rt'.toNat = rt.toNat + round8 x.n⌝ ∗
             memRegion rt (round8 x.n) }
    (fun _ _ => pure ()) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end IbCallees

section KCallees

variable [XHost] (T : TierI)

/-- The ghost of `ib_flags_at(rdi p, rsi i)`: the SHAPE and the member index; `FA R pa p` is what it reads of the
SHAPE. -/
structure FlA where
  R : RO
  pa : BitVec 64
  p : BlockShape
  i : Nat

/-- **`ib_flags_at(rdi p, rsi i)`**: pure; the answer
`((p.flagsAt i).hasEta, p.boundedProp)`: `eax` bit 12 (`CIF_ETA`) and `edx` bit 1 (only the bits the callers here
read). `x.i < 2 ^ 32`: the text starts with `movl %esi, %esi`. -/
def flagsAtG (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (KArgs T.V FlA) :=
  rmC T.V { regs := fun _ x t => t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec.toNat = x.i ∧ FA x.R x.pa x.p ∧
              x.i < 2 ^ 32,
            res := fun v _ s => (s.regs.rax.toBitVec.getLsbD 12 = v.1 ∧ s.regs.rdx.toBitVec.getLsbD 1 = v.2),
            xcells := fun x => ROCells x.R, xacc := fun x => ROAcc x.R, need := nd }
    (fun x _ _ => pure ((x.p.flagsAt x.i).hasEta, x.p.boundedProp)) fuelTop

/-- The ghost of `ib_former_shape(rdi ty)`: the former whose type is read. -/
structure FzA where
  cv : CValH

/-- **`ib_former_shape(rdi ty) → rax s | 0, edx z`**: M4b's `formerZ cv`; `edx = 0` iff the
answer is never zero (only that bit is read here). -/
def formerShapeG (nd : Nat) : Contract (KArgs T.V FzA) :=
  rmC T.V { regs := fun σ x t => (t.regs.rdi.toBitVec.setWidth 32).toNat = x.cv.type ∧ LiveE σ.store x.cv.type,
            res := fun v _ s => (s.regs.rdx.toBitVec.setWidth 32 = 0#32 ↔ v.isNever = true), need := nd }
    (fun x _ _ => @formerZ RState T.I x.cv) fuelTop

/-- The ghost of `ib_mentions_any(rdi p, rsi n, rdx e)`: the `n` names at `p` (handed over and back). -/
structure MaA where
  p : BitVec 64
  names : List Handle
  e : Handle

/-- **`ib_mentions_any(rdi p, rsi n, rdx e) → eax`**: M4b's `mentionsAnyConst names e`. -/
def mentionsAnyG (nd : Nat) : Contract (KArgs T.V MaA) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.names.length ∧
              t.regs.rdx.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧ x.names.length < 2 ^ 32 ∧
              ∀ h ∈ x.names, h < 2 ^ 32,
            res := resB, xcells := fun x => IbList x.p (u32s x.names),
            xacc := fun x => RdOK x.p (4 * x.names.length), need := nd }
    (fun x _ _ => @mentionsAnyConst RState T.I x.names x.e) fuelTop

/-- The ghost of `spine_fill(rdi e, rsi buf, rdx k)`: the term, the buffer, the arguments (the caller's run of
`getAppArgs`). -/
structure SfA where
  e : Handle
  buf : BitVec 64
  args : List Handle

/-- **`spine_fill(rdi e, rsi buf, rdx k)`**: the `k` arguments of `e`'s spine written as u32 at
`buf`; `k` = their count (the caller's `spine_len`); the store unchanged. The buffer is consumed (contents any) and
handed back filled. The buffer does not wrap past `2 ^ 64`. -/
def spineFillG (nd : Nat) : Contract (KArgs T.V SfA) :=
  rmCO T.V { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.buf ∧
               t.regs.rdx.toBitVec.toNat = x.args.length ∧ LiveE σ.store x.e ∧
               @getAppArgs RState T.I coreWalkFuel x.e σ = .ok (x.args, σ) ∧ x.buf.toNat + 4 * x.args.length ≤ 2 ^ 64,
             res := fun _ _ _ => True, need := nd,
             inc := fun x => memRegion x.buf (4 * x.args.length),
             incAcc := fun x => WrOK x.buf (4 * x.args.length),
             outc := fun x _ _ => IbList x.buf (u32s x.args) }
    (fun _ _ _ => pure ()) fuelTop

end KCallees

section XC

variable (T : TierI) [XHost]

/-- **`ibC` with a fact on the new image** `xpost a v s x'` (the ghost, the answer, the return state, the image). -/
def ibXC {α β : Type} (sig : ISig α β) (m : α → EnvV → RM β)
    (xpost : IArgs T α → β → MachineData → KImg T.V → Prop) : Contract (IArgs T α) :=
  { ibC T sig m with
    post := fun a t s => ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64,
      ⌜(m a.a a.fe a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep T.V (sig.view a.a a.fe v) x' σ' ∧ IGeom T a.x x' ∧
        KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ a.rt.toNat ≤ rt'.toNat ∧
        IbRoomOK a.rb rt' a.rl) ∧ xpost a v s x'⌝ ∗
      (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ sig.xcells a.a ∗
        sig.out a.a v s a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) }

end XC

section Own

variable [XHost] (T : TierI)

/-- **The SHAPE of `p` at `pa`, with a fact `f` on its header words** (the addresses the caller passes). -/
def ShapeAt (R : RO) (b : Blk) (pa : BitVec 64) (p : BlockShape) (f : List (BitVec 64) → Prop) : Prop :=
  ∃ hdr, InRO R pa hdr ∧ ShapeHdr R b p hdr ∧ f hdr

/-- The MS entry of member `i` (the address `ma`). -/
def MsAddr (hdr : List (BitVec 64)) (i : Nat) : BitVec 64 := shMembers hdr + BitVec.ofNat 64 (40 * i)

/-- The CS entry of constructor `j` of the member whose MS words are `e`. -/
def CsAddr (hdr e : List (BitVec 64)) (j : Nat) : BitVec 64 :=
  shCtors hdr + BitVec.ofNat 64 (24 * (lo32 e 2).toNat) + BitVec.ofNat 64 (24 * j)

/-- The ghost of a function that reads the SHAPE. -/
structure ShA where
  mode : ConLeche.CheckMode
  R : RO
  b : Blk
  pa : BitVec 64
  p : BlockShape

/-- Its facts: the SHAPE of `p` at `rdi`, the block's handles live. -/
def ShA.regs (σ : RState) (x : ShA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pa ∧ ShapeIn x.R x.b x.pa x.p ∧ ShapeLive σ.store x.p

/-- **`ib_check_tele(rdi p, rsi MS) → rax s`**: member `i`'s former checked, M4b's `checkBlockTele mode fe nP ms`;
`rax` its sort's level (a level that decodes: `lvl_equiv`'s pre). -/
structure TeleA extends ShA where
  i : Nat

def teleSig (nd : Nat) : ISig TeleA (CValH × Handle) where
  regs σ x t := x.toShA.regs σ t ∧ x.i < x.p.members.length ∧
    ShapeAt x.R x.b x.pa x.p (fun hdr => t.regs.rsi.toBitVec = MsAddr hdr x.i) ∧ x.b.top ≤ x.b.bw.length
  res v σ' s := s.regs.rax.toBitVec.toNat = v.2 ∧ (σ'.store.decodeL v.2).isSome
  xcells x := ROCells x.R ∗ x.b.cells
  xacc x := ROAcc x.R ∧ x.b.acc
  need := 32 + nd

def teleC (nd : Nat) : Contract (IArgs T TeleA) :=
  ibXC T (teleSig nd) (fun x fe => @checkBlockTele RState T.I x.mode fe x.p.nP (x.p.members.getD x.i default))
    (fun a _ _ _ => 3 * (a.a.p.nP + (a.a.p.members.getD a.a.i default).nIdx) < 2 ^ 32)

/-- **`ib_check_agree(rdi p, rsi Sl)`**: M4b's `checkBlockAgree mode fe nP cvTa₀ s₀ rest`, `cvTa₀` member 0's former
at its telescope, `s₀ = ss[0]`, `rest` members 1 .. k-1 with `ss[1..]` (the sorts `ib_check_tele` answered, a u32
list at `Sl`, read and handed back). -/
structure AgreeA extends ShA where
  Sl : BitVec 64
  ss : List Handle

def agreeSig (nd : Nat) : ISig AgreeA Unit where
  regs σ x t := x.toShA.regs σ t ∧ t.regs.rsi.toBitVec = x.Sl ∧ x.ss.length = x.p.members.length ∧
    0 < x.ss.length ∧ (∀ s ∈ x.ss, (σ.store.decodeL s).isSome ∧ s < 2 ^ 32)
  res _ _ _ := True
  xcells x := ROCells x.R ∗ IbList x.Sl (u32s x.ss)
  xacc x := ROAcc x.R ∧ RdOK x.Sl (4 * x.ss.length)
  need := 64 + nd

def agreeC (nd : Nat) : Contract (IArgs T AgreeA) :=
  ibC T (agreeSig nd) (fun x fe => @checkBlockAgree RState T.I x.mode fe x.p.nP (x.p.members.getD 0 default).cvT
    (x.ss.getD 0 0) (((x.p.members.drop 1).map (·.cvT)).zip (x.ss.drop 1)))

/-- The IND descriptor's word 0 of a capability record: `CK_IND | eta << 16 | neverZero << 17`. -/
def capsW0 (v : IndCapsH) : BitVec 64 := BitVec.ofNat 64 (4 + 2 ^ 16 * v.eta.toNat + 2 ^ 17 * v.neverZero.toNat)

/-- Its word 3: `nparams | nIdx << 32`. -/
def capsW3 (v : IndCapsH) : BitVec 64 := BitVec.ofNat 64 (v.nparams + 2 ^ 32 * v.nIdx)

/-- **`ib_caps_at(rdi p, rsi i, edx isRec, rcx D)`**: M4b's `blockCapsAt p i isRec`, written into the descriptor
`D`'s words 0 and 3 .. 7 (any bytes before; words 1, 2 the caller's): word 4 the `all` list, word 5 the `ctors`
list, both counted u32 lists made in the room in that order (`ib_alloc`), words 6, 7 zero. `FA` is what
`ib_flags_at` reads of the SHAPE. -/
structure CapsA extends ShA where
  i : Nat
  isRec : Bool
  D : BitVec 64

/-- The descriptor's written words and the two lists, at the answer `v`, made in the room `[rt, rt')`. -/
def capsOut (D : BitVec 64) (v : IndCapsH) (rt rt' : BitVec 64) : SepProp :=
  ∃∗ aw : List (BitVec 64), ∃∗ cw : List (BitVec 64),
    ⌜LpsAt v.all aw ∧ LpsAt v.ctors cw ∧ rt'.toNat = rt.toNat + 8 * aw.length + 8 * cw.length⌝ ∗
    ((D ↦₆₄ capsW0 v) ∗ ((D + 24#64) ↦₆₄* [capsW3 v, rt, rt + BitVec.ofNat 64 (8 * aw.length), 0#64, 0#64]) ∗
      (rt ↦₆₄* aw) ∗ ((rt + BitVec.ofNat 64 (8 * aw.length)) ↦₆₄* cw))

def capsSig (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : ISig CapsA IndCapsH where
  regs σ x t := x.toShA.regs σ t ∧ t.regs.rsi.toBitVec.toNat = x.i ∧
    (t.regs.rdx.toBitVec.setWidth 32).toNat = x.isRec.toNat ∧ t.regs.rcx.toBitVec = x.D ∧ FA x.R x.pa x.p
  res _ _ _ := True
  xcells x := ROCells x.R
  xacc x := ROAcc x.R ∧ WrOK x.D 8 ∧ WrOK (x.D + 24#64) 40
  out x v _ rt rt' := capsOut x.D v rt rt'
  need := 48 + nd

def capsC (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (IArgs T CapsA) :=
  ibWC T (capsSig FA nd) (fun x => memRegion x.D 8 ∗ memRegion (x.D + 24#64) 40)
    (fun x _ => @blockCapsAt RState T.I x.p x.i x.isRec)

/-- **`ib_is_rec(rdi p) → eax`**: M4b's `blockIsRec p`. Its frame (the `k` names) is taken after the room test
against the limit word: `need` the four pushes. -/
def isRecSig : ISig ShA Bool where
  regs := ShA.regs
  res := resB
  xcells x := ROCells x.R
  xacc x := ROAcc x.R
  out _ _ _ rt rt' := ⌜rt' = rt⌝
  need := 32

def isRecC : Contract (IArgs T ShA) :=
  ibC T isRecSig (fun x _ => @blockIsRec RState T.I x.p)

/-- **`ib_check_sum_ctor(rdi p, rsi MS, rdx CS, rcx mode)`**, member `i`'s constructor `j`, `rcx = isProp + 2 large`:
M4b's `checkSumCtor mode fe fe T lps nP nIdx resSort isProp large cvC nF cvTa` (`T` the member's name, `lps` the
block's, `cvTa` the member's former at its telescope; the pre-block view is the view in hand, as the pass calls it:
`checkBlockCtors mode fe₁ fe₁`). -/
structure SumA extends ShA where
  i : Nat
  j : Nat
  isProp : Bool

def sumSig (nd : Nat) : ISig SumA Unit where
  regs σ x t := x.toShA.regs σ t ∧ x.i < x.p.members.length ∧
    x.j < (x.p.members.getD x.i default).ctors.length ∧
    ShapeAt x.R x.b x.pa x.p (fun hdr => t.regs.rsi.toBitVec = MsAddr hdr x.i ∧
      ∃ e, InRO x.R (MsAddr hdr x.i) e ∧ e.length = 5 ∧ t.regs.rdx.toBitVec = CsAddr hdr e x.j) ∧
    t.regs.rcx.toBitVec.toNat = x.isProp.toNat + 2 * x.p.large.toNat ∧ x.b.top ≤ x.b.bw.length
  res _ _ _ := True
  xcells x := ROCells x.R ∗ x.b.cells
  xacc x := ROAcc x.R ∧ x.b.acc
  need := 96 + nd

def sumC (nd : Nat) : Contract (IArgs T SumA) :=
  ibXC T (sumSig nd) (fun x fe =>
    let ms := x.p.members.getD x.i default
    let c := ms.ctors.getD x.j default
    @checkSumCtor RState T.I x.mode fe fe ms.cvT.name x.p.lps x.p.nP ms.nIdx x.p.resSort x.isProp x.p.large
      c.1 c.2 ms.cvT)
    (fun a _ _ x' =>
      3 * (a.a.p.nP + ((a.a.p.members.getD a.a.i default).ctors.getD a.a.j default).2) < 2 ^ 32 ∧
        x'.env = a.x.env)

/-- **`ib_check_ctors(rdi p, esi isProp)`**: M4b's `checkBlockCtors mode fe fe {p with isProp} p.members`. -/
structure CtorsA extends ShA where
  isProp : Bool

def ctorsSig (nd : Nat) : ISig CtorsA Unit where
  regs σ x t := x.toShA.regs σ t ∧ (t.regs.rsi.toBitVec.setWidth 32).toNat = x.isProp.toNat ∧
    x.b.top ≤ x.b.bw.length
  res _ _ _ := True
  xcells x := ROCells x.R ∗ x.b.cells
  xacc x := ROAcc x.R ∧ x.b.acc
  need := 64 + (96 + nd)

def ctorsC (nd : Nat) : Contract (IArgs T CtorsA) :=
  ibXC T (ctorsSig nd) (fun x fe =>
    @checkBlockCtors RState T.I x.mode fe fe { x.p with isProp := x.isProp } x.p.members)
    (fun a _ _ x' => (∀ m ∈ a.a.p.members, ∀ c ∈ m.ctors, 3 * c.2 < 2 ^ 32) ∧ x'.env = a.x.env)

/-- **`ib_check_idx_sorts(rdi p)`**: M4b's `checkBlockIdxSorts mode fe p p.members`. -/
def idxSig (nd : Nat) : ISig ShA Unit where
  regs := ShA.regs
  res _ _ _ := True
  xcells x := ROCells x.R
  xacc x := ROAcc x.R
  need := 48 + nd

def idxC (nd : Nat) : Contract (IArgs T ShA) :=
  ibC T (idxSig nd) (fun x fe => @checkBlockIdxSorts RState T.I x.mode fe x.p x.p.members)

/-- **`ib_check_bound(rdi p)`**: M4b's `checkBlockBound mode fe p` (`ib_flags_at`'s bit `boundedProp`, then the
tail jump to `ib_check_ctors(p, 0)`). -/
def boundSig (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : ISig ShA Unit where
  regs σ x t := x.regs σ t ∧ FA x.R x.pa x.p ∧ x.b.top ≤ x.b.bw.length
  res _ _ _ := True
  xcells x := ROCells x.R ∗ x.b.cells
  xacc x := ROAcc x.R ∧ x.b.acc
  need := 64 + (96 + nd)

def boundC (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (IArgs T ShA) :=
  ibC T (boundSig FA nd) (fun x fe => @checkBlockBound RState T.I x.mode fe x.p)

def consSig (nd : Nat) : ISig ShA Unit where
  regs σ x t := t.regs.rdi.toBitVec = x.pa ∧ ShapeIn x.R x.b x.pa x.p ∧ ShapeLive σ.store x.p ∧
    x.b.top ≤ x.b.bw.length
  res _ _ _ := True
  xcells x := ROCells x.R ∗ x.b.cells
  xacc x := ROAcc x.R ∧ x.b.acc
  view x fe _ := consBlockCtors x.p.nP x.p.ctorGroups fe
  need := 48 + nd

def consC (nd : Nat) : Contract (IArgs T ShA) :=
  ibC T (consSig nd) (fun x _ => @bumpLGenN RState T.I (x.p.ctorGroups.foldl (fun n cg => n + cg.2.length) 0))

/-! ## `ib_abs_ctor_sorts` -/

/-- The ghost of `all_lparams_defined(rdi L, rsi e)` with the counted list read-only on its own, not a record of the chunks. -/
structure LpsRE where
  L : BitVec 64
  lps : List Handle
  e : Handle

def allLPRG (nd : Nat) : Contract (KArgs T.V LpsRE) :=
  rmC T.V { regs := fun σ x t => t.regs.rdi.toBitVec = x.L ∧ t.regs.rsi.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧
              (σ.store.decNs x.lps).isSome,
            res := resB, xcells := fun x => LpsRO x.L x.lps, need := nd }
    (fun x _ _ => @allLevelParamsDefined RState T.I x.lps x.e) fuelTop

structure AbsA where
  mode : ConLeche.CheckMode
  R : RO
  nc : BitVec 64
  ctx : NestCtx
  isProp : Bool
  cs : BitVec 64
  oa : BitVec 64
  css : List (List (CValH × Nat))
  oss : List (List (List NestFieldKind × Handle))
  holes : List Handle
  ow : List (BitVec 64)

def AbsA.regs (σ : RState) (x : AbsA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.nc ∧ (t.regs.rsi.toBitVec.setWidth 32).toNat = x.isProp.toNat ∧
    t.regs.rdx.toBitVec = x.cs ∧ t.regs.rcx.toBitVec.toNat = x.css.flatten.length ∧ t.regs.r8.toBitVec = x.oa ∧
    x.css.length = x.oss.length ∧ (∀ i (h1 : i < x.css.length) (h2 : i < x.oss.length),
      x.css[i].length = x.oss[i].length) ∧
    (∀ j (hj : j < x.css.flatten.length), ∃ cw, InRO x.R (x.cs + BitVec.ofNat 64 (24 * j)) cw ∧ cw.length = 3 ∧
      (lo32 cw 1).toNat = x.css.flatten[j].2) ∧
    x.ow.length = 2 * x.oss.flatten.length ∧
    (∀ j (hj : j < x.oss.flatten.length), (lo32 x.ow (2 * j)).toNat = x.oss.flatten[j].2) ∧
    (∀ o ∈ x.oss.flatten, LiveE σ.store o.2) ∧ LiveL σ.store x.ctx.sort ∧ (∀ n ∈ x.ctx.lps, LiveNm σ.store n)

/-- **`ib_abs_ctor_sorts(...)`**: M4b's `checkAbsCtorSortsAll mode fe ctx isProp css oss`;
the room's top back at its entry value; the NCTX and OUTS words handed back unchanged. `need` its 64 bytes plus
`nd`. -/
def absSig (nd : Nat) : ISig AbsA Unit where
  regs := AbsA.regs
  res _ _ _ := True
  xcells x := Nest.NctxFix x.nc x.ctx x.holes ∗ (x.oa ↦₆₄* x.ow) ∗ ROCells x.R
  xacc x := ROAcc x.R ∧ RdOK x.oa (8 * x.ow.length)
  out _ _ _ rt rt' := ⌜rt' = rt⌝
  need := 64 + nd

def absC (nd : Nat) : Contract (IArgs T AbsA) :=
  ibC T (absSig nd) (fun x fe => @checkAbsCtorSortsAll RState T.I x.mode fe x.ctx x.isProp x.css x.oss)

end Own

end ConLecheX86.Prove.F11.G2
