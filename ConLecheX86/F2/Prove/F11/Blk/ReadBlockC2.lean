import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.Drv.Shape
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F11.Blk.MemberCountsC
import ConLecheX86.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.G4T.NCallees
import ConLecheX86.F2.Prove.F11.G4T.NCallees
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RsTgt RcLive)

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## The maker `st_mk_nanon` at the tier -/

section Makers

variable [XHost] (T : TierI)

/-- A name handle answer: `rax` the handle, a name node that decodes. -/
def resNm (v : Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v ∧ Leaf.LiveNm σ'.store v

def mkNAnonT (nd : Nat) : Contract (KArgs T.V Leaf.U0) :=
  rmC T.V { regs := fun _ _ _ => True, res := resNm, need := nd }
    (fun _ _ _ => @internNNodeF2 RState T.I .anonymous) fuelTop

end Makers

/-! ## The ghost and what the call asks -/

structure RbA where
  S : BitVec 64
  b : Blk
  o : Nat
  block : List CInfoH
  nPd : Nat
  r0 : RState

namespace RbA
variable (x : RbA)
/-- The BLOCK header word (`nT | nC << 16 | nR << 32`). -/
abbrev hw : BitVec 64 := x.b.bw.getD x.o 0#64
/-- The TYPE count (the member count `k`). -/
abbrev nT : Nat := x.hw.toNat % 2 ^ 16
/-- The CTOR count. -/
abbrev nC : Nat := x.hw.toNat / 2 ^ 16 % 2 ^ 16
/-- The REC count. -/
abbrev nR : Nat := x.hw.toNat / 2 ^ 32 % 2 ^ 16
/-- The entry's address `bb + 8 o` (`SH_BLOCK`). -/
abbrev a : BitVec 64 := x.b.bb + BitVec.ofNat 64 (8 * x.o)
end RbA

/-- The rules of a recursor record (none for the other kinds). -/
def recRules : CInfoH → List RecRuleH
  | .recInfo _ _ _ _ rules => rules
  | _ => []

structure RbLive (st : Store) (x : RbA) : Prop where
  cv : ∀ c ∈ x.block, G2.CVLiveN st c.cv
  rhs : ∀ c ∈ x.block, ∀ ru ∈ recRules c, ru.rhs < 2 ^ 32
  rhsLive : ∀ c ∈ x.block, ∀ ru ∈ recRules c, LiveE st ru.rhs
  ctor : ∀ c ∈ x.block, ∀ ru ∈ recRules c, Leaf.LiveNm st ru.ctor

def RbA.regs (σ : RState) (x : RbA) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.rdi.toBitVec.toNat = x.o ∧ t.regs.rsi.toBitVec.toNat = x.nPd ∧
    x.nPd < 2 ^ 32 ∧ F1.Decl.BlockAt x.b.bw x.b.top x.o x.block ∧ x.b.top ≤ x.b.bw.length ∧
    x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64 ∧ RbLive σ.store x

/-! ## The answer -/

def rbRes (v : Except CheckError BlockShape) (σ' : RState) (_ : MachineData) : Prop :=
  ∃ p, v = .ok p ∧ G2.ShapeLive σ'.store p ∧ Drv.ShapeLive σ'.store p ∧ (∀ rc ∈ p.recs, RcLive σ'.store rc) ∧
    ∀ rc ∈ p.recs, G2.CVLiveN σ'.store rc.cvR

/-- The chunks the caller lends read-only after the call: the SHAPE header, the MS, CS and RS arrays, BLOCK. -/
def rbR (b : Blk) (rt : BitVec 64) (hdr mw cw rw : List (BitVec 64)) : RO :=
  [(rt, hdr), (G2.shMembers hdr, mw), (G2.shCtors hdr, cw), (shRecs hdr, rw), (b.bb, b.bw)]

/-- **The layout of the records made** in `[rt, rt')`: the SHAPE header at `rt` (9 words), MS at `rt + 72` (5 words
per member), CS at `+ 40 k` (room for `nC` entries; the first `|cw| / 3` written, in group order), RS at `+ 24 nC` (6
words per recursor), then the names array (`round8 (4 k)` bytes) and `ib_ctor_groups`' member array
(`round8 (4 nC)` bytes). -/
structure RbLayout (x : RbA) (rt rt' : BitVec 64) (hdr mw cw rw : List (BitVec 64)) : Prop where
  hlen : hdr.length = 9
  ms : G2.shMembers hdr = rt + 72#64
  cs : G2.shCtors hdr = rt + BitVec.ofNat 64 (72 + 40 * x.nT)
  rs : shRecs hdr = rt + BitVec.ofNat 64 (72 + 40 * x.nT + 24 * x.nC)
  mlen : mw.length = 5 * x.nT
  clen : cw.length ≤ 3 * x.nC
  rlen : rw.length = 6 * x.nR
  top : rt'.toNat = rt.toNat + 72 + 40 * x.nT + 24 * x.nC + 48 * x.nR + round8 (4 * x.nT) + round8 (4 * x.nC)

/-- **RS entry `j`'s own fields**:
`RS_NAME`, `RS_TYPE` (word `6 j`), `RS_MI`, `RS_RP` (word `6 j + 1`, both below `2^32`), `RS_NRULES` (high half of
word `6 j + 2`; the low half is `RS_TGT`, `RsTgt`), `RS_LPS` (word `6 j + 3`: the recursor's level parameters as a
list in BLOCK), `RS_RULES` (word `6 j + 4`: its rules as a rule list in BLOCK, `RulesAt`), `RS_ISK` (word `6 j + 5`). -/
structure RsField (b : Blk) (rw : List (BitVec 64)) (j : Nat) (r : RecShape) : Prop where
  name : (lo32 rw (6 * j)).toNat = r.cvR.name
  type : (hi32 rw (6 * j)).toNat = r.cvR.type
  mI : (lo32 rw (6 * j + 1)).toNat = r.mI
  rP : (hi32 rw (6 * j + 1)).toNat = r.rP
  mI_lt : r.mI < 2 ^ 32
  rP_lt : r.rP < 2 ^ 32
  nrules : (hi32 rw (6 * j + 2)).toNat = r.rules.length
  lps : b.LpsL (rw.getD (6 * j + 3) 0#64) r.cvR.levelParams
  /-- the rule list's word `l` of BLOCK, its `2 |rules|` words inside BLOCK, every rule's right-hand side a u32
  (`RulesAt` reads it as the whole word; `RbLive.rhs` bounds it), and the rules there -/
  rules : ∃ l, rw.getD (6 * j + 4) 0#64 = b.bb + BitVec.ofNat 64 (8 * l) ∧ l + 2 * r.rules.length ≤ b.bw.length ∧
    (∀ rl ∈ r.rules, rl.rhs < 2 ^ 32) ∧ F1.Decl.RulesAt b.bw l r.rules
  isK : (rw.getD (6 * j + 5) 0#64).toNat = r.isK.toNat

/-- **The RS entries' own fields**, every recursor of `p` (with `RsTgt`, the whole RS entry). -/
def RsFields (b : Blk) (p : BlockShape) (rw : List (BitVec 64)) : Prop :=
  rw.length = 6 * p.recs.length ∧ ∀ j (hj : j < p.recs.length), RsField b rw j p.recs[j]

variable [XHost]

def rbOut (T : TierI) (x : RbA) (v : Except CheckError BlockShape) (s : MachineData) (rt rt' : BitVec 64) :
    SepProp :=
  ∃∗ p : BlockShape, ∃∗ hdr : List (BitVec 64), ∃∗ mw : List (BitVec 64), ∃∗ cw : List (BitVec 64),
    ∃∗ rw : List (BitVec 64),
    ⌜v = .ok p ∧ s.regs.rax.toBitVec = rt ∧ RbLayout x rt rt' hdr mw cw rw ∧
      G2.ShapeIn (rbR x.b rt hdr mw cw rw) x.b rt p ∧ Drv.ShapeIn (rbR x.b rt hdr mw cw rw) rt p hdr mw cw ∧
      RsTgt p rw ∧ RsFields x.b p rw ∧
      Dgen.GShape (rbR x.b rt hdr mw cw rw) x.b rt p (hi32 hdr 3).toNat x.block hdr mw cw rw ∧
      (∀ ms ∈ p.members, ∃ D, ms.nIdx ≤ D ∧ 3 * D < 2 ^ 32) ∧
      ∀ r' : RState, @readBlockF2 RState T.I x.nPd x.block x.r0 = .ok (v, r') →
        ConLecheX86.F2.Prove.F11.G4T.ParamLvlsAt r'.store p.lps (hi32 hdr 3).toNat⌝ ∗
    ((rt ↦₆₄* hdr) ∗ (G2.shMembers hdr ↦₆₄* mw) ∗ (G2.shCtors hdr ↦₆₄* cw) ∗
      memRegion (G2.shCtors hdr + BitVec.ofNat 64 (8 * cw.length)) (24 * x.nC - 8 * cw.length) ∗
      (shRecs hdr ↦₆₄* rw) ∗
      memRegion (shRecs hdr + BitVec.ofNat 64 (48 * x.nR)) (round8 (4 * x.nT) + round8 (4 * x.nC)))

def rbSig (T : TierI) (nd : Nat) : ISig RbA (Except CheckError BlockShape) where
  regs σ x t := RbA.regs σ x t ∧ x.r0 = σ
  res := rbRes
  xcells x := x.b.cells ∗ ((x.S + 1112#64) ↦₆₄ᵣ x.b.bb)
  xacc x := x.b.acc ∧ RdOK (x.S + 1112#64) 8
  out := rbOut T
  need := 80 + nd

variable (T : TierI)

/-- **`ib_read_block(rdi o, rsi nPd) -> rax p`** in the F11 form: M4b's `readBlock nPd block` at the tier; on return
`.ok p` and the SHAPE of `p` at `rax` (the room's old top); a reject or a callee's give-up claims nothing. -/
def readBlockIC (nd : Nat) : Contract (IArgs T RbA) :=
  ibC T (rbSig T nd) (fun x _ => @readBlockF2 RState T.I x.nPd x.block)

theorem igeom_refl (x : ConLecheX86.F2.Prove.F7.KImg T.V) : IGeom T x x :=
  ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩

theorem igeom_trans {a b c : ConLecheX86.F2.Prove.F7.KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) :
    IGeom T a c :=
  ⟨ConLecheX86.F2.Prove.F7.Geom.trans h1.1 h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
    T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

end ConLecheX86.F2.Prove.F11.Blk
