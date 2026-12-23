import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCuts2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockRsF2
import ConLecheX86.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.Prove.F9.LpsEq
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F11.G4T.NCallees
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo mSort mElim mRecs ipOf)

section RunSpecSec

/-- **The model's answer from the tail's six facts**, a hypothesis of
this module's lemmas in exactly that form. -/
def RunSpec (I : IndCtx RState) (nPd : Nat) (block : List CInfoH) : Prop :=
  ∀ (cvT0 : CValH) (cvTs' : List CValH) (cs : List (CValH × Nat × Nat))
    (r0 : CValH × Nat × Nat × Bool × List RecRuleH)
    (rs' : List (CValH × Nat × Nat × Bool × List RecRuleH)),
    blockSplit block = some (cvT0 :: cvTs', cs, r0 :: rs') →
    ∀ (ns : List Nat) (s0 s1 s2 s3 s4 s5 : RState) (sv z lvls : Handle) (eq : Option Bool)
      (groups : List (List (CValH × Nat))) (recsL : List RecShape) (shape : BlockShape),
    @blockMemberCounts RState I nPd (cvT0 :: cvTs').length cs.length ((cvT0 :: cvTs').map (·.name))
        (r0 :: rs') 0 (cvT0 :: cvTs') s0 = .ok (.ok ns, s0) →
    (cvT0 :: cvTs').all (fun c => c.levelParams == cvT0.levelParams) = true →
    cs.all (fun c => c.2.1 == nPd) = true →
    cs.all (fun c => c.1.levelParams == cvT0.levelParams) = true →
    (@mSort RState I nPd (ns.headD 0) cvT0.type) s0 = .ok (sv, s1) →
    (@zeroLevelF2 RState I) s1 = .ok (z, s2) →
    (@lvlEq? RState I sv z) s2 = .ok (eq, s3) →
    (@paramLevelsMkF2 RState I cvT0.levelParams) s3 = .ok (lvls, s4) →
    (@blockGroups RState I ((cvT0 :: cvTs').map (·.name)) lvls nPd (cvT0 :: cvTs').length
      (cs.map fun c => (c.1, c.2.2))) s4 = .ok (groups, s4) →
    (@mRecs RState I ((cvT0 :: cvTs').map (·.name)) (r0 :: rs')) s4 = .ok (recsL, s4) →
    (@mElim RState I cvT0.levelParams r0.1.levelParams
      ((((cvT0 :: cvTs').zip ns).zip groups).map fun a => ⟨a.1.1, a.1.1, a.1.2, a.2⟩) recsL nPd sv
      (ipOf eq)) s4 = .ok (shape, s5) →
    (@readBlockF2 RState I nPd block) s0 = .ok (.ok { shape with flags := blockFlagsOf block }, s5)

end RunSpecSec

/-! ## The SHAPE header's words, as the tail writes them -/

/-- The word of the SHAPE header whose two halves are `lo` and `hi`. -/
def halves (lo hi : Nat) : BitVec 64 := BitVec.ofNat 64 (lo % 2 ^ 32 + 2 ^ 32 * (hi % 2 ^ 32))

/-- The header with `SH_BITS` (the low half of word 3) set to `bits`, `SH_LVLS` (its high half) kept. -/
def hdrFin (hdr : List (BitVec 64)) (bits : Nat) : List (BitVec 64) :=
  hdr.set 3 (halves bits (hi32 hdr 3).toNat)

def bitsOf (large isProp pres : Bool) : Nat :=
  (if large then 1 else 0) + (if isProp then 2 else 0) + (if pres then 4 else 0)

/-- The mutable ghost at a tail cut. `cs` is the CS array as a separation assertion (the room before
`ib_ctor_groups`, the written entries and the rest after it). -/
structure G (T : TierI) where
  /-- the member counts, `ib_member_counts`' answer -/
  ns : List Nat
  /-- the SHAPE header words -/
  hdr : List (BitVec 64)
  /-- the MS words -/
  mw : List (BitVec 64)
  /-- the RS words (never changed in the tail) -/
  rw : List (BitVec 64)
  /-- the names, u32 (never changed) -/
  nw : List (BitVec 32)
  /-- the CS array -/
  cs : SepProp
  /-- the model state -/
  σ : RState
  /-- the knot image -/
  x : KImg T.V
  /-- the fuel word -/
  φ : Nat
  /-- the room's top -/
  rt : BitVec 64
  nc : Nat

structure HdrN {T : TierI} (a : IArgs T RbA) (hdr : List (BitVec 64)) (nc : Nat) : Prop where
  len : hdr.length = 9
  k : (lo32 hdr 0).toNat = a.a.nT
  /-- `SH_NC`: `0` before `ib_ctor_groups`, its entry count after it -/
  nc : (hi32 hdr 0).toNat = nc
  nr : (lo32 hdr 1).toNat = a.a.nR
  np : (hi32 hdr 1).toNat = a.a.nPd
  blk : hdr.getD 5 0#64 = a.a.a
  ms : hdr.getD 6 0#64 = msA a
  cs : hdr.getD 7 0#64 = csA a
  rs : hdr.getD 8 0#64 = rsA a
  lps : a.a.b.LpsL (hdr.getD 4 0#64) (lps0 a)

theorem HdrN.of_hdrL {T : TierI} {a : IArgs T RbA} {hdr : List (BitVec 64)} (h : HdrL a hdr) :
    HdrN a hdr 0 :=
  ⟨h.len, h.k, h.nc0, h.nr, h.np, h.blk, h.ms, h.cs, h.rs, h.lps⟩

/-! ## The memory and the facts every tail cut shares -/

section Cut

variable [XHost] (T : TierI) (nd : Nat)

/-- **The memory of a tail cut** at `sp = rsp`: the frame (slot 24 the present word, slot 32 the bits as `s32`),
the core state at the ghost, the records, and the bytes the room grew by since the five allocs
(`memRegion (rt5 a) (g.rt - rt5 a)`: nothing before `ib_ctor_groups`, its member array after it), beside the
caller's frame `R`. -/
def TMem (a : IArgs T RbA) (t : MachineData) (ra : Int64) (R : SepProp) (sp : BitVec 64) (s32 : SepProp)
    (g : G T) : SepProp :=
  Frm T a t ra sp ((sp + 24#64) ↦₆₄ presW T a) s32 ∗ Core T nd a g.x g.φ g.rt ∗
    ((hA a ↦₆₄* g.hdr) ∗ (msA a ↦₆₄* g.mw) ∗ g.cs ∗ (rsA a ↦₆₄* g.rw) ∗ IbList (nmA a) g.nw ∗
      memRegion (nmA a + BitVec.ofNat 64 (4 * a.a.nT)) (round8 (4 * a.a.nT) - 4 * a.a.nT) ∗
      memRegion (rt5 a) (g.rt.toNat - (rt5 a).toNat)) ∗ R

/-- **The facts every tail cut shares**: `Fx` (the frame and the entry's facts), `rbx` the SHAPE, the header's
fixed words, the MS and names entries the loops wrote, the RS entries, the counts, the three `.all` tests passed,
the model state an extension of the entry's, the image and the room above the entry's. -/
structure TFx (a : IArgs T RbA) (t s : MachineData) (g : G T) : Prop extends Fx T nd a t s a.x a.φ where
  repG : KRep T.V a.fe g.x g.σ
  /-- the geometry, the access facts and the fuel bound AT THE CUT'S OWN image, beside `Fx`'s at the entry's -/
  geoG : ConLecheX86.F2.Prove.F11.IGeom T a.x g.x
  kaccG : KAcc T.V a.S a.B g.x
  φleG : g.φ ≤ a.φ
  split : blockSplit a.a.block = some (cvTs a, ctors a, recs a)
  tlen : (cvTs a).length = a.a.nT
  rlen : (recs a).length = a.a.nR
  rbx : s.regs.rbx.toBitVec = hA a
  hdr : HdrN a g.hdr g.nc
  ms : MsUpTo a g.mw a.a.nT
  nidx : RbCut.MsNIdx a g.mw g.ns
  nm : NmUpTo a g.nw a.a.nT
  rs : RsUpTo a g.rw a.a.nR
  cnt : CountsOK T a g.ns
  tl : TlUpTo a a.a.nT
  cp : CpUpTo a a.a.nC
  cl : ClUpTo a a.a.nC
  ext : a.σ.store.Ext g.σ.store
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img
  rooms : IbRoomOK a.rb g.rt a.rl
  racc : IbRoomAcc a.S g.rt a.rl
  rtle : (rt5 a).toNat ≤ g.rt.toNat

end Cut

section Answer

variable [XHost] (T : TierI) (nd : Nat)

/-- **The records stand for the shape `p`** at the room's old top, with the header `hdr`, MS words `mw` and CS
words `cw` (`rbOut`'s facts, without the separation part). -/
structure Stands (a : IArgs T RbA) (st : Store) (p : BlockShape) (hdr mw cw : List (BitVec 64))
    (rw : List (BitVec 64)) (rt' : BitVec 64) : Prop where
  layout : RbLayout a.a a.rt rt' hdr mw cw rw
  shape : G2.ShapeIn (rbR a.a.b a.rt hdr mw cw rw) a.a.b a.rt p
  drv : Drv.ShapeIn (rbR a.a.b a.rt hdr mw cw rw) a.rt p hdr mw cw
  tgt : RsTgt p rw
  rsf : RsFields a.a.b p rw
  live : G2.ShapeLive st p ∧ Drv.ShapeLive st p ∧ ∀ rc ∈ p.recs, RcLive st rc
  /-- `SH_BLOCK` (word 5): the BLOCK word the block was read from (`HdrN.blk`, `RbA.regs`' `BlockAt`) -/
  blk : ∃ o, hdr.getD 5 0#64 = a.a.b.bb + BitVec.ofNat 64 (8 * o) ∧
    F1.Decl.BlockAt a.a.b.bw a.a.b.top o a.a.block
  /-- `SH_LPS` (word 4) in BLOCK (`HdrN.lps`) -/
  hlps : a.a.b.LpsL (hdr.getD 4 0#64) p.lps
  /-- `MS_CTOR0` of member `t`: the constructors of the members before it (`ib_ctor_groups`' `cgMs`) -/
  ctor0 : ∀ t (ht : t < p.members.length),
    (ConLecheX86.Prove.F11.msCtor0 mw t).toNat = ((p.members.take t).map (·.ctors.length)).sum
  /-- `MS_LPS` of member `t` in BLOCK (`MsW.lps`) -/
  mlps : ∀ t (ht : t < p.members.length), a.a.b.LpsL (mw.getD (5 * t + 3) 0#64) (p.members[t]).cvT.levelParams
  /-- the CS words are the block's constructors in group order -/
  cs : ConLecheX86.Prove.F11.CsRep p.allCtors cw
  /-- `CS_LPS` of every constructor in BLOCK -/
  csl : ∀ j (hj : j < p.allCtors.length),
    a.a.b.LpsL (ConLecheX86.Prove.F11.csLps cw j) (p.allCtors[j]).1.levelParams
  /-- every member's index count has room (`Drv.ShNIdxRoom p`, written out) -/
  room : ∀ ms ∈ p.members, ∃ D, ms.nIdx ≤ D ∧ 3 * D < 2 ^ 32
  /-- `SH_LVLS` (the high half of word 3) is the interned `paramLevels p.lps` in `st` -/
  plv : G4T.ParamLvlsAt st p.lps (hi32 hdr 3).toNat
  /-- every recursor's common data is live in `st` -/
  cvr : ∀ rc ∈ p.recs, G2.CVLiveN st rc.cvR

end Answer

/-! ## The five cuts of the tail -/

section Cuts

variable [XHost] (T : TierI) (nd : Nat)

structure Ps0 (a : IArgs T RbA) (t s : MachineData) (g : G T) : Prop extends TFx T nd a t s g where
  /-- the state is the entry's: the strip is a pure reader. NOT the image: at a cut after the five allocs
  RB's `ClPre` carries `Fx … w.x w.φ` for the cut's OWN image, which is
  what the allocs handed back, tied to `a.x` only by `TFx.geoG`. `g.x = a.x` would be unsatisfiable. -/
  same : g.σ = a.σ ∧ g.rt = rt5 a
  /-- `ib_ctor_groups` has not run: `SH_NC` is still `0` -/
  nc0 : g.nc = 0
  cs : g.cs = memRegion (csA a) (24 * a.a.nC)
  /-- member 0's type is no sort after `nPd + ns 0` binders: `mSort` is `zeroLevel` at this state -/
  nosort : ∀ cv, (cvTs a)[0]? = some cv →
    ∀ (h : Handle) (σ' : RState), (@zeroLevelF2 RState T.I) a.σ = .ok (h, σ') →
      (@mSort RState T.I a.a.nPd (g.ns.headD 0) cv.type) a.σ = .ok (h, σ')

structure Pz (a : IArgs T RbA) (t s : MachineData) (g : G T) (sv : Handle) : Prop
    extends TFx T nd a t s g where
  /-- `ib_ctor_groups` has not run: `SH_NC` is still `0` -/
  nc0 : g.nc = 0
  cs : g.cs = memRegion (csA a) (24 * a.a.nC)
  sort : (hi32 g.hdr 2).toNat = sv
  /-- the model's sort part ran from the entry's state to this one -/
  run : ∀ cv, (cvTs a)[0]? = some cv → (@mSort RState T.I a.a.nPd (g.ns.headD 0) cv.type) a.σ = .ok (sv, g.σ)
  /-- the sort is a live level of the state -/
  live : Leaf.LiveL g.σ.store sv
  /-- **The room's top is the five allocs' top**. `TFx.rtle` only bounds it from below, and the
  memory of a cut is true at a LARGER top too (the bytes above `rt5` are owned either way), so without this the
  layout the records stand for (`zStands`' `hrt`: the member array at `rt5 + round8 (4 nC)`) is out of reach at
  the `ib_ctor_groups` return. Every supplier has it by construction -- `clEndG`'s `rt` field IS `rt5 a`. -/
  rt : g.rt = RbCut.rt5 a

/-- **The model's run up to the state before the elimination part** (`s4` of `hrun`): the sort, `zeroLevel`,
`lvlEq?`, `paramLevels`, the groups and the recursors, from the entry's state `a.σ` to `g.σ`. -/
structure MRun (a : IArgs T RbA) (g : G T) (cv : CValH) (sv lvls : Handle) (eq : Option Bool)
    (groups : List (List (CValH × Nat))) (recsL : List RecShape) : Prop where
  /-- the sort part and `zeroLevel`, through the states `s1`, `s2`, `s3` -/
  mid : ∃ s1 s2 s3 : RState, ∃ z : Handle,
    (@mSort RState T.I a.a.nPd (g.ns.headD 0) cv.type) a.σ = .ok (sv, s1) ∧
    (@zeroLevelF2 RState T.I) s1 = .ok (z, s2) ∧
    (@lvlEq? RState T.I sv z) s2 = .ok (eq, s3) ∧
    (@paramLevelsMkF2 RState T.I cv.levelParams) s3 = .ok (lvls, g.σ)
  /-- the groups and the recursors are pure readers at `g.σ` -/
  groups : (@blockGroups RState T.I (names a) lvls a.a.nPd a.a.nT
    ((ctors a).map fun c => (c.1, c.2.2))) g.σ = .ok (groups, g.σ)
  recsL : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ)

/-- The members the model builds from the counts and the groups. -/
def membersOf (a : IArgs T RbA) (ns : List Nat) (groups : List (List (CValH × Nat))) : List MemberShape :=
  (((cvTs a).zip ns).zip groups).map fun q => ⟨q.1.1, q.1.1, q.1.2, q.2⟩

structure Psmall (a : IArgs T RbA) (t s : MachineData) (g : G T) (cv : CValH) (sv lvls : Handle)
    (eq : Option Bool) (groups : List (List (CValH × Nat))) (recsL : List RecShape)
    (cw : List (BitVec 64)) : Prop extends TFx T nd a t s g where
  ty0 : (cvTs a)[0]? = some cv
  sort : (hi32 g.hdr 2).toNat = sv
  lvlw : (hi32 g.hdr 3).toNat = lvls
  run : MRun T a g cv sv lvls eq groups recsL
  /-- recursor 0's level parameter list makes `mElim` take the small arm -/
  small : ∀ r, (recs a)[0]? = some r →
    (match r.1.levelParams with
      | [] => none
      | elim :: relps => if relps == cv.levelParams && !cv.levelParams.contains elim then some elim
        else none) = (none : Option Handle)
  csw : g.cs = (csA a ↦₆₄* cw) ∗
    memRegion (csA a + BitVec.ofNat 64 (8 * cw.length)) (24 * a.a.nC - 8 * cw.length)
  stands : ∀ e : Handle,
    Stands T a g.σ.store
      ⟨membersOf T a g.ns groups, recsL, a.a.nPd, e, sv, false, ipOf eq, blockFlagsOf a.a.block⟩
      (hdrFin (g.hdr.set 2 (halves e sv)) (bitsOf false (ipOf eq) (presUpTo a.a.block a.a.nT)))
      g.mw cw g.rw g.rt

structure Pflags (a : IArgs T RbA) (t s : MachineData) (g : G T) (p : BlockShape) (bits : Nat)
    (rt' : BitVec 64) (cw : List (BitVec 64)) : Prop extends TFx T nd a t s g where
  /-- `bits` is the large bit and `isProp` of the answer; the flags bit is added by this block -/
  bits : bits = bitsOf p.large p.isProp false
  /-- the room's top at this cut IS the top the answer hands back (`ib_ctor_groups` was the last to grow it) -/
  rtq : rt' = g.rt
  /-- the model's answer at the state the tail reached -/
  run : (@readBlockF2 RState T.I a.a.nPd a.a.block) a.σ = .ok (.ok p, g.σ)
  elim : (lo32 g.hdr 2).toNat = p.elim
  sortw : (hi32 g.hdr 2).toNat = p.resSort
  /-- the records stand for `p` once `SH_BITS` is written -/
  stands : Stands T a g.σ.store p
    (hdrFin g.hdr (bitsOf p.large p.isProp (presUpTo a.a.block a.a.nT))) g.mw cw g.rw rt'
  csw : g.cs = (csA a ↦₆₄* cw) ∗
    memRegion (csA a + BitVec.ofNat 64 (8 * cw.length)) (24 * a.a.nC - 8 * cw.length)

end Cuts

/-! ## The end state of a tail lemma -/

section Tgt

variable [XHost] (T : TierI)

/-- The end state of a tail lemma: an outcome of the whole contract `readBlockIC T nd`. -/
abbrev Tgt (nd : Nat) (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) :
    MachineState -> Prop :=
  fun st => (readBlockIC T nd).Outcome 0 a R ra t st

end Tgt

section Stack

variable [XHost] {T : TierI} {nd : Nat}

/-- The stack area at a callee's entry of the tail (`rsp - 8`), and the room left above `a.lo` there. -/
theorem stk_area {a : IArgs T RbA} {t s : MachineData} {x : KImg T.V} {φ : Nat} (hfx : Fx T nd a t s x φ) :
    StackArea a.lo (s.regs.rsp.toBitVec - 8#64) ∧
      a.lo.toNat + nd ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by
  obtain ⟨hargs, hacc⟩ := hfx.ent
  have harea : StackArea a.lo t.regs.rsp.toBitVec := hacc.2.2.2
  have hneed : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.1
  have hsp := hfx.sp
  have hlo := a.lo.isLt
  have hr := s.regs.rsp.toBitVec.isLt
  have hmod : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
    rw [hsp]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have h72 : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 72 := by omega
  have h8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, by rw [h8]; omega⟩
  have hb := harea.below (n := 80) (by omega)
  rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by
    rw [hsp]; bv_omega] at hb

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- **The alignment at a callee of the tail**: every call site's `?hal`. The tail's `rsp` is the entry's `- 72`
and the entry is `8` mod `16` (`Fx.al`), so `rsp` is `0` mod `16` at every `callq` of the tail. -/
theorem rsp_al {a : IArgs T RbA} {t s : MachineData} {x : KImg T.V} {φ : Nat} (hfx : Fx T nd a t s x φ) :
    s.regs.rsp.toBitVec.toNat % 16 = 0 := by
  have hal := hfx.al
  have hsp := hfx.sp
  rw [hsp] at hal
  bv_omega

theorem hdrN_setW {a : IArgs T RbA} {hdr : List (BitVec 64)} {nc : Nat}
    (j : Nat) (hj : j = 2 ∨ j = 3) (v : BitVec 32) (h : HdrN a hdr nc) :
    HdrN a (hdr.set j (X86WP.Heap.putW (hdr.getD j 0#64) 4 Width.W32 v)) nc := by
  have e : ∀ i, i ≠ j →
      (hdr.set j (X86WP.Heap.putW (hdr.getD j 0#64) 4 Width.W32 v)).getD i 0#64 = hdr.getD i 0#64 :=
    fun _ hi => X86WP.Heap.getD_set_ne hdr _ _ hi.symm
  exact ⟨by rw [List.length_set]; exact h.len,
    by simp only [lo32, e 0 (by omega)]; exact h.k,
    by simp only [hi32, e 0 (by omega)]; exact h.nc,
    by simp only [lo32, e 1 (by omega)]; exact h.nr,
    by simp only [hi32, e 1 (by omega)]; exact h.np,
    by rw [e 5 (by omega)]; exact h.blk,
    by rw [e 6 (by omega)]; exact h.ms,
    by rw [e 7 (by omega)]; exact h.cs,
    by rw [e 8 (by omega)]; exact h.rs,
    by rw [e 4 (by omega)]; exact h.lps⟩

theorem hi32_setW (hdr : List (BitVec 64)) (j : Nat) (v : BitVec 32) (hj : j < hdr.length) :
    hi32 (hdr.set j (X86WP.Heap.putW (hdr.getD j 0#64) 4 Width.W32 v)) j = v := by
  have e : (hdr.set j (X86WP.Heap.putW (hdr.getD j 0#64) 4 Width.W32 v)).getD j 0#64
      = X86WP.Heap.putW (hdr.getD j 0#64) 4 Width.W32 v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hj]
    rfl
  simp only [hi32, e]
  exact ConLecheX86.Prove.Walk.hi_putW4 _ _

theorem fx_entry {a : IArgs T RbA} {t s : MachineData} {x : KImg T.V} {φ : Nat}
    (h : Fx T nd a t s x φ) : Fx T nd a t s a.x a.φ :=
  { h with rep := h.ent.1.2.2.2.1, geo := igeom_refl T _, kacc := h.ent.2.1, φle := Nat.le_refl _,
           φle_pk := fun _ _ _ => rfl }

/-- **`TFx`'s three split facts, from `BlockAt` alone.** Nobody has to carry them: `RbCut.split_some` gives `blockSplit block = some (parts block)` from a decoded BLOCK
entry, and `cvTs`/`ctors`/`recs` ARE `(parts a.a.block).1/.2.1/.2.2`; the two
lengths are `RbCut.parts_len` with the header word. `hblk` comes out of `Fx.ent.1`. -/
theorem split_facts {a : IArgs T RbA}
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block) :
    blockSplit a.a.block = some (cvTs a, ctors a, recs a) ∧
      (cvTs a).length = a.a.nT ∧ (recs a).length = a.a.nR :=
  ⟨RbCut.split_some hblk, (RbCut.parts_len hblk).1, (RbCut.parts_len hblk).2.2⟩

theorem rs_out {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block)
    (hwf : (@IndCtx.store RState T.I a.σ).WF) (hwf' : (@IndCtx.store RState T.I g.σ).WF)
    (hty : ∀ r ∈ recs a, ((@IndCtx.store RState T.I a.σ).viewE? r.1.type).isSome)
    {recsL : List RecShape} {σ' : RState}
    (hm : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, σ'))
    {p : BlockShape} (hp : p.recs = recsL) :
    RsTgt p g.rw ∧ RsFields a.a.b p g.rw :=
  let h := RbCut.rsFields_of_upTo_ext hblk hfx.ent.1.2.2.1.1.2.2.2.2.2.1 hfx.ent.1.2.2.1.1.2.2.2.2.2.2.2.rhs hfx.rs
    hwf hwf' (by rw [T.store_eq, T.store_eq]; exact hfx.ext) hty hm hp
  ⟨h.2, h.1⟩

/-- **The stack at a callee of the tail**: every call site's `?hstk`, for a callee whose reservation is at most
the tail's own `nd`. -/
theorem stk_at {a : IArgs T RbA} {t s : MachineData} {x : KImg T.V} {φ : Nat} (hfx : Fx T nd a t s x φ) {d : Nat} (hd : d ≤ nd) :
    StackAt d (s.regs.rsp.toBitVec - 8#64) :=
  (stk_area hfx).1.guard (by have := (stk_area hfx).2; omega)

end Stack

end ConLecheX86.F2.Prove.F11.Blk.RbTail
