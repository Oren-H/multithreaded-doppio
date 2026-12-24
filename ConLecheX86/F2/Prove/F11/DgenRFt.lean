import ConLecheX86.F2.Prove.F11.DgenCuts
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.DgenInst
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.RFt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen ConLecheX86.Prove.F11.Dgen.RFt

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code)

variable (T : TierI)

/-- The formers' types (`let formerTys := formers.map (.type)`). -/
def fts (a : IArgs T GA) : List Handle := a.a.p.formers.map (·.type)

/-- The address of formerTys's cell `i` (slot 4 = formerTys). -/
def ftAt (g : G T) (i : Nat) : BitVec 64 := g.w.getD 4 0#64 + BitVec.ofNat 64 (4 * i)

/-- The ghost after one round. -/
def gR (g : G T) : G T := { g with j := g.j + 1 }

/-- The ghost at `mc` (j = 0) after the two calls: MS' at `A` (slot 5), CTORS at `C` (slot 6). -/
def gMc (g : G T) (ms2 : List TargetMajor) (ctors : List (List ClassCtor)) (σ : RState) (x : KImg T.V)
    (φ : Nat) (rt A C : BitVec 64) : G T :=
  { g with σ := σ, x := x, φ := φ, rt := rt, j := 0, w := (g.w.set 5 A).set 6 C, ms2 := ms2, ctors := ctors }

section
variable {T} {g : G T} {ms2 : List TargetMajor} {ctors : List (List ClassCtor)} {σ : RState} {x : KImg T.V}
  {φ : Nat} {rt A C : BitVec 64}
@[simp] theorem gMc_w : (gMc T g ms2 ctors σ x φ rt A C).w = (g.w.set 5 A).set 6 C := rfl
@[simp] theorem gMc_x : (gMc T g ms2 ctors σ x φ rt A C).x = x := rfl
@[simp] theorem gMc_φ : (gMc T g ms2 ctors σ x φ rt A C).φ = φ := rfl
@[simp] theorem gMc_rt : (gMc T g ms2 ctors σ x φ rt A C).rt = rt := rfl
end

/-- A memory-level entailment: every memory of `A ∗ F` is one of `B ∗ F`, for every frame (weaker than `⊢`: it
admits the weakening of owned cells to read-only ones, `X86WP.Heap.Lend.sat_toRO`, and the sharing of read-only
cells, `exactly_dup`). -/
def SatImp (A B : SepProp) : Prop := ∀ (m : DataMem) (F : SepProp), m ⊨ A ∗ F → m ⊨ B ∗ F

theorem SatImp.of_entails {A B : SepProp} (h : A ⊢ B) : SatImp A B :=
  fun _ _ hm => Satisfies.mono (sepConj_mono_left h) hm

variable [XHost]

structure Laws (P : Ph T) (a : IArgs T GA) {αN αC : Type} (sN : ISig αN (List TargetMajor))
    (mN : αN → EnvV → RM (List TargetMajor)) (sC : ISig αC (List (List ClassCtor)))
    (mC : αC → EnvV → RM (List (List ClassCtor))) (ζN ζC : Type) (xaC : IArgs T αC → Prop) where
  /-- [46] `movl 4(%r12)`: the SHAPE's member array (`SH_MEMBERS` = `membA`), read-only, in `xcells`. -/
  mw : List (BitVec 64)
  X0 : SepProp
  xc_mw : P.sig.xcells a.a = (a.a.membA ↦₆₄ᵣ* mw) ∗ X0
  mw_rd : RdOK a.a.membA (8 * mw.length)
  mw_ty : MsTypes a.a.p mw
  /-- [47] `movl %eax, 0(%rcx)`: formerTys's cell `j` is a hole of `made .ft` (writable), and filling it with the
  `j`-th former type gives `made .ft` after the round. -/
  ft_hole : ∀ g : G T, g.j < kM T a → EntOK T P a → ∃ Y : SepProp,
    (P.made .ft a g ⊢ ⌜WrOK (ftAt T g g.j) 4⌝ ∗ (memRegion (ftAt T g g.j) 4 ∗ Y)) ∧
    ∀ v : BitVec 32, v.toNat = (fts T a).getD g.j 0 → ((ftAt T g g.j ↦₃₂ v) ∗ Y) ⊢ P.made .ft a (gR T g)
  /-- [63], [67], [68]: RD's fields `RD_NSLOTS` (0), `RD_NCLS` (4), `RD_SLOTS` (8), read-only in `xcells`. -/
  X1 : SepProp
  xc_rd : P.sig.xcells a.a = (((a.a.rdA ↦₃₂ᵣ BitVec.ofNat 32 (nSlots T a)) ∗
      ((a.a.rdA + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 (nCls T a)) ∗ ((a.a.rdA + 8#64) ↦₆₄ᵣ a.a.slotsA)) ∗ X1)
  rd_rd : RdOK a.a.rdA 16
  nslots_lt : nSlots T a < 2 ^ 32
  ncls_lt : nCls T a < 2 ^ 32
  /-- [57], [64]: the return cell of a call at `rsp0 - 128` and the callee's stack below it. -/
  needN : 128 + sN.need ≤ P.sig.need
  needC : 128 + sC.need ≤ P.sig.need
  /-- [57] `ib_classes_nfs`: the callee's ghost for formerTys at `f`; its model is `classesNfs` at the formers'
  types; it keeps the view; its registers (`rdi` p, `rsi` formerTys, `rdx` tbl, `rcx` ntbl, `r8` RD); its access
  facts. -/
  xN : BitVec 64 → αN
  mN_eq : ∀ f, mN (xN f) a.fe = @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.tbl a.a.ms
  viewN : ∀ f v, sN.view (xN f) a.fe v = a.fe
  regsN : ∀ (g : G T) (t : MachineData), g.j = kM T a → EntOK T P a → a.σ.store.Ext g.σ.store →
    t.regs.rdi.toBitVec = a.a.pa → t.regs.rsi.toBitVec = g.w.getD 4 0#64 → t.regs.rdx.toBitVec = a.a.tblA →
    t.regs.rcx.toBitVec = a.a.ntbl → t.regs.r8.toBitVec = a.a.rdA → sN.regs g.σ (xN (g.w.getD 4 0#64)) t
  xaccN : ∀ g : G T, g.j = kM T a → EntOK T P a → sN.xacc (xN (g.w.getD 4 0#64))
  /-- The callees' records made hold no read-only cell (`wpS_callI_lend`'s `hout`: the caller keeps them). -/
  noRO_N : ∀ x v s rt rt', SepProp.NoRO (sN.out x v s rt rt')
  noRO_C : ∀ x v s rt rt', SepProp.NoRO (sC.out x v s rt rt')
  /-- The memory at [57], for the call with lending: the cut's `xcells ∗ made`
  (formerTys complete) hold, at some `z`, an owned part `ON` (formerTys: lent read-only as `LN`), a read-only part
  `RN` (the caller keeps a copy) and the rest `ZN`; `LN ∗ RN` are the callee's argument records. -/
  ON : G T → ζN → SepProp
  LN : G T → ζN → SepProp
  RN : G T → ζN → SepProp
  ZN : G T → ζN → SepProp
  inN : ∀ g : G T, g.j = kM T a → EntOK T P a →
    SatImp (P.sig.xcells a.a ∗ P.made .ft a g) (∃∗ z, (ON g z ∗ RN g z) ∗ ZN g z)
  lendN : ∀ (g : G T) (z : ζN), g.j = kM T a → EntOK T P a → Lends (ON g z) (LN g z)
  roN : ∀ (g : G T) (z : ζN), g.j = kM T a → EntOK T P a → ROPlain (RN g z)
  viewInN : ∀ (g : G T) (z : ζN), g.j = kM T a → EntOK T P a →
    LN g z ∗ RN g z ⊢ sN.xcells (xN (g.w.getD 4 0#64))
  /-- After [57]: the owned part back (owned), the read-only part, what the callee made (`sN.out`, the room
  `[g.rt, rt1)`) and the rest give `xcells` beside `MN`. -/
  MN : G T → List TargetMajor → MachineData → BitVec 64 → SepProp
  outN : ∀ (g : G T) (z : ζN) (v : List TargetMajor) (σ1 : RState) (s1 : MachineData) (rt1 : BitVec 64),
    g.j = kM T a → EntOK T P a →
    @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
    g.w.length = 11 → a.rt.toNat ≤ g.rt.toNat → g.rt.toNat ≤ rt1.toNat → IbRoomOK a.rb g.rt a.rl →
    IbRoomOK a.rb rt1 a.rl →
    SatImp ((ON g z ∗ RN g z) ∗ sN.out (xN (g.w.getD 4 0#64)) v s1 g.rt rt1 ∗ ZN g z)
      (P.sig.xcells a.a ∗ MN g v s1 rt1)
  /-- [64] `ib_classes_ctors`: the callee's ghost for formerTys at `f` and MS' `v` at `A`; its model is
  `classesCtors .. rd v 0 v`; it keeps the view; its registers (`rdi` p, `rsi` formerTys, `rdx` RD, `rcx` MS',
  `r8` nCls); its access facts. -/
  xC : BitVec 64 → List TargetMajor → BitVec 64 → αC
  mC_eq : ∀ f v A, mC (xC f v A) a.fe = @classesCtorsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.rd v 0 v
  viewC : ∀ f v A u, sC.view (xC f v A) a.fe u = a.fe
  regsC : ∀ (g : G T) (v : List TargetMajor) (σ1 : RState) (t : MachineData) (A : BitVec 64), g.j = kM T a →
    EntOK T P a → a.σ.store.Ext g.σ.store → g.σ.store.Ext σ1.store →
    @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
    t.regs.rdi.toBitVec = a.a.pa → t.regs.rsi.toBitVec = g.w.getD 4 0#64 → t.regs.rdx.toBitVec = a.a.rdA →
    t.regs.rcx.toBitVec = A → t.regs.r8.toBitVec.toNat = nCls T a → sC.regs σ1 (xC (g.w.getD 4 0#64) v A) t
  xaccC : ∀ (g : G T) (v : List TargetMajor) (A : BitVec 64), g.j = kM T a → EntOK T P a →
    sC.xacc (xC (g.w.getD 4 0#64) v A)
  xargsC : ∀ (g : G T) (v : List TargetMajor) (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (rt1 A : BitVec 64),
    g.j = kM T a → EntOK T P a →
    @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
    KRep T.V a.fe x1 σ1 → IGeom T a.x x1 → g.x.env = a.x.env → x1.env = g.x.env →
    xaC ⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl, xC (g.w.getD 4 0#64) v A⟩
  /-- The memory at [64], for the call with lending: `xcells ∗ MN` hold, at some `z`, an owned part `OC` (formerTys
  and MS' at `A`, the answer `rax` of [57]: lent read-only as `LC`), a read-only part `RC` and the rest `ZC`;
  `LC ∗ RC` are the callee's argument records. -/
  OC : G T → List TargetMajor → BitVec 64 → BitVec 64 → ζC → SepProp
  LC : G T → List TargetMajor → BitVec 64 → BitVec 64 → ζC → SepProp
  RC : G T → List TargetMajor → BitVec 64 → BitVec 64 → ζC → SepProp
  ZC : G T → List TargetMajor → BitVec 64 → BitVec 64 → ζC → SepProp
  inC : ∀ (g : G T) (v : List TargetMajor) (σ1 : RState) (s1 : MachineData) (rt1 : BitVec 64), g.j = kM T a →
    EntOK T P a → @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
    SatImp (P.sig.xcells a.a ∗ MN g v s1 rt1)
      (∃∗ z, (OC g v s1.regs.rax.toBitVec rt1 z ∗ RC g v s1.regs.rax.toBitVec rt1 z) ∗
        ZC g v s1.regs.rax.toBitVec rt1 z)
  lendC : ∀ (g : G T) (v : List TargetMajor) (σ1 : RState) (A rt1 : BitVec 64) (z : ζC), g.j = kM T a →
    EntOK T P a → @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
    Lends (OC g v A rt1 z) (LC g v A rt1 z)
  roC : ∀ (g : G T) (v : List TargetMajor) (σ1 : RState) (A rt1 : BitVec 64) (z : ζC), g.j = kM T a →
    EntOK T P a → @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
    ROPlain (RC g v A rt1 z)
  viewInC : ∀ (g : G T) (v : List TargetMajor) (σ1 : RState) (A rt1 : BitVec 64) (z : ζC), g.j = kM T a →
    EntOK T P a → @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
    LC g v A rt1 z ∗ RC g v A rt1 z ⊢ sC.xcells (xC (g.w.getD 4 0#64) v A)
  /-- After [64]: the owned part back (owned), the read-only part, what the callee made (`sC.out`, the room
  `[rt1, rt2)`) and the rest give `xcells` beside `made .mc` at the ghost of `mc` (slot 5 = MS', slot 6 = CTORS). -/
  outC : ∀ (g : G T) (v : List TargetMajor) (σ1 : RState) (rt1 : BitVec 64) (u : List (List ClassCtor))
    (σ2 : RState) (s2 : MachineData) (rt2 : BitVec 64) (x2 : KImg T.V) (φ2 : Nat) (A C : BitVec 64) (z : ζC),
    g.j = kM T a → EntOK T P a →
    @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
    @classesCtorsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.rd v 0 v σ1 = .ok (u, σ2) →
    C = s2.regs.rax.toBitVec →
    g.w.length = 11 → a.rt.toNat ≤ g.rt.toNat → g.rt.toNat ≤ rt1.toNat → rt1.toNat ≤ rt2.toNat →
    IbRoomOK a.rb rt1 a.rl → IbRoomOK a.rb rt2 a.rl →
    SatImp ((OC g v A rt1 z ∗ RC g v A rt1 z) ∗ sC.out (xC (g.w.getD 4 0#64) v A) u s2 rt1 rt2 ∗ ZC g v A rt1 z)
      (P.sig.xcells a.a ∗ P.made .mc a (gMc T g v u σ2 x2 φ2 rt2 A C))
  /-- `CcGhost` at `mc` (the cut's facts on the classes and their constructors): the parameters and the classes live
  at the entry (`genSig`'s `GenLive`); the constructor counts' sum within 64 bits; every constructor
  `ib_classes_ctors` makes live at its end state. -/
  live : EntOK T P a → (∀ h ∈ a.a.params, LiveE a.σ.store h) ∧ ∀ M ∈ a.a.ms, G4.P2.TmLiveD a.σ.store M
  ctors_fit : EntOK T P a → (a.a.ms.map (·.ctors.length)).sum < 2 ^ 64
  /-- **What the callee's own answer says about the constructors it made**: the signature `sC` is a variable here, so
  the region cannot read `ib_classes_ctors`' `res` itself; this field turns it into the declared types' liveness.
  At `sC := G4T.ClassesCtors.ccSig nC` the `res` IS that statement, so the instance is
  `fun _ _ _ h => h`. -/
  resLive : ∀ (u : List (List ClassCtor)) (σ' : RState) (s : MachineData), sC.res u σ' s →
    ∀ xs ∈ u, ∀ y ∈ xs, LiveE σ'.store y.tyD
  ctors_live : ∀ (σ0 σ1 σ2 : RState) (x0 : KImg T.V) (v : List TargetMajor) (u : List (List ClassCtor)),
    EntOK T P a → a.σ.store.Ext σ0.store → KRep T.V a.fe x0 σ0 →
    @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.tbl a.a.ms σ0 = .ok (v, σ1) →
    @classesCtorsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.rd v 0 v σ1 = .ok (u, σ2) →
    a.σ.store.Ext σ2.store → (∀ xs ∈ u, ∀ y ∈ xs, LiveE σ2.store y.tyD) →
    ∀ xs ∈ u, ∀ y ∈ xs, G4.P2.CctLive σ2.store y

omit [XHost] in
/-- `classesNfs` keeps every class but its `nfs`. -/
theorem nfs_shape {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} : ∀ (ms : List TargetMajor) (σ σ' : RState) (v : List TargetMajor),
    @classesNfsF2 RState T.I mode fe p fts tbl ms σ = .ok (v, σ') →
    v.length = ms.length ∧ v.map (·.ctors.length) = ms.map (·.ctors.length) ∧
      ∀ M' ∈ v, ∃ M ∈ ms, M'.ind = M.ind ∧ M'.lvls = M.lvls ∧ M'.ds = M.ds
  | [], σ, σ', v, h => by
    simp only [classesNfsF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    simp
  | m :: ms, σ, σ', v, h => by
    simp only [classesNfsF2] at h
    obtain ⟨esF2, s1, -, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨rest, s2, h3, h4⟩ := ConLecheX86.Link.RM.bind_ok.mp h2
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h4
    obtain ⟨i1, i2, i3⟩ := nfs_shape ms s1 _ rest h3
    refine ⟨by simp [i1], by simp [i2], ?_⟩
    intro M' hM'
    rcases List.mem_cons.mp hM' with rfl | hM'
    · exact ⟨m, List.mem_cons_self, rfl, rfl, rfl⟩
    · obtain ⟨M, hM, e⟩ := i3 M' hM'
      exact ⟨M, List.mem_cons_of_mem _ hM, e⟩

omit [XHost] in
theorem ctorsOf_len {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle} {rd : ClassRead}
    {ms : List TargetMajor} {c : Nat} : ∀ (cs : List (CValH × Nat)) (σ σ' : RState) (xs : List ClassCtor),
    @classCtorsOfF2 RState T.I mode fe p fts rd ms c cs σ = .ok (xs, σ') → xs.length = cs.length
  | [], σ, σ', xs, h => by
    simp only [classCtorsOfF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    rfl
  | cvF2 :: cs, σ, σ', xs, h => by
    simp only [classCtorsOfF2] at h
    obtain ⟨x, s1, -, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨rest, s2, h3, h4⟩ := ConLecheX86.Link.RM.bind_ok.mp h2
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h4
    simp [ctorsOf_len cs s1 _ rest h3]

omit [XHost] in
/-- `classesCtors` makes one list per class, as long as the class's constructors. -/
theorem ctors_shape {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {rd : ClassRead} {ms : List TargetMajor} : ∀ (l : List TargetMajor) (c : Nat) (σ σ' : RState)
    (u : List (List ClassCtor)), @classesCtorsF2 RState T.I mode fe p fts rd ms c l σ = .ok (u, σ') →
    u.map List.length = l.map (·.ctors.length)
  | [], c, σ, σ', u, h => by
    simp only [classesCtorsF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    rfl
  | m :: l, c, σ, σ', u, h => by
    simp only [classesCtorsF2] at h
    obtain ⟨xs, s1, h1, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨rest, s2, h3, h4⟩ := ConLecheX86.Link.RM.bind_ok.mp h2
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h4
    simp [ctorsOf_len T _ _ _ _ h1, ctors_shape l (c + 1) s1 _ rest h3]

omit [XHost] in
theorem tmLiveD_of {st : Store} {M M' : TargetMajor} (h : G4.P2.TmLiveD st M) (e1 : M'.ind = M.ind)
    (e2 : M'.lvls = M.lvls) (e3 : M'.ds = M.ds) : G4.P2.TmLiveD st M' := by
  unfold G4.P2.TmLiveD G4.P1.TmLive at *
  rw [e1, e2, e3]; exact h

/-- `Mem` of the cuts with its `xcells` and `made` parts given. -/
def MemX (a : IArgs T GA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) (X M : SepProp) : SepProp :=
  ((s.regs.rsp.toBitVec + 120#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄* g.w) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ X ∗
    M ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

omit [XHost] in
theorem Mem_eq (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) (k : K) (s : MachineData)
    (g : G T) : Mem T P a R ra t k s g = MemX T a R ra t s g (P.sig.xcells a.a) (P.made k a g) := rfl

omit [XHost] in
theorem MemX_mono {a : IArgs T GA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T} {X X' M M' : SepProp}
    (hX : X ⊢ X') (hM : M ⊢ M') : MemX T a R ra t s g X M ⊢ MemX T a R ra t s g X' M' :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono hX (sepConj_mono_left hM))))))))))

omit [XHost] in
theorem sat_pure_left {φ : Prop} {Q : SepProp} {m : DataMem} (h : m ⊨ ⌜φ⌝ ∗ Q) : φ ∧ m ⊨ Q := by
  rw [pure_sepConj] at h
  obtain ⟨hh, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, hh, h2, h3⟩

omit [XHost] in
theorem MemX_eq {a : IArgs T GA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T} {X M : SepProp} :
    MemX T a R ra t s g X M = (X ∗ M) ∗ (((s.regs.rsp.toBitVec + 120#64) ↦₆₄ ra.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄* g.w) ∗
      KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
      memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R) := by
  simp only [MemX]; ac_rfl

omit [XHost] in
/-- A list of 11 words, written out. -/
theorem list11 (l : List (BitVec 64)) (h : l.length = 11) :
    l = [l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64, l.getD 4 0#64, l.getD 5 0#64, l.getD 6 0#64,
      l.getD 7 0#64, l.getD 8 0#64, l.getD 9 0#64, l.getD 10 0#64] := by
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ |
    ⟨w10, _ | ⟨w11, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢

omit [XHost] in
/-- The 11 slot words with slots 5 and 6 set, written out. -/
theorem set56 (l : List (BitVec 64)) (h : l.length = 11) (A C : BitVec 64) :
    (l.set 5 A).set 6 C = [l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64, l.getD 4 0#64, A, C,
      l.getD 7 0#64, l.getD 8 0#64, l.getD 9 0#64, l.getD 10 0#64] := by
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ |
    ⟨w10, _ | ⟨w11, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢

omit [XHost] in
theorem any_absorb' {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- A memory-level entailment applied inside a `wpS` (the factor `A` found by `xent`). -/
theorem wpS_satImp {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M A B F : SepProp} (hAB : SatImp A B) (hM : M ⊢ A ∗ F) (h : wpS p Q E s (SepProp.Satisfies (B ∗ F))) :
    wpS p Q E s (SepProp.Satisfies M) :=
  wpS_conseq (fun m hm => hAB m F (Satisfies.mono hM hm)) h

/-- A memory-level entailment onto an existential, applied inside a `wpS`: one goal per witness. -/
theorem wpS_satImpE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M A F : SepProp} {B : α → SepProp} (hAB : SatImp A (∃∗ z, B z)) (hM : M ⊢ A ∗ F)
    (h : ∀ z, wpS p Q E s (SepProp.Satisfies (B z ∗ F))) : wpS p Q E s (SepProp.Satisfies M) := by
  refine wpS_conseq (M' := SepProp.Satisfies (∃∗ z, B z ∗ F)) (fun m hm => ?_) ?_
  · have := hAB m F (Satisfies.mono hM hm)
    rwa [sepExists_sepConj] at this
  · intro m ⟨hh, ⟨z, hz⟩, hk⟩
    exact h z m ⟨hh, hz, hk⟩

theorem r_ft {k : Nat} (hk : XInfixAt code k) (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) {αN αC : Type} {sN : ISig αN (List TargetMajor)}
    {mN : αN → EnvV → RM (List TargetMajor)} {sC : ISig αC (List (List ClassCtor))}
    {mC : αC → EnvV → RM (List (List ClassCtor))} {ζN ζC : Type} {xaC : IArgs T αC → Prop}
    {xpC : IArgs T αC → List (List ClassCtor) → MachineData → KImg T.V → Prop}
    (hnfsE : (ibEC T sN mN (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)).Meets 0
      (Kraken.Labels.label! "ib_classes_nfs"))
    (hctors : (ibEC T sC mC xaC xpC).Meets 0 (Kraken.Labels.label! "ib_classes_ctors"))
    (L : Laws T P a sN mN sC mC ζN ζC xaC) :
    (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.ft g) := by
  xenter hk
  obtain ⟨⟨htsp, hbx, hbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2, hw3,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hj, h12, hcx, h13⟩, hprog⟩ := hpre
  have hent : EntOK T P a := ⟨s0, hargs, hacc⟩
  xrun hk
  case h.hf =>
    rename_i af hnz
    have hlt : g.j < kM T a := by
      have hne : s.regs.r13.toBitVec ≠ 0#64 := by simpa using hnz
      have h0 : s.regs.r13.toBitVec.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
      lia
    obtain ⟨Y, hhole, hfill⟩ := L.ft_hole g hlt hent
    have hml : L.mw.length = 5 * kM T a := L.mw_ty.1
    have h5 : 5 * g.j < L.mw.length := by lia
    have hxc : P.sig.xcells a.a = ((a.a.membA ↦₆₄ᵣ* L.mw.take (5 * g.j)) ∗
        (s.regs.r12.toBitVec ↦₆₄ᵣ* (L.mw[5 * g.j] :: L.mw.drop (5 * g.j + 1)))) ∗ L.X0 := by
      rw [L.xc_mw, wordsRO_split _ L.mw (5 * g.j), List.length_take, Nat.min_eq_left (by lia),
        show 8 * (5 * g.j) = 40 * g.j by lia, ← List.drop_eq_getElem_cons h5, h12]
    have hwr : WrOK (ftAt T g g.j) 4 := by
      rw [Mem_eq] at hmem
      have := Satisfies.mono (MemX_mono T (Entails.refl _) hhole) hmem
      simp only [MemX, sepConj_assoc, sepConj_pure_left_comm] at this
      exact (sat_pure_left this).1
    have hrd : RdOK s.regs.r12.toBitVec 8 := by
      have := L.mw_rd.sub (8 * (5 * g.j)) 8 (by lia)
      rwa [show 8 * (5 * g.j) = 40 * g.j by lia, ← h12] at this
    rw [show ftAt T g g.j = s.regs.rcx.toBitVec from hcx.symm] at hwr hhole hfill
    refine wpS_conseq (M' := SepProp.Satisfies (MemX T a R ra t s g
      (((a.a.membA ↦₆₄ᵣ* L.mw.take (5 * g.j)) ∗
        (s.regs.r12.toBitVec ↦₆₄ᵣ* (L.mw[5 * g.j] :: L.mw.drop (5 * g.j + 1)))) ∗ L.X0)
      (memRegion s.regs.rcx.toBitVec 4 ∗ Y))) (fun m' hm' => ?_) ?_
    · rw [Mem_eq, hxc] at hm'
      exact Satisfies.mono (MemX_mono T (Entails.refl _) (entails_trans hhole (pure_elim fun _ => Entails.refl _))) hm'
    simp only [MemX, pointsToWords64RO_cons]
    xrun hk
    have hv : (BitVec.setWidth 32 (L.mw[5 * g.j] >>> 32)).toNat = (fts T a).getD g.j 0 := by
      have hgj : g.j < a.a.p.members.length := hlt
      have := L.mw_ty.2 g.j hgj
      simp only [msType, hi32] at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h5, Option.getD_some] at this
      rw [this, fts, BlockShape.formers, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hgj]
      rfl
    xcut (.ft (gR T g))
    · refine ⟨⟨htsp, hbx, hbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2, hw3,
        hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨?_, ?_, ?_, ?_⟩, Prog.ft_step T a g (gR T g) rfl hprog⟩
      · show g.j + 1 ≤ kM T a
        lia
      · show s.regs.r12.toBitVec + 40#64 = a.a.membA + BitVec.ofNat 64 (40 * (g.j + 1))
        rw [h12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · show s.regs.rcx.toBitVec + 4#64 = (gR T g).w.getD 4 0#64 + BitVec.ofNat 64 (4 * (g.j + 1))
        rw [hcx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · show (s.regs.r13.toBitVec - 1#64).toNat = kM T a - (g.j + 1)
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
        have := s.regs.r13.toBitVec.isLt
        lia
    · rw [Mem_eq, hxc]
      refine Satisfies.mono (MemX_mono T (Entails.refl _) (hfill _ hv)) ?_
      simp only [MemX, gR, pointsToWords64RO_cons]
      xsep hm
    · show rank K.ft * B + (kM T a - (g.j + 1)) < rank K.ft * B + (kM T a - g.j)
      lia
  case ht.h =>
    rename_i af hz
    have hz' : s.regs.r13.toBitVec = 0#64 := by assumption
    have hjk : g.j = kM T a := by
      have : s.regs.r13.toBitVec.toNat = 0 := by rw [hz']; rfl
      lia
    obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
    obtain ⟨-, hra, -, harea⟩ := id hacc
    rw [hs0] at hneed harea
    rw [Mem_eq, MemX_eq]
    refine wpS_satImpE (L.inN g hjk hent) (Entails.refl _) (fun z => ?_)
    rw [← MemX_eq]
    have hslots : (s.regs.rsp.toBitVec ↦₆₄* g.w) = (s.regs.rsp.toBitVec ↦₆₄* [g.w.getD 0 0#64, g.w.getD 1 0#64,
        g.w.getD 2 0#64, g.w.getD 3 0#64, g.w.getD 4 0#64, g.w.getD 5 0#64, g.w.getD 6 0#64, g.w.getD 7 0#64,
        g.w.getD 8 0#64, g.w.getD 9 0#64, g.w.getD 10 0#64]) := congrArg _ (list11 g.w hwl)
    simp only [MemX]
    rw [hslots]
    simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
    have hneedP : a.lo.toNat + P.sig.need ≤ t.regs.rsp.toBitVec.toNat := hneed
    have hs120 : s.regs.rsp.toBitVec.toNat + 120 = t.regs.rsp.toBitVec.toNat := by
      have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
        rw [htsp, BitVec.toNat_add]; rfl
      have := s.regs.rsp.toBitVec.isLt
      have := L.needN
      lia
    have hts : t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec := by
      rw [htsp]; exact BitVec.add_sub_cancel _ _
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 120) (by have := L.needN; lia)
    rw [hts] at hsr hsw
    xrun hk
    have harea1 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 128) (by have := L.needN; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    refine wpS_callIE_lend T (F := ?F1) L.noRO_N (by xtgt) hnfsE
        (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl, L.xN (g.w.getD 4 0#64)⟩ : IArgs T αN)
        (L.ON g z) (L.LN g z) (L.RN g z)
        ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea
        ?hal ?hdf ?hret ?hend
    case hxargs => trivial
    case hl => exact L.lendN g z hjk hent
    case hx => exact L.viewInN g z hjk hent
    case hdup => exact Lend.dup (L.roN g z hjk hent)
    case hmem =>
      delta IAt
      dsimp only
      xent
    case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
    case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
    case hregs =>
      refine L.regsN g _ hjk hent hext ?_ ?_ ?_ ?_ ?_
      all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
      all_goals first | rfl | exact hbx | exact hw2 | exact hw3 | exact hbp
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed =>
      show a.lo.toNat + sN.need + 8 ≤ s.regs.rsp.toBitVec.toNat
      have := L.needN; lia
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono hrt hroom.le2
    case hxacc => exact L.xaccN g hjk hent
    case harea => exact harea1
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · repeat (replace hm' := any_absorb' hm')
        exact hm'
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
      have hnk : x1.env = g.x.env := hx1
      have hfk : g.x.env = a.x.env := hprog.2
      have hN : @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) := by
        rw [← L.mN_eq (g.w.getD 4 0#64)]; exact hM1
      have hrep1' : KRep T.V a.fe x1 σ1 := by
        have := hrep1; dsimp only at this; rwa [L.viewN] at this
      refine wpS_satImp (L.outN g z v σ1 _ rt1 hjk hent hN hwl hrt hrt1 hroom hroom1)
        (by delta IAt; dsimp only; xent) ?_
      rw [L.xc_rd, ← hbp]
      have hrd2 : RdOK s.regs.rbp.toBitVec 16 := hbp ▸ L.rd_rd
      xrun hk
      have hCin : ∀ s1' : MachineData, SatImp ((((s.regs.rbp.toBitVec ↦₃₂ᵣ BitVec.ofNat 32 (nSlots T a)) ∗
          ((s.regs.rbp.toBitVec + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 (nCls T a)) ∗
          ((s.regs.rbp.toBitVec + 8#64) ↦₆₄ᵣ a.a.slotsA)) ∗ L.X1) ∗ L.MN g v s1' rt1)
          (∃∗ z, (L.OC g v s1'.regs.rax.toBitVec rt1 z ∗ L.RC g v s1'.regs.rax.toBitVec rt1 z) ∗
            L.ZC g v s1'.regs.rax.toBitVec rt1 z) := by
        intro s1'
        have := L.inC g v σ1 s1' rt1 hjk hent hN
        rwa [L.xc_rd, ← hbp] at this
      refine wpS_satImpE (hCin _) (by xent) (fun z2 => ?_)
      have hext1' : a.σ.store.Ext σ1.store := Store.Ext.trans hext hext1
      have hext1'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
      refine wpS_callIE_lend T (F := ?F2) L.noRO_C (by xtgt) hctors
          (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
          L.xC (g.w.getD 4 0#64) v s1.regs.rax.toBitVec⟩ : IArgs T αC)
          (L.OC g v s1.regs.rax.toBitVec rt1 z2) (L.LC g v s1.regs.rax.toBitVec rt1 z2)
          (L.RC g v s1.regs.rax.toBitVec rt1 z2)
          ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea
          ?hal ?hdf ?hret ?hend
      case hxargs =>
        exact L.xargsC g v σ1 x1 φ1 rt1 s1.regs.rax.toBitVec hjk hent hN hrep1' (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1)
          hfk hnk
      case hl => exact L.lendC g v σ1 _ rt1 z2 hjk hent hN
      case hx => exact L.viewInC g v σ1 _ rt1 z2 hjk hent hN
      case hdup => exact Lend.dup (L.roC g v σ1 _ rt1 z2 hjk hent hN)
      case hmem =>
        delta IAt
        dsimp only
        xent
      case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
      case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
      case hregs =>
        refine L.regsC g v σ1 _ _ hjk hent hext hext1 hN ?_ ?_ ?_ ?_ ?_
        all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
        all_goals first | rfl | exact hbx | exact hbp | skip
        have := L.ncls_lt
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia),
          Nat.mod_eq_of_lt (by lia)]
      case hrep => exact hrep1'
      case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case hlo => exact hlim
      case hneed =>
        show a.lo.toNat + sC.need + 8 ≤ s.regs.rsp.toBitVec.toNat
        have := L.needC; lia
      case hroom => exact hroom1
      case hacc => exact hka1
      case hracc => exact hra.mono (Nat.le_trans hrt hrt1) hroom1.le2
      case hxacc => exact L.xaccC g v s1.regs.rax.toBitVec hjk hent
      case harea => exact harea1
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · repeat (replace hm' := any_absorb' hm')
          exact hm'
      case hret =>
        intro s2 u σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 _
        have hC2 : @classesCtorsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.rd v 0 v σ1 = .ok (u, σ2) := by
          rw [← L.mC_eq (g.w.getD 4 0#64) v s1.regs.rax.toBitVec]; exact hM2
        have hrep2' : KRep T.V a.fe x2 σ2 := by
          have := hrep2; dsimp only at this; rwa [L.viewC] at this
        refine wpS_satImp (L.outC g v σ1 rt1 u σ2 _ rt2 x2 φ2 s1.regs.rax.toBitVec s2.regs.rax.toBitVec z2 hjk hent
          hN hC2 ?eqC1 hwl hrt hrt1 hrt2 hroom1 hroom2) (by delta IAt; dsimp only; xent) ?_
        case eqC1 => rfl
        rw [L.xc_rd, ← hbp]
        xrun hk
        have hw' := set56 g.w hwl s1.regs.rax.toBitVec s2.regs.rax.toBitVec
        xcut (.mc (gMc T g v u σ2 x2 φ2 rt2 s1.regs.rax.toBitVec s2.regs.rax.toBitVec))
        · refine ⟨⟨htsp, hbx, hbp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, ?_, ?_, ?_, ?_, ?_,
            hrep2', ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2), hka2, Store.Ext.trans hext1' hext2,
            Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2 hext1'_pk hext2_pk), Nat.le_trans hrt (Nat.le_trans hrt1 hrt2), hroom2⟩,
            ⟨Nat.zero_le _, ?_, ?_, ?_, ?_⟩, hprog.1 v σ1 u σ2 hN hC2⟩
          · first | rfl | exact hdf
          · simp only [gMc, hw']; rfl
          · simp only [gMc, hw']; exact hw0
          · simp only [gMc, hw']; exact hw1
          · simp only [gMc, hw']; exact hw2
          · simp only [gMc, hw']; exact hw3
          · show a.a.slotsA = a.a.slotsA + BitVec.ofNat 64 (24 * 0)
            simp
          · show (BitVec.setWidth 64 (BitVec.ofNat 32 (nSlots T a))).toNat = nSlots T a - 0
            have := L.nslots_lt
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
            rfl
          · show (0#64).toNat = ((a.a.rd.slots.take 0).filter ClassSlot.isMinor).length
            simp
          · obtain ⟨hvl, hvc, hvm⟩ := nfs_shape T a.a.ms g.σ σ1 v hN
            have hul := ctors_shape T v 0 σ1 σ2 u hC2
            obtain ⟨hpl, hml⟩ := L.live hent
            have hx2 : a.σ.store.Ext σ2.store := Store.Ext.trans hext1' hext2
            have hx2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2 hext1'_pk hext2_pk)
            show u.length = nCls T a ∧ (u.map List.length).sum < 2 ^ 64 ∧ v.length = a.a.ms.length ∧
              (∀ M ∈ v, G4.P2.TmLiveD σ2.store M) ∧ (∀ xs ∈ u, ∀ y ∈ xs, G4.P2.CctLive σ2.store y) ∧
              (∀ h ∈ a.a.params, LiveE σ2.store h)
            refine ⟨?_, ?_, hvl, ?_, L.ctors_live g.σ σ1 σ2 g.x v u hent hext hrep hN hC2 hx2
                (L.resLive u σ2 _ hres2),
              fun h hh => (hpl h hh).ext hx2⟩
            · have := congrArg List.length hul
              simp only [List.length_map] at this
              rw [this, hvl]; rfl
            · rw [hul, hvc]; exact L.ctors_fit hent
            · intro M' hM'
              obtain ⟨M, hM, e1, e2, e3⟩ := hvm M' hM'
              exact tmLiveD_of ((hml M hM).ext hx2) e1 e2 e3
        · rw [Mem_eq, L.xc_rd, ← hbp]
          simp only [MemX, gMc_w, gMc_x, gMc_φ, gMc_rt, hw', pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd,
            sepConj_emp]
          xsep hm
        · show rank K.mc * B + (nSlots T a - 0) < rank K.ft * B + (kM T a - g.j)
          have := L.nslots_lt
          simp only [rank, B]
          lia

end ConLecheX86.F2.Prove.F11.Dgen.RFt
