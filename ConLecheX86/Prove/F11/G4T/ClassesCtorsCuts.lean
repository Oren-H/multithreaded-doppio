import ConLecheX86.Prove.F11.G4T.ASpec
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.G4T.Code.IbClassesCtors
import X86WP.Loop.Cuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO)

/-! ## The model, from a cut on -/

section Model

variable (T : TierI)

/-- `classesCtors` at the call's arguments, from class `c` on, over `ms`. -/
abbrev ccM (a : IArgs T Cc) (c : Nat) (ms : List TargetMajor) :=
  @classesCtors RState T.I a.a.mode a.fe a.a.p a.a.formerTys a.a.rd a.a.ms c ms

/-- `classCtorsOf` at the call's arguments: class `c`'s constructors `cs`. -/
abbrev coM (a : IArgs T Cc) (c : Nat) (cs : List (CValH × Nat)) :=
  @classCtorsOf RState T.I a.a.mode a.fe a.a.p a.a.formerTys a.a.rd a.a.ms c cs

/-- **The rest of `classCtorOf` after `openPisAtFvarsF`**: the fields'
kinds, the fields' agreement, the constructor's type at the class, its parameters instantiated. -/
def afterOpenM (a : IArgs T Cc) (M : TargetMajor) (ct : CValH × Nat) (es : List NestCtorNf) (e0 : NestCtorNf)
    (ihs : List (Nat × Nat)) (fvs : List Handle) : AM RState ClassCtor := do
  let kinds ← @classFieldsOf RState T.I a.a.p ihs 0 fvs
  @classFieldsAgree RState T.I a.a.mode a.fe a.a.p a.a.formerTys a.a.ms fvs es 0 kinds
  let t0 ← @targetCtorAt RState T.I M ct.1
  match ← @instPisWith RState T.I M.ds t0 with
  | none => fail (.internal "generated recursor: constructor parameter telescope")
  | some tyD => pure ⟨ct.1, ct.2, kinds, tyD, e0.ty⟩

end Model

/-! ## The ghosts -/

/-- A list of room records (address, words). -/
abbrev Recs := List (BitVec 64 × List (BitVec 64))

/-- The state a cut has reached: the model's state, the image, the fuel, the room's top. -/
structure Rc (T : TierI) where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

/-- The outer loop's ghost: the state reached, the classes' constructors made (`yss`), the CTORS words written
(`cw`, one CCTL address per class done), the room's records before the current class's CCTL. -/
structure Gc (T : TierI) where
  g : Rc T
  yss : List (List ClassCtor)
  cw : List (BitVec 64)
  rs : Recs

/-- The inner loop's ghost (class `c = |cw|`): its TMAJ's model `M`, its CCTL at `L` with the words written `lw`,
the constructors made `ys`, the room's records after the CCTL (`rs2`: the KIND words among them). -/
structure Gj where
  M : TargetMajor
  L : BitVec 64
  lw : List (BitVec 64)
  ys : List ClassCtor
  rs2 : Recs

/-- The filter's ghost (constructor `j = |ys|`): the CS entry `ct`, the TMAJ's words `tm`, its NFS cell addresses
`as`, the es list at `E` with the addresses written `ew`, the entries scanned `i`. -/
structure Gf where
  ct : CValH × Nat
  tm : List (BitVec 64)
  as : List (BitVec 64)
  E : BitVec 64
  ew : List (BitVec 64)
  i : Nat

/-- The JOIN's ghost: the first entry `e0` and the others `esr` of the filter, the minor slot `sl` with its pairs
`ihs` and payload `P`, `ib_open_pis`'s fields `fvs`, its body `r` and the fvs list at `F`. -/
structure Go where
  e0 : NestCtorNf
  esr : List NestCtorNf
  sl : Nat
  ihs : List (Nat × Nat)
  P : BitVec 64
  fvs : List Handle
  r : Handle
  F : BitVec 64

/-! ## The pure facts -/

variable [XHost] (T : TierI)

variable (L : Leaf.EnvLink T.V)

/-- What `ibEC`'s post asks of a state reached (at the call's view `a.fe`), the image's environment the entry's
(`classesCtorsC`'s exit fact, and what makes `ctorAtC`'s entry fact hold at every call: the last conjunct). -/
def RcOK (a : IArgs T Cc) (g : Rc T) : Prop :=
  KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧ g.x.env = a.x.env

def TyDsLive (st : Store) (yss : List (List ClassCtor)) : Prop :=
  ∀ ys ∈ yss, ∀ c ∈ ys, LiveE st c.tyD

/-- The CTORS words written stand for the classes done: CCTL `c'` a record of `rs` for `yss[c']`; the words are
distinct (`CtorsAt`'s last conjunct: each class's CCTL is a new record above the earlier ones). -/
def CtorsDone (rs : Recs) (yss : List (List ClassCtor)) (cw : List (BitVec 64)) : Prop :=
  cw.length = yss.length ∧ (∀ c (hc : c < yss.length), ∃ lw, (cw.getD c 0#64, lw) ∈ rs ∧ CctlOK rs yss[c] lw) ∧
    cw.Nodup

def CctlPart (rs : Recs) (ys : List ClassCtor) (nc : Nat) (lw : List (BitVec 64)) : Prop :=
  lw.length = 1 + 3 * ys.length ∧ lw.getD 0 0#64 = BitVec.ofNat 64 nc ∧
    ∀ j (hj : j < ys.length), ∃ ka, CctOK ys[j] ((lw.drop (1 + 3 * j)).take 3) ka ∧
      (ka, ys[j].kinds.map kindWord) ∈ rs ∧ ys[j].kinds.length = ys[j].nF ∧ KindsOK ys[j].kinds

/-- The addresses of the entries with constructor `C` (the text's filter, over the NFS cell addresses `as` of the
entries `nfs`), in order. -/
def esAddrs (as : List (BitVec 64)) (nfs : List NestCtorNf) (C : Handle) : List (BitVec 64) :=
  ((as.zip nfs).filter (fun q => q.2.ctor == C)).map (·.1)

/-- What holds at every cut after the prologue, besides the memory and the loop registers: the entry's `rsp` 152
above, `r14`, `r15`, the kept registers, `df` clear, the entry's contract facts (at a state with the entry's `rsp`),
the alignment. -/
def CcBase (nd : Nat) (a : IArgs T Cc) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 152#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (classesCtorsC T L nd).args a s0 ∧
      (classesCtorsC T L nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

def CtorFacts (a : IArgs T Cc) (G : Gc T) (J : Gj) (s : MachineData) : Prop :=
  G.cw.length < a.a.ms.length ∧ a.a.ms[G.cw.length]? = some J.M ∧ CtorsDone G.rs G.yss G.cw ∧
    CctlPart J.rs2 J.ys J.M.ctors.length J.lw ∧ J.ys.length ≤ J.M.ctors.length ∧ RcOK T a G.g ∧
    a.rt.toNat + 8 * a.a.ms.length ≤ J.L.toNat ∧
    s.regs.rbx.toBitVec.toNat = G.cw.length ∧
    s.regs.r12.toBitVec = a.a.msa + BitVec.ofNat 64 (64 * G.cw.length) ∧
    s.regs.rbp.toBitVec.toNat = J.ys.length ∧ s.regs.r13.toBitVec = J.L + BitVec.ofNat 64 (8 + 24 * J.ys.length) ∧
    TyDsLive G.g.σ.store (J.ys :: G.yss)

/-- The model inside class `c` before constructor `j = |ys|`: the rest of class `c`'s constructors, then the rest
of the classes. -/
def CtorM (a : IArgs T Cc) (G : Gc T) (J : Gj) : Prop :=
  ccM T a 0 a.a.ms a.σ = (do
    let xs ← coM T a G.cw.length (J.M.ctors.drop J.ys.length)
    let xss ← ccM T a (G.cw.length + 1) (a.a.ms.drop (G.cw.length + 1))
    pure (G.yss ++ (J.ys ++ xs) :: xss)) G.g.σ

def FiltFacts (a : IArgs T Cc) (G : Gc T) (J : Gj) (Fl : Gf) : Prop :=
  J.ys.length < J.M.ctors.length ∧ J.M.ctors[J.ys.length]? = some Fl.ct ∧ TmOK J.M Fl.tm ∧
    Fl.as.length = J.M.nfs.length ∧ J.L.toNat + 8 + 24 * J.M.ctors.length ≤ Fl.E.toNat ∧
    Fl.E.toNat + 8 + 8 * J.M.nfs.length ≤ G.g.rt.toNat

/-- **At the JOIN** (after `ib_open_pis`, `rax ≠ 0`), at the state reached `g` (the outer ghost's `yss`, `cw`, `rs`
unchanged): the filter's entries `e0 :: esr`, the minor slot `sl` (its pairs `ihs`, payload `P`), the fields `fvs`
(`|fvs| = ct.2`, `ib_open_pis`'s facts at `g`), `rax = r`, `rdx = F`; the model from `afterOpenM` on. -/
def JoinRegs (a : IArgs T Cc) (G : Gc T) (g : Rc T) (J : Gj) (Fl : Gf) (O : Go) (s : MachineData) : Prop :=
  CtorFacts T a { G with g := g } J s ∧ FiltFacts T a { G with g := g } J Fl ∧ Fl.i = J.M.nfs.length ∧
    Fl.ew = esAddrs Fl.as J.M.nfs Fl.ct.1.name ∧
    J.M.nfs.filter (·.ctor == Fl.ct.1.name) = O.e0 :: O.esr ∧
    a.a.rd.slots[O.sl]? = some (ClassSlot.minor G.cw.length Fl.ct.1.name O.ihs) ∧ a.a.Ps[O.sl]? = some O.P ∧
    O.fvs.length = Fl.ct.2 ∧ LiveE g.σ.store O.r ∧
    (∀ f ∈ O.fvs, ∃ i ty, g.σ.store.viewE? f = some (.fvar i ty) ∧ LiveE g.σ.store ty) ∧
    s.regs.rax.toBitVec.toNat = O.r ∧ O.r ≠ 0 ∧ s.regs.rdx.toBitVec = O.F ∧
    (Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)).toNat ≤ O.F.toNat ∧
    O.F.toNat + 4 * O.fvs.length ≤ g.rt.toNat ∧
    ccM T a 0 a.a.ms a.σ = (do
      let x ← afterOpenM T a J.M Fl.ct (O.e0 :: O.esr) O.e0 O.ihs O.fvs
      let xs ← coM T a G.cw.length (J.M.ctors.drop (J.ys.length + 1))
      let xss ← ccM T a (G.cw.length + 1) (a.a.ms.drop (G.cw.length + 1))
      pure (G.yss ++ (J.ys ++ x :: xs) :: xss)) g.σ

/-! ## The memory -/

/-- The frame at `b`: the return address, the four saved registers of the entry state `t`. -/
def FrameC (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 152#64) ↦₆₄ ra.toBitVec) ∗ ((b + 144#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 136#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 128#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 120#64) ↦₆₄ t.regs.r13.toBitVec)

/-- The CTORS record at `A` (`n` words) with the words `cw` written. -/
def CtorsPart (A : BitVec 64) (n : Nat) (cw : List (BitVec 64)) : SepProp :=
  (A ↦₆₄* cw) ∗ memRegion (A + BitVec.ofNat 64 (8 * cw.length)) (8 * (n - cw.length))

/-- **`Cc.cells` with class `c`'s TMAJ opened** (its words `tm`, its NFS cell addresses `as`): the same cells
(`x.cells` is `∃ tm as, CcCellsOpen x c M tm as` when `x.ms[c]? = some M`). -/
def CcCellsOpen (x : Cc) (c : Nat) (M : TargetMajor) (tm as : List (BitVec 64)) : SepProp :=
  ⌜RdOK x.rda 16 ∧ RdOK x.SA (24 * x.rd.slots.length)⌝ ∗
    ShapeRO x.pa x.hdr x.mws ∗ HsRO x.ft x.formerTys ∗
    RdRO x.rda x.rd x.ncls x.SA x.RC x.Ps ∗ minorPayloadsRO x.rd.slots x.Ps ∗
    msROc x.E x.msa (x.ms.take c) ∗
    (⌜TmOK M tm ∧ RdOK (x.msa + BitVec.ofNat 64 (64 * c)) 64⌝ ∗ ((x.msa + BitVec.ofNat 64 (64 * c)) ↦₆₄ᵣ* tm) ∗
      HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors (LocOf x.E M) ∗
      (⌜as.length = M.nfs.length ∧ RdOK (tmNfs tm) (8 * as.length)⌝ ∗ (tmNfs tm ↦₆₄ᵣ* as) ∗
        nfsCellsRO as M.nfs)) ∗
    msROc x.E (x.msa + BitVec.ofNat 64 (64 * (c + 1))) (x.ms.drop (c + 1))

/-- The es list at `E` (`8 + 8 nnfs` bytes) with the addresses `ew` written. -/
def EsList (J : Gj) (Fl : Gf) : SepProp :=
  (Fl.E ↦₆₄* Fl.ew) ∗
    memRegion (Fl.E + BitVec.ofNat 64 (8 * Fl.ew.length)) (8 + 8 * J.M.nfs.length - 8 * Fl.ew.length)

/-! ## The cut table -/

abbrev joinAddr (k : Nat) : Int64 := Host.addrOf (k + 82)

/-- What holds at the JOIN, besides the memory. -/
def JoinPre (nd : Nat) (a : IArgs T Cc) (t : MachineData) (G : Gc T) (g : Rc T) (J : Gj) (Fl : Gf) (O : Go)
    (s : MachineData) : Prop :=
  CcBase T L nd a t s ∧ JoinRegs T a G g J Fl O s

end ConLecheX86.Prove.F11.G4T.ClassesCtors
