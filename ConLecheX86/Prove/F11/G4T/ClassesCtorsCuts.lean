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

end Model

/-! ## The ghosts -/

/-- A list of room records (address, words). -/
abbrev Recs := List (BitVec 64 × List (BitVec 64))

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

end ConLecheX86.Prove.F11.G4T.ClassesCtors
