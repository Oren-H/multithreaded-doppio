import ConLecheX86.Prove.F11.G4T.FCallees
import ConLecheX86.Prove.F11.InstPisWithC
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F11.G4T.LocOf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G4T.FSpec

/-- A name node of the store. -/
def NameNode (st : Store) (h : Handle) : Prop := ∃ v, st.node? h = some (.n v)

/-- A level-list node of the store (a TMAJ's `lvls`, a const node's level list). -/
def LsNode (st : Store) (h : Handle) : Prop := ∃ vs, st.viewLs? h = some vs

/-- **A constant the view finds has a live type** (a fact of the knot view `V`, like `Leaf.EnvLink`): wherever its
environment invariant holds, every constant `findV` returns has its type a live expression node. `ib_family_telescope`
asks `LiveE` of the IND CREC's type (`Leaf.ftSig`); its callers `ib_class_former_ty` and `ib_target_outside_inst` find
that CREC with `env_find` and have no other source: `ISig.regs` does not see the view `fe`, and neither `EnvRep` nor
`KView.withEnv`'s `NamesOK` says it. -/
def FoundLive (V : KView) : Prop :=
  ∀ fe st im (e : V.Env), V.envOK fe st im e → ∀ n c, EnvV.findV st fe n = some c → LiveE st c.cv.type

section Contracts

variable [XHost] (T : TierI)

/-! ## `ib_target_ctor_at(rdi M, rsi c) -> rax h` -/

/-- The ghost arguments: the TMAJ's address and value, the CS entry's address and value (with its field count), and
`E`, the environment's image at the call, into which the entry's `CS_LPS` word points for an outside class. -/
structure CtA where
  aM : BitVec 64
  M : TargetMajor
  ac : BitVec 64
  c : CValH × Nat
  E : ConLecheX86.Prove.Env.EnvImg

/-- Its signature: `rdi` the TMAJ, `rsi` the CS entry; the constructor's type a live node; the class's level list a
level-list node; the answer a live handle. Frame: 8 bytes and the call's
return cell at the outside arm, then `inst_lparams`'s `nI`. Nothing made in W_IB. -/
def ctSig (nI : Nat) : ISig CtA Handle where
  regs σ x t := t.regs.rdi.toBitVec = x.aM ∧ t.regs.rsi.toBitVec = x.ac ∧ LiveE σ.store x.c.1.type ∧
    LsNode σ.store x.M.lvls
  res := resH
  xcells x := TmajRO x.aM x.M ∗ CsRO x.ac [x.c] (LocOf x.E x.M)
  need := 16 + nI

def ctorAtC (L : Leaf.EnvLink T.V) (nI : Nat) : Contract (IArgs T CtA) :=
  ibEC T (ctSig nI) (fun x _ => @targetCtorAt RState T.I x.M x.c.1) (fun a => L.img a.x.env = a.a.E)
    (fun a _ _ x' => x'.env = a.x.env)

/-! ## `ib_class_former_ty(rdi p, rsi M) -> rax h` -/

/-- The ghost arguments: the SHAPE's address, value, header words and member-array words; the TMAJ's address and
value. -/
structure FyA where
  ap : BitVec 64
  p : BlockShape
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  aM : BitVec 64
  M : TargetMajor

/-- Its signature: `rdi` the SHAPE, `rsi` the TMAJ; the formers' types live; an outside class's name a name node and
its level list a level-list node; the answer a live handle. The SHAPE header (`SH_K`) and the member array
(`MS_TYPE`) read-only, with the TMAJ. Frame: three saved words and the calls' return cell, then the callees'. The
W_IB room may be left higher (what `ib_family_telescope` takes; default `out`). -/
def fySig (nB nF nI : Nat) : ISig FyA Handle where
  regs σ x t := t.regs.rdi.toBitVec = x.ap ∧ t.regs.rsi.toBitVec = x.aM ∧
    (∀ j (hj : j < x.p.members.length), LiveE σ.store (x.p.members[j]).cvT.type) ∧
    (x.M.member = none → NameNode σ.store x.M.ind ∧ LsNode σ.store x.M.lvls)
  res := resH
  xcells x := ⌜x.hdr.length = shWords ∧ ShK x.p x.hdr ∧ MsTypes x.p x.mw ∧ RdOK x.ap (8 * shWords) ∧
      RdOK (shMembers x.hdr) (8 * x.mw.length)⌝ ∗ (x.ap ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mw) ∗
    TmajRO x.aM x.M
  need := 32 + max nB (max nF nI)

/-- **The contract of `ib_class_former_ty`**: M4b's `classFormerTy mode fe p.formers M`. -/
def formerTyC (mode : ConLeche.CheckMode) (nB nF nI : Nat) : Contract (IArgs T FyA) :=
  ibC T (fySig nB nF nI) (fun x fe => @classFormerTy RState T.I mode fe x.p.formers x.M)

/-! ## `ib_target_outside_inst(rdi I, rsi us, rdx ds, rcx nds) -> rax nIdx, rdx s` -/

/-- The ghost arguments: the inductive's name, the major's level list, the ds list's address and handles. -/
structure OiA where
  I : Handle
  us : Handle
  A : BitVec 64
  ds : List Handle

/-- The answer `(nIdx, s)`: `rax` the index count, below `2^32`, `rdx` the result sort's level handle, a live level node. -/
def resNS (v : Nat × Handle) (σ' : RState) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = v.1 ∧ v.1 < 2 ^ 32 ∧ s.regs.rdx.toBitVec.toNat = v.2 ∧
    (σ'.store.viewL? v.2).isSome ∧ (∃ D, v.1 ≤ D ∧ 3 * D < 2 ^ 32)

/-- Its signature: `rdi` the name (a name node), `rsi` the level list (a level-list node), `rdx` the ds list (read-only,
`nds` live handles), `rcx` its length. Frame: four saved words, 24 bytes and the calls' return cell, then the
callees'. `S_IB_TOP` is restored (rt' = rt: nothing made in W_IB). -/
def oiSig (nF nI nP : Nat) : ISig OiA (Nat × Handle) where
  regs σ x t := t.regs.rdi.toBitVec.toNat = x.I ∧ t.regs.rsi.toBitVec.toNat = x.us ∧ t.regs.rdx.toBitVec = x.A ∧
    t.regs.rcx.toBitVec.toNat = x.ds.length ∧ NameNode σ.store x.I ∧ LsNode σ.store x.us ∧
    ∀ d ∈ x.ds, LiveE σ.store d
  res := resNS
  xcells x := HsRO x.A x.ds
  need := 64 + max nF (max nI (nP + 48))

def outsideInstC (mode : ConLeche.CheckMode) (nF nI nP : Nat) : Contract (IArgs T OiA) :=
  ibEC T (oiSig nF nI nP) (fun x fe => @targetOutsideInst RState T.I mode fe x.I x.us x.ds) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

end Contracts

end ConLecheX86.Prove.F11.G4T.FSpec
