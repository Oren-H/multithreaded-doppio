import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmCertCheck
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinCuts
import ConLecheX86.Hand.F2.Prove.F9.ArmsBase2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR
import ConLecheX86.M4a.EnvTest
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclAcc DeclCells)
open ConLecheX86.Prove.F9.Pin (gH)
open ConLecheX86.Link (gN gE gR)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

/-! ## The statement records -/

/-- **The pinned table holds the statement `q` at slot `i`** (16 words): the number of binders, the depth, the
conclusion, and from word 4 on the binder types. -/
def StmtG (i : Nat) (q : CStmt) : Prop :=
  i + 16 ≤ 4096 ∧ q.tys.length ≤ 8 ∧ gR gH i = some q.tys.length ∧ gR gH (i + 1) = some q.d ∧
    gE gH (i + 2) = some q.concl ∧ ∀ j, j < q.tys.length → gE gH (i + 4 + j) = q.tys[j]?

/-- The address of slot `i` of the H area. -/
abbrev slotAddr (S : BitVec 64) (i : Nat) : BitVec 64 := S + BitVec.ofNat 64 (8192 + 4 * i)

/-! ## The literal flags -/

/-- The three flags of an environment. -/
def litFlOf (env : Env) : LitFl := (natLitStored env, strLitKept env, byteLitStored env)

/-- **`fl` are the literal flags of the environment** that the view `V` stands for in the store `st`. -/
def FlOK (st : Store) (V : EnvV) (fl : LitFl) : Prop := ∃ env, V.decode st = some env ∧ fl = litFlOf env

variable [XHost] (A : ArmsIR)

/-- The core's function `m` run on the arms' state. -/
abbrev coreM {α : Type} (m : WM A.C.CS α) (σ : DS A.C) : Except Exit (α × DS A.C) := liftC A.C m σ

/-! ## The substitution in registers -/

/-- The substitution `s` in two registers: `(0, _)` for none, else the name's and the value's handles, live. -/
def SbRegs (σ : DS A.C) (s : Sb) (r1 r2 : BitVec 64) : Prop :=
  match s with
  | none => r1 = 0#64
  | some cv => r1.toNat = cv.1 ∧ r2.toNat = cv.2 ∧ cv.1 ≠ 0 ∧ LiveNR A σ cv.1 ∧ LiveER A σ cv.2

/-! ## The callees at the arms' form -/

/-- A term's handle and the literal flags. -/
structure EFl where
  e : Handle
  fl : LitFl

/-- `pin_term_guard(rdi = e)`: `termGuardH`. -/
def termGuardA : Contract (AArgsR A EFl) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.e ∧ LiveER A x.σ x.a.e ∧
        FlOK (stOR A x.σ) (fvxR A x) x.a.fl
      res := resZ, need := 32 }
    (fun x => coreM A (NatPins.termGuardH A.C (fvxR A x) x.a.fl x.a.e) x.σ)

/-- `consts_resolve(rdi = e)`: `constsResolveH`. -/
def resolvesA : Contract (AArgsR A EFl) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.e ∧ LiveER A x.σ x.a.e ∧
        FlOK (stOR A x.σ) (fvxR A x) x.a.fl
      res := resZ, need := 32 }
    (fun x => coreM A (NatPins.constsResolveH A.C (fvxR A x) x.a.fl x.a.e) x.σ)

/-- A name's handle, a value's handle, a term's handle. -/
structure SubA where
  n : Handle
  r : Handle
  e : Handle

/-- `subst_const0(rdi = n, rsi = r, rdx = e) -> rax`: `substConst0H` on the core's store. -/
def substA : Contract (AArgsR A SubA) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.n ∧ t.regs.rsi.toBitVec.toNat = x.a.r ∧
        t.regs.rdx.toBitVec.toNat = x.a.e ∧ LiveNR A x.σ x.a.n ∧ LiveER A x.σ x.a.r ∧ LiveER A x.σ x.a.e
      res := resHER A, need := 32 }
    (fun x => coreM A (A.C.liftStore (fun st => NatPins.substConst0HF2 x.a.n x.a.r st x.a.e)) x.σ)

/-- `st_mk_fvar(rdi = i, rsi = ty) -> rax`: `mkFVar2` on the core's store. -/
def fvarA : Contract (AArgsR A (Nat × Handle)) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.1 ∧ t.regs.rsi.toBitVec.toNat = x.a.2 ∧ LiveER A x.σ x.a.2
      res := resHER A, need := 32 }
    (fun x => coreM A (A.C.liftStore (fun st => st.mkFVar2 x.a.1 x.a.2)) x.σ)

/-- `st_mk_app(rdi = f, rsi = a) -> rax`: `mkApp2` on the core's store. -/
def appA : Contract (AArgsR A (Handle × Handle)) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.1 ∧ t.regs.rsi.toBitVec.toNat = x.a.2 ∧
        LiveER A x.σ x.a.1 ∧ LiveER A x.σ x.a.2
      res := resHER A, need := 32 }
    (fun x => coreM A (A.C.liftStore (fun st => st.mkApp2 x.a.1 x.a.2)) x.σ)

/-- An op block of a parsed variant: the variant's index, the field, the variant, the literal flags. -/
structure BlkA where
  k : Nat
  f : Nat
  q : Pins.PinSetH
  fl : LitFl

/-- The number of fields of a variant's record. -/
abbrev opN : Nat := 11

/-- The register facts of an op block's address. -/
def BlkOK (W : BitVec 64) (σ : DS A.C) (k f : Nat) (q : Pins.PinSetH) (r : BitVec 64) : Prop :=
  r = ConLecheX86.Prove.F9.PinsC.C16.blkAddr W k f ∧ k < 8 ∧ f < opN ∧ σ.pst.parsed[k]? = some q

/-- `dm_tp_guard(rdi = the op block)`: `typePinsGuardH` on the field's type pins. -/
def tpGuardA (W : BitVec 64) : Contract (AArgsR A BlkA) :=
  amCR A
    { regs := fun x t => BlkOK A W x.σ x.a.k x.a.f x.a.q t.regs.rdi.toBitVec ∧
        FlOK (stOR A x.σ) (fvxR A x) x.a.fl
      res := resZ, need := 64 }
    (fun x => coreM A (NatPins.typePinsGuardHF2 A.C (fvxR A x) x.a.fl
      (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f)) x.σ)

/-- `dm_tp_check(rdi = the op block)`: `checkTypePinsH` on the field's type pins. -/
def tpCheckA (W : BitVec 64) : Contract (AArgsR A BlkA) :=
  amCR A
    { regs := fun x t => BlkOK A W x.σ x.a.k x.a.f x.a.q t.regs.rdi.toBitVec, res := resZ,
      need := ConLecheX86.Prove.F9.PinsC.C16.dmNeed }
    (fun x => coreM A (NatPins.checkTypePinsHF2 A.C (fvxR A x)
      (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f)) x.σ)

/-- `env_find(rdi = n)`: whether the view has the name `n`, by its handle. -/
def findA : Contract (AArgsR A Handle) :=
  amCR A { regs := regsHNR A, res := resNZ, need := 32 }
    (fun x => .ok (((fvxR A x).findV (stOR A x.σ) x.a).isSome, x.σ))

/-- `nat_shape`'s answer at a view: the name `n` is stored at the kind `kd` (0: any) with the type `t`, and with
no level parameter when `lp = 1`. -/
def natShapeV (st : Store) (V : EnvV) (n kd t lp : Nat) : Bool :=
  match V.findV st n with
  | some ci => decide ((kd = 0 ∨ ConLecheX86.Prove.Env.ckOf ci = kd) ∧ ci.cv.type = t ∧ (lp = 0 ∨ ci.cv.lps = []))
  | none => false

/-- `nat_shape(rdi = n, rsi = kd, rdx = t, rcx = lp)`. -/
def natShapeA : Contract (AArgsR A ConLecheX86.Prove.F9.PinsC.NSArgs) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.n ∧ LiveNR A x.σ x.a.n ∧
        t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.kd ∧ x.a.kd < 2 ^ 32 ∧
        t.regs.rdx.toBitVec = BitVec.ofNat 64 x.a.t ∧ x.a.t < 2 ^ 32 ∧
        t.regs.rcx.toBitVec = BitVec.ofNat 64 x.a.lp ∧ x.a.lp ≤ 1
      res := resZ, need := 64 }
    (fun x => .ok (natShapeV (stOR A x.σ) (fvxR A x) x.a.n x.a.kd x.a.t x.a.lp, x.σ))

/-- A routine without arguments that answers the pure test `f` of the environment (`nat_lit_ok`, `byte_arr_ok`,
`str_table_ok`). -/
def envTestA (f : Env → Bool) : Contract (AArgsR A Unit) :=
  amCR A { regs := fun _ _ => True, res := resZ, need := 256 }
    (fun x => coreM A (envTestH A.C (fvxR A x) f) x.σ)

/-- `field0_ok`'s arguments: the structure's name and its handle, the parameters, the body's test: an application of
the constant `B` (`k = 1`, `b` its handle), or the term `E` (`k = 0`). -/
structure F0Args where
  T : Handle
  N : Name
  p : Nat
  b : Handle
  body : Name ⊕ Expr

/-- The test of the body. -/
def F0Args.test (a : F0Args) : Expr → Bool :=
  match a.body with
  | .inl B => appOfConst B
  | .inr E => (· == E)

/-- `field0_ok(rdi = T, rsi = p, rdx = b, rcx = k)`: `byteFieldOk`. -/
def field0A : Contract (AArgsR A F0Args) :=
  amCR A
    { regs := fun x t => t.regs.rdi.toBitVec.toNat = x.a.T ∧ (stOR A x.σ).decodeN x.a.T = some x.a.N ∧
        t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.p ∧ x.a.p < 2 ^ 32 ∧ t.regs.rdx.toBitVec.toNat = x.a.b ∧
        (match x.a.body with
          | .inl B => t.regs.rcx.toBitVec = 1#64 ∧ (stOR A x.σ).decodeN x.a.b = some B
          | .inr E => t.regs.rcx.toBitVec = 0#64 ∧ (stOR A x.σ).decodeE x.a.b = some E)
      res := resZ, need := 256 }
    (fun x => coreM A (envTestH A.C (fvxR A x) (fun env => byteFieldOk env x.a.N x.a.p x.a.test)) x.σ)

/-! ## The gates' routines -/

/-- `sg_subst(rdi, rsi = the substitution, rdx = e) -> rax`: the substitution applied to a term. -/
def sgSubstA : Contract (AArgsR A (Sb × Handle)) :=
  amCR A
    { regs := fun x t => SbRegs A x.σ x.a.1 t.regs.rdi.toBitVec t.regs.rsi.toBitVec ∧
        t.regs.rdx.toBitVec.toNat = x.a.2 ∧ LiveER A x.σ x.a.2
      res := resHER A, need := 32 }
    (fun x => coreM A (sbHF2 A.C x.a.1 x.a.2) x.σ)

/-- The arguments of `sg_cert_guard` and `sg_cert_check`: the proof, the statement's slot and the statement, the
substitution, the literal flags. -/
structure CertA where
  p : Handle
  i : Nat
  q : CStmt
  s : Sb
  fl : LitFl

/-- `(rdi = p, rsi = the statement's record, rdx, rcx = the substitution)`. -/
def certRegs (x : AArgsR A CertA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.a.p ∧ LiveER A x.σ x.a.p ∧ t.regs.rsi.toBitVec = slotAddr x.S x.a.i ∧
    StmtG x.a.i x.a.q ∧ SbRegs A x.σ x.a.s t.regs.rdx.toBitVec t.regs.rcx.toBitVec ∧
    FlOK (stOR A x.σ) (fvxR A x) x.a.fl

/-- **`sg_cert_guard`**: `teleGuardH`. -/
def certGuardA : Contract (AArgsR A CertA) :=
  amCR A { regs := certRegs A, res := resZ, need := 256 }
    (fun x => coreM A (teleGuardHF2 A.C (fvxR A x) x.a.fl x.a.s x.a.q x.a.p) x.σ)

/-- **`sg_cert_check`**: `teleCheckH`. -/
def certCheckA : Contract (AArgsR A CertA) :=
  amCR A { regs := certRegs A, res := resZ, need := 256 }
    (fun x => coreM A (teleCheckHF2 A.C (fvxR A x) x.a.s x.a.q x.a.p) x.σ)

structure Task where
  s : Sb
  u : Option Handle
  Q : List CStmt
  i0 : Nat
  f : Nat

/-- The first word of a pair of handles, 0 for none. -/
def sbC (s : Sb) : Nat := match s with | none => 0 | some cv => cv.1
/-- The second word of a pair of handles, 0 for none. -/
def sbV (s : Sb) : Nat := match s with | none => 0 | some cv => cv.2

def TaskCells (T S : BitVec 64) (k : Task) : SepProp :=
  (T ↦₃₂ BitVec.ofNat 32 (sbC k.s)) ∗ ((T + 4#64) ↦₃₂ BitVec.ofNat 32 (sbV k.s)) ∗
    ((T + 8#64) ↦₃₂ BitVec.ofNat 32 (k.u.getD 0)) ∗ ((T + 12#64) ↦₃₂ BitVec.ofNat 32 k.Q.length) ∗
    ((T + 16#64) ↦₆₄ slotAddr S k.i0) ∗ ((T + 24#64) ↦₆₄ BitVec.ofNat 64 (128 + 128 * k.f))

/-- What the task's words mean in the state. -/
def TaskOK (σ : DS A.C) (k : Task) : Prop :=
  (match k.s with
    | none => True
    | some cv => cv.1 ≠ 0 ∧ LiveNR A σ cv.1 ∧ LiveER A σ cv.2) ∧
  (∀ u, k.u = some u → u ≠ 0 ∧ LiveER A σ u) ∧ k.Q.length ≤ 8 ∧ k.f < opN ∧
  ∀ j (h : j < k.Q.length), StmtG (k.i0 + 16 * j) k.Q[j]

structure TryA where
  T : BitVec 64
  k : Task
  b : BlkA
  P : BitVec 64
  sps : List Handle
  own : Bool

/-- The stored value and the pin of an attempt. -/
def upOf (k : Task) (q : Pins.PinSetH) : Option (Handle × Handle) := k.u.map fun u => (u, q.pins.getD k.f 0)

/-- The words of the proofs, one 64-bit word per handle. -/
abbrev prfWords (sps : List Handle) : List (BitVec 64) := sps.map (BitVec.ofNat 64)

/-- What `sg_try` holds of the caller's frame: the task record, and the proofs' words when they lie there. -/
def TryX (S : BitVec 64) (a : TryA) : SepProp :=
  TaskCells a.T S a.k ∗ (if a.own then (a.P ↦₆₄* prfWords a.sps) else emp)

/-- **`sg_try(rdi = the op block, rsi = the task record, rdx = the proofs' words)`**: `gateTryH`. -/
def tryA (W S : BitVec 64) : Contract (AArgsR A TryA) :=
  amXCR A
    { regs := fun x t => x.S = S ∧ BlkOK A W x.σ x.a.b.k x.a.b.f x.a.b.q t.regs.rdi.toBitVec ∧
        t.regs.rsi.toBitVec = x.a.T ∧ t.regs.rdx.toBitVec = x.a.P ∧ x.a.b.f = x.a.k.f ∧ TaskOK A x.σ x.a.k ∧
        FlOK (stOR A x.σ) (fvxR A x) x.a.b.fl ∧ (∀ h ∈ x.a.sps, LiveER A x.σ h) ∧ x.a.sps.length ≤ 8 ∧
        x.a.sps.length = (x.a.b.q.proofs.getD x.a.b.f []).length ∧
        (x.a.own = false → x.a.sps = x.a.b.q.proofs.getD x.a.b.f [] ∧
          x.a.P = ConLecheX86.Prove.F9.PinsC.C16.blkAddr W x.a.b.k x.a.b.f + 32#64)
      res := resZ, need := 1280 }
    (TryX S) (fun a => RdOK a.T 32 ∧ (a.own = true → RdOK a.P (8 * a.sps.length)))
    (fun x => coreM A (gateTryHF2 A.C (fvxR A x) x.a.b.fl x.a.k.s x.a.k.Q (upOf x.a.k x.a.b.q)
      (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.b.q x.a.b.f) x.a.sps) x.σ)

def FldOK (k : Task) (fld : GateFld) : Prop :=
  ∀ (st : Store) (q : Pins.PinSetH) (ps : NatOpPinSet), Pins.decSet st q = some ps →
    (k.u ≠ none → st.decodeE (q.pins.getD k.f 0) = some (fld.pin ps)) ∧
    (q.proofs.getD k.f []).mapM st.decodeE = some (fld.prf ps) ∧
    (q.typePins.getD k.f []).mapM (fun p => opt2 Prod.mk (st.decodeN p.1) (st.decodeE p.2)) = some (fld.tps ps)

structure LoopA where
  T : BitVec 64
  k : Task
  fld : GateFld
  fl : LitFl

/-- What `sg_loop` holds of the caller's frame: the task record and the 64 bytes after its words. -/
def LoopX (S : BitVec 64) (a : LoopA) : SepProp := TaskCells a.T S a.k ∗ memRegion (a.T + 32#64) 64

/-- **`sg_loop(rdi = the task record)`**: `gateLoopH` from variant 0. -/
def loopA (S : BitVec 64) : Contract (AArgsR A LoopA) :=
  amXCR A
    { regs := fun x t => x.S = S ∧ t.regs.rdi.toBitVec = x.a.T ∧ TaskOK A x.σ x.a.k ∧ FldOK x.a.k x.a.fld ∧
        FlOK (stOR A x.σ) (fvxR A x) x.a.fl
      res := resU, need := 1536 }
    (LoopX S) (fun a => WrOK a.T 96)
    (fun x => pinC A.C (gateLoopHF2 A.C (fvxR A x) x.a.fl x.a.k.s x.a.k.Q x.a.k.u x.a.fld x.σ.inl 0 x.σ.pst
      x.σ.pins) x.σ)

end

end ConLecheX86.F2.Prove.F9.Sg
