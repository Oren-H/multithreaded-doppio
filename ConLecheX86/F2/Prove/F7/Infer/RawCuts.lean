import ConLecheX86.F2.Prove.F7.Infer.AppCuts
import ConLecheX86.F2.Prove.F7.Infer.RawModel
import ConLecheX86.F2.Prove.F7.InstLrC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-- **What is known of the constant at the head**: the table has it, with as many names as levels, one at least, and the
levels are not its own names. -/
def HdOK (fe : EnvV) (σ : RState) (hd : Handle) : Prop :=
  ∃ nm us usL c, σ.store.viewE? hd = some (.const nm us) ∧ σ.store.viewLs? us = some usL ∧ fe.base.findH σ.store nm = some c ∧
    usL.length = c.cv.lps.length ∧ 1 ≤ usL.length ∧ ownLevels σ.store usL c.cv.lps = false

inductive RCut [XHost] (W : KView)
  | loop (g : G W)
  /-- `infer_body__rlam`: the argument is a lambda, `rdi` it, `rdx` the depth -/
  | lam (g : G W)
  /-- `infer_body__rnio`: the argument is not in the lambda's case, `rdi` it, `rdx` the depth -/
  | nio (g : G W)
  | got (g : G W) (ta : Handle)
  /-- `infer_body__rlv`: a domain that is no variable and not closed without level names, `rdi` it, the argument's type in `rax` and at `24(%rsp)` -/
  | lv (g : G W) (ta : Handle)
  /-- `infer_body__rbvar`: a domain that is a variable -/
  | bv (g : G W) (ta : Handle)
  | sm (g : G W) (ta : Handle)
  | next (g : G W)
  | fin (g : G W)
  | whnf (g : G W)
  | swt (g : G W) (ty' : Handle) (σ₀ : RState)

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (F : RawFns)

noncomputable abbrev spR (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (hd : Handle) :
    Handle → Array Handle → List Handle → RM Handle :=
  inferSpineRHF2 (F.lr y.fe hd) (F.mt y.fe hd) true (keptTypeH false) (putUMF2 L y.fe false .infer)
    (inferLamKH y.e y.fe fun d W a => inferLamWHF2 (probeU y.fe y.e .infer) (K y.fe n y.e) d W a) (K y.fe n y.e) y.fe y.a.d

structure RawRegs (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (g : G W) (hd : Handle) (q : MachineData) : Prop where
  regs : LoopRegs W n y t g q
  full : y.a.f = false
  plain : y.e = false
  head : HdOK y.fe g.σ hd
  bound : y.fe.ovl = [] ∧ g.args.length ≤ 65534
  args0 : ∀ a ∈ g.args, lbrCut g.σ.store a 0 = true
  range : g.σ.store.lbr q.regs.rbx.toBitVec.toNat ≤ q.regs.r13.toBitVec.toNat

/-- The memory: `LoopMem` with the head constant at `32(%rsp)` and `a16` at `24(%rsp)`. -/
def RawMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) (hd : Handle)
    (a16 : BitVec 64 → SepProp) (q : MachineData) : SepProp :=
  KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim g.φ y.e ∗
    memRegion y.lo (q.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗
    ((q.regs.rsp.toBitVec ↦₆₄ (t.regs.rsp.toBitVec - 88#64)) ∗ ((q.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 g.args.length) ∗
      memRegion (q.regs.rsp.toBitVec + 16#64) 8 ∗ a16 (q.regs.rsp.toBitVec + 24#64) ∗ ((q.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 hd) ∗
      memRegion (q.regs.rsp.toBitVec + 40#64) 8 ∗ X86WP.Heap.pointsToWords32 q.regs.rbp.toBitVec (g.args.map (BitVec.ofNat 32)) ∗
      memRegion (q.regs.rsp.toBitVec + 48#64) (g.nd - 48 - 4 * g.args.length)) ∗
    (BFrame ra t ∗ R)

/-- A free word. -/
abbrev freeW (a : BitVec 64) : SepProp := memRegion a 8

/-- The body's run is the walk from here on: `Bd` the body of the model at the entry. -/
abbrev AtWalk (Bd : RM Handle) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (g : G W) (hd ty : Handle) (i : Nat) (σ : RState) : Prop :=
  Bd y.σ = spR L W K F n y hd ty (pend W g i) (g.args.drop i) σ

/-- The argument `args[i]` at the arrow in `rbx` is inferred, not in the lambda's case: its type is `ta`; `σ₀` the state before it. -/
def GotPre (Bd : RM Handle) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (g : G W) (hd ta : Handle)
    (q : MachineData) : Prop :=
  RawRegs W n y t g hd q ∧ q.regs.r13.toBitVec.toNat < g.args.length ∧ LiveE g.σ.store ta ∧
    ∃ dom body : Handle, ∃ σ₀ : RState, σ₀.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body) ∧
      g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body) ∧
      AtWalk L W K F Bd n y g hd q.regs.rbx.toBitVec.toNat q.regs.r13.toBitVec.toNat σ₀ ∧
      caseH true (keptTypeH false) dom (g.args.getD q.regs.r13.toBitVec.toNat 0) σ₀ = .ok (false, σ₀) ∧
      (K y.fe n y.e).infer y.a.d (g.args.getD q.regs.r13.toBitVec.toNat 0) σ₀ = .ok (ta, g.σ)

def rcuts (Bd : RM Handle) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (hd : Handle) :
    Cuts (RCut W) where
  lab
    | .loop _ => "infer_body__rloop"
    | .lam _ => "infer_body__rlam"
    | .nio _ => "infer_body__rnio"
    | .got _ _ => "infer_body__rgot"
    | .lv _ _ => "infer_body__rlv"
    | .bv _ _ => "infer_body__rbvar"
    | .sm _ _ => "infer_body__rsm"
    | .next _ => "infer_body__rnext"
    | .fin _ => "infer_body__rend"
    | .whnf _ => "infer_body__rwhnf"
    | .swt _ _ _ => "infer_body__swhnf_t"
  pre
    | .loop g => fun q => RawRegs W n y t g hd q ∧ AtWalk L W K F Bd n y g hd q.regs.rbx.toBitVec.toNat q.regs.r13.toBitVec.toNat g.σ
    | .lam g => fun q => RawRegs W n y t g hd q ∧ q.regs.r13.toBitVec.toNat < g.args.length ∧
        AtWalk L W K F Bd n y g hd q.regs.rbx.toBitVec.toNat q.regs.r13.toBitVec.toNat g.σ ∧
        q.regs.rdi.toBitVec.toNat = g.args.getD q.regs.r13.toBitVec.toNat 0 ∧ q.regs.rdx.toBitVec.toNat = y.a.d ∧
        (∃ dom body : Handle, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body)) ∧
        ∃ ty b : Handle, g.σ.store.viewE? (g.args.getD q.regs.r13.toBitVec.toNat 0) = some (.lam ty b)
    | .nio g => fun q => RawRegs W n y t g hd q ∧ q.regs.r13.toBitVec.toNat < g.args.length ∧
        AtWalk L W K F Bd n y g hd q.regs.rbx.toBitVec.toNat q.regs.r13.toBitVec.toNat g.σ ∧
        q.regs.rdi.toBitVec.toNat = g.args.getD q.regs.r13.toBitVec.toNat 0 ∧ q.regs.rdx.toBitVec.toNat = y.a.d ∧
        ∃ dom body : Handle, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body) ∧
          caseH true (keptTypeH false) dom (g.args.getD q.regs.r13.toBitVec.toNat 0) g.σ = .ok (false, g.σ)
    | .got g ta => fun q => GotPre L W K F Bd n y t g hd ta q ∧ q.regs.rax.toBitVec.toNat = ta
    | .lv g ta => fun q => GotPre L W K F Bd n y t g hd ta q ∧ q.regs.rax.toBitVec.toNat = ta ∧
        ∃ dom body : Handle, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body) ∧ q.regs.rdi.toBitVec.toNat = dom ∧
          (∀ c, g.σ.store.viewE? dom ≠ some (.bvar c)) ∧ ¬ (g.σ.store.hasLP dom = false ∧ g.σ.store.lbr dom = 0)
    | .bv g ta => fun q => GotPre L W K F Bd n y t g hd ta q ∧ q.regs.rax.toBitVec.toNat = ta ∧
        ∃ (dom body : Handle) (c : Nat), g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body) ∧ q.regs.rdi.toBitVec.toNat = dom ∧
          g.σ.store.viewE? dom = some (.bvar c)
    | .sm g ta => fun q => RawRegs W n y t g hd q ∧ q.regs.r13.toBitVec.toNat < g.args.length ∧ LiveE g.σ.store ta ∧
        ∃ dom body : Handle, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body) ∧
          ∀ (dom' : Handle) (σ₂ σ₃ : RState), F.lr y.fe hd dom (pend W g q.regs.r13.toBitVec.toNat) g.σ = .ok (dom', σ₂) →
            defeqArgH (K y.fe n y.e) y.fe y.a.d (g.args.getD q.regs.r13.toBitVec.toNat 0) ta dom' σ₂ = .ok (true, σ₃) →
            AtWalk L W K F Bd n y g hd body (q.regs.r13.toBitVec.toNat + 1) σ₃
    | .next g => fun q => RawRegs W n y t g hd q ∧ q.regs.r13.toBitVec.toNat < g.args.length ∧
        ∃ dom body : Handle, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body) ∧
          AtWalk L W K F Bd n y g hd body (q.regs.r13.toBitVec.toNat + 1) g.σ
    | .fin g => fun q => RawRegs W n y t g hd q ∧ q.regs.r13.toBitVec.toNat = g.args.length ∧
        Bd y.σ = F.lr y.fe hd q.regs.rbx.toBitVec.toNat (pend W g q.regs.r13.toBitVec.toNat) g.σ
    | .whnf g => fun q => RawRegs W n y t g hd q ∧ q.regs.r13.toBitVec.toNat < g.args.length ∧
        AtWalk L W K F Bd n y g hd q.regs.rbx.toBitVec.toNat q.regs.r13.toBitVec.toNat g.σ ∧
        ∃ v, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some v ∧ tagOf (.e v) ≠ 7
    | .swt g ty' σ₀ => fun q => LoopRegs W n y t g q ∧ PlainArgs W y g ∧ q.regs.r13.toBitVec.toNat < g.args.length ∧
        q.regs.rax.toBitVec.toNat = ty' ∧ LiveE g.σ.store ty' ∧ ∃ (ty : Handle) (v : NodeE), σ₀.store.viewE? ty = some v ∧ tagOf (.e v) ≠ 7 ∧
          AtWalk L W K F Bd n y g hd ty q.regs.r13.toBitVec.toNat σ₀ ∧
          F.lr y.fe hd ty (pend W g q.regs.r13.toBitVec.toNat) σ₀ = .ok (ty', g.σ)
  mem
    | .loop g | .lam g | .nio g | .got g _ | .next g | .fin g | .whnf g => fun q => SepProp.Satisfies (RawMem W y R ra t g hd freeW q)
    | .lv g ta | .bv g ta | .sm g ta => fun q => SepProp.Satisfies (RawMem W y R ra t g hd (fun a => a ↦₆₄ BitVec.ofNat 64 ta) q)
    | .swt g _ _ => fun q => SepProp.Satisfies (LoopMem W y R ra t g free24 q)
  meas
    | .loop g => fun q => 8 * (g.args.length - q.regs.r13.toBitVec.toNat) + 7
    | .lam g => fun q => 8 * (g.args.length - q.regs.r13.toBitVec.toNat) + 6
    | .nio g => fun q => 8 * (g.args.length - q.regs.r13.toBitVec.toNat) + 5
    | .got g _ => fun q => 8 * (g.args.length - q.regs.r13.toBitVec.toNat) + 4
    | .lv g _ | .bv g _ => fun q => 8 * (g.args.length - q.regs.r13.toBitVec.toNat) + 3
    | .sm g _ => fun q => 8 * (g.args.length - q.regs.r13.toBitVec.toNat) + 2
    | .next g => fun q => 8 * (g.args.length - q.regs.r13.toBitVec.toNat) + 1
    | .fin _ => fun _ => 1
    | .whnf _ => fun _ => 1
    | .swt _ _ _ => fun _ => 0

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
