import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.Infer.AppModel
import ConLecheX86.F2.Prove.F7.Infer.AppWantModel
import ConLecheX86.F2.Prove.F7.Infer.T1InlineK
import ConLecheX86.Hand.Prove.F7.DomMatch.Sig
import ConLecheX86.Hand.Prove.F7.InferNioMC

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

/-- The ghost of a loop cut. -/
structure G [XHost] (W : KView) where
  args : List Handle
  nd : Nat
  w : Nat
  σ : RState
  x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)
  φ : Nat

/-- The cuts of the app arm. -/
inductive Cut [XHost] (W : KView)
  | app
  | sl (g : G W)
  | st (g : G W)
  | sw (g : G W)
  | sio (g : G W)
  | siow (g : G W)
  | send (g : G W)
  | sm (g : G W) (ta : Handle)
  | sn (g : G W) (ta : Handle)
  | np (g : G W) (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (d : Nat)
  /-- `infer_body__ni_miss`: T1 has no kept type of the argument -/
  | nm (g : G W) (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp)
  /-- `infer_body__ni_call`: `infer_nio_m` is to be called: the argument is not in the lambda's case -/
  | nc (g : G W) (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp)
  /-- `infer_body__ni_lam`: the argument is a lambda without a kept type -/
  | nl (g : G W) (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp)
  | ng (g : G W) (ta : Handle)

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

/-- The buffer's cells as handles: every cell is below `2 ^ 32`, and every cell from the index `w` on (the cells
the loop reads) is a live handle. A cell below `w` (the pad cell of an odd `k`) is never read. -/
def ArgsOK (st : Store) (w : Nat) (args : List Handle) : Prop :=
  (∀ a ∈ args, a < 2 ^ 32) ∧ ∀ a ∈ args.drop w, LiveE st a

theorem ArgsOK.lt32 {st : Store} {w : Nat} {args : List Handle} (h : ArgsOK st w args) : ∀ a ∈ args, a < 2 ^ 32 :=
  h.1

theorem ArgsOK.getD {st : Store} {w : Nat} {args : List Handle} {i : Nat} (h : ArgsOK st w args) (hw : w ≤ i)
    (hi : i < args.length) : LiveE st (args.getD i 0) := by
  have hd : (args.drop w).getD (i - w) 0 = args.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
      show w + (i - w) = i by omega]
  rw [← hd]
  exact h.2 _ (getD_mem (by simp only [List.length_drop]; omega))

theorem ArgsOK.acc {st : Store} {w : Nat} {args : List Handle} {i : Nat} (h : ArgsOK st w args) :
    ∀ a ∈ accOf args w i, LiveE st a := by
  intro a ha
  unfold accOf at ha
  exact h.2 a (List.mem_of_mem_take ha)

theorem ArgsOK.ext {st st' : Store} {w : Nat} {args : List Handle} (h : ArgsOK st w args) (hx : st.Ext st') :
    ArgsOK st' w args :=
  ⟨h.1, fun a ha => (h.2 a ha).ext hx⟩

theorem ArgsOK.mono {st : Store} {w w' : Nat} {args : List Handle} (h : ArgsOK st w args) (hw : w ≤ w') :
    ArgsOK st w' args := by
  refine ⟨h.1, fun a ha => h.2 a ?_⟩
  have e : args.drop w' = (args.drop w).drop (w' - w) := by
    rw [List.drop_drop]; congr 1; omega
  rw [e] at ha
  exact List.mem_of_mem_drop ha

/-- The registers at a loop cut (both grades). -/
def LoopRegs (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (g : G W) (q : MachineData) : Prop :=
  q.regs.rbp.toBitVec = q.regs.rsp.toBitVec + BitVec.ofNat 64 (g.nd - 4 * g.args.length) ∧
    q.regs.rsp.toBitVec.toNat + g.nd = t.regs.rsp.toBitVec.toNat - 88 ∧
    q.df = false ∧ Kept t q ∧ q.regs.r14 = t.regs.r14 ∧ q.regs.r15 = t.regs.r15 ∧
    q.regs.r12.toBitVec.toNat = y.a.d ∧ EntryOK W n y t ∧
    g.nd % 16 = 0 ∧ 4 * g.args.length + 48 ≤ g.nd ∧ y.lim.toNat ≤ q.regs.rsp.toBitVec.toNat ∧
    g.w ≤ q.regs.r13.toBitVec.toNat ∧ q.regs.r13.toBitVec.toNat ≤ g.args.length ∧
    LiveE g.σ.store q.regs.rbx.toBitVec.toNat ∧ ArgsOK g.σ.store g.w g.args ∧
    KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe g.x g.σ ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x g.x ∧ y.σ.store.Ext g.σ.store ∧
    g.φ ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store g.σ.store y.x.img g.x.img ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B g.x

/-- The memory at a loop cut: the cells of the reduction state, the stack area below `rsp`, the buffer (`a24`: the
word at `-24(%rbp)`), the arm's frame and the caller's. -/
def LoopMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W)
    (a24 : BitVec 64 → SepProp) (q : MachineData) : SepProp :=
  KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim g.φ y.e ∗
    memRegion y.lo (q.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗
    (((q.regs.rbp.toBitVec - 48#64) ↦₆₄ BitVec.ofNat 64 g.nd) ∗ ((q.regs.rbp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 g.w) ∗
      ((q.regs.rbp.toBitVec - 32#64) ↦₆₄ BitVec.ofNat 64 g.args.length) ∗ a24 (q.regs.rbp.toBitVec - 24#64) ∗
      memRegion (q.regs.rbp.toBitVec - 16#64) 8 ∗ memRegion (q.regs.rbp.toBitVec - 8#64) 8 ∗
      X86WP.Heap.pointsToWords32 q.regs.rbp.toBitVec (g.args.map (BitVec.ofNat 32)) ∗
      memRegion q.regs.rsp.toBitVec (g.nd - 48 - 4 * g.args.length)) ∗
    (BFrame ra t ∗ R)

/-- The memory at `sm`: `LoopMem` with the argument's type `ta` at `-16(%rbp)`. -/
def LoopMemT (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W)
    (ta : Nat) (q : MachineData) : SepProp :=
  KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim g.φ y.e ∗
    memRegion y.lo (q.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗
    (((q.regs.rbp.toBitVec - 48#64) ↦₆₄ BitVec.ofNat 64 g.nd) ∗ ((q.regs.rbp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 g.w) ∗
      ((q.regs.rbp.toBitVec - 32#64) ↦₆₄ BitVec.ofNat 64 g.args.length) ∗ memRegion (q.regs.rbp.toBitVec - 24#64) 8 ∗
      ((q.regs.rbp.toBitVec - 16#64) ↦₆₄ BitVec.ofNat 64 ta) ∗ memRegion (q.regs.rbp.toBitVec - 8#64) 8 ∗
      X86WP.Heap.pointsToWords32 q.regs.rbp.toBitVec (g.args.map (BitVec.ofNat 32)) ∗
      memRegion q.regs.rsp.toBitVec (g.nd - 48 - 4 * g.args.length)) ∗
    (BFrame ra t ∗ R)

/-- The memory at `np`: the knot's cells, words (`S_FUEL` stepped) and the stack area below a call's return slot
as `kr_type_get`'s cells of the ghost `a` beside `Fr` (`T1At`), the return slot, the arm's frame and the caller's. -/
def LoopMemN (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (q : MachineData) : SepProp :=
  (ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr) ∗ memRegion (q.regs.rsp.toBitVec - 8#64) 8 ∗
    (((q.regs.rbp.toBitVec - 48#64) ↦₆₄ BitVec.ofNat 64 g.nd) ∗ ((q.regs.rbp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 g.w) ∗
      ((q.regs.rbp.toBitVec - 32#64) ↦₆₄ BitVec.ofNat 64 g.args.length) ∗ memRegion (q.regs.rbp.toBitVec - 24#64) 8 ∗
      memRegion (q.regs.rbp.toBitVec - 16#64) 8 ∗ memRegion (q.regs.rbp.toBitVec - 8#64) 8 ∗
      X86WP.Heap.pointsToWords32 q.regs.rbp.toBitVec (g.args.map (BitVec.ofNat 32)) ∗
      memRegion q.regs.rsp.toBitVec (g.nd - 48 - 4 * g.args.length)) ∗
    (BFrame ra t ∗ R)

/-- A callee's ghost: the arm's entry ghost at the current image, model state and fuel, the callee's arguments. -/
abbrev kargs {β : Type} (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ : RState) (φ : Nat)
    (a : β) : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) β :=
  ⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, a⟩

/-- The free word at `-24(%rbp)`. -/
def free24 (a : BitVec 64) : SepProp := memRegion a 8

abbrev pend (g : G W) (i : Nat) : Array Handle := (accOf g.args g.w i).toArray

/-- The full grade's spine walk of `infer_body`'s model (`inferBodyWHF2`): the lambda's case with the lasting kept type,
the put of the kept tables and the body with a wanted type. -/
noncomputable abbrev spW (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) :
    Handle → Array Handle → List Handle → RM Handle :=
  inferSpineWHF2 (!y.e) (keptTypeH y.e) (putUMF2 L y.fe y.e .infer)
    (fun d W a => inferLamWHF2 (K y.fe n y.e) d W a) (K y.fe n y.e) y.fe y.a.d

/-- The argument `a` at the domain `dom` is not in the lambda's case. -/
abbrev NotLamCase (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (dom a : Handle) (σ : RState) : Prop :=
  caseH (!y.e) (keptTypeH y.e) dom a σ = .ok (false, σ)

section SpW
variable {L W K} {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD}

theorem spW_nil (ty : Handle) (acc : Array Handle) (σ : RState) :
    spW L W K n y ty acc [] σ = instListRevHF2 ty acc 0 σ := spineW_nil _ _ _ _ _ _ _ ty acc σ

theorem spW_pi_hit {ty dom body a ta : Handle} {acc : Array Handle} {rest : List Handle} {σ σ₁ : RState}
    (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : NotLamCase W y dom a σ)
    (h1 : (K y.fe n y.e).infer y.a.d a σ = .ok (ta, σ₁)) (hm : domMatchSl σ₁.store dom acc ta = true) :
    spW L W K n y ty acc (a :: rest) σ = spW L W K n y body (acc.push a) rest σ₁ :=
  spineW_pi_hit _ _ _ _ _ _ _ hv hc h1 hm

theorem spW_npi {ty a ty' w dom body ta : Handle} {v : NodeE} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ σ₄ : RState} (hv : σ.store.viewE? ty = some v) (hnp : tagOf (.e v) ≠ 7)
    (h1 : instListRevHF2 ty acc 0 σ = .ok (ty', σ₁)) (h2 : (K y.fe n y.e).whnf y.a.d ty' σ₁ = .ok (w, σ₂))
    (hw : σ₂.store.viewE? w = some (.forallE dom body)) (h3 : (K y.fe n y.e).infer y.a.d a σ₂ = .ok (ta, σ₃))
    (h4 : defeqArgH (K y.fe n y.e) y.fe y.a.d a ta dom σ₃ = .ok (true, σ₄)) :
    spW L W K n y ty acc (a :: rest) σ = spW L W K n y body #[a] rest σ₄ :=
  spineW_npi _ _ _ _ _ _ _ hv hnp h1 h2 hw h3 h4

theorem spW_lam_same {ty dom body a dom' : Handle} {acc : Array Handle} {rest : List Handle} {σ σ₁ σ₂ σ₃ : RState}
    (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH (!y.e) (keptTypeH y.e) dom a σ = .ok (true, σ))
    (h1 : instListRevHF2 dom acc 0 σ = .ok (dom', σ₁))
    (h2 : inferLamWHF2 (K y.fe n y.e) y.a.d dom' a σ₁ = .ok ((dom', false), σ₂))
    (h3 : putUMF2 L y.fe y.e .infer a dom' σ₂ = .ok ((), σ₃)) :
    spW L W K n y ty acc (a :: rest) σ = spW L W K n y body (acc.push a) rest σ₃ :=
  spineW_lam_same _ _ _ _ _ _ _ hv hc h1 h2 h3

theorem spW_lam_acc {ty dom body a dom' : Handle} {acc : Array Handle} {rest : List Handle} {σ σ₁ σ₂ : RState}
    (hv : σ.store.viewE? ty = some (.forallE dom body)) (hc : caseH (!y.e) (keptTypeH y.e) dom a σ = .ok (true, σ))
    (h1 : instListRevHF2 dom acc 0 σ = .ok (dom', σ₁))
    (h2 : inferLamWHF2 (K y.fe n y.e) y.a.d dom' a σ₁ = .ok ((dom', true), σ₂)) :
    spW L W K n y ty acc (a :: rest) σ = spW L W K n y body (acc.push a) rest σ₂ :=
  spineW_lam_acc _ _ _ _ _ _ _ hv hc h1 h2

theorem spW_lam_other {ty dom body a dom' ta : Handle} {b : Bool} {acc : Array Handle} {rest : List Handle}
    {σ σ₁ σ₂ σ₃ σ₄ : RState} (hv : σ.store.viewE? ty = some (.forallE dom body))
    (hc : caseH (!y.e) (keptTypeH y.e) dom a σ = .ok (true, σ)) (h1 : instListRevHF2 dom acc 0 σ = .ok (dom', σ₁))
    (h2 : inferLamWHF2 (K y.fe n y.e) y.a.d dom' a σ₁ = .ok ((ta, b), σ₂)) (hne : ta ≠ dom')
    (h3 : putUMF2 L y.fe y.e .infer a ta σ₂ = .ok ((), σ₃))
    (h4 : defeqArgH (K y.fe n y.e) y.fe y.a.d a ta dom' σ₃ = .ok (true, σ₄)) :
    spW L W K n y ty acc (a :: rest) σ = spW L W K n y body (acc.push a) rest σ₄ :=
  spineW_lam_other _ _ _ _ _ _ _ hv hc h1 h2 hne h3 h4

end SpW

/-- The facts at `sm`: the loop's registers, and the argument `args[i]` inferred from the model state `σ₀` of the
loop head to the ghost's state with type `ta`. Nothing is known of the domain match. -/
def MatchPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (g : G W) (ta : Handle)
    (q : MachineData) : Prop :=
  LoopRegs W n y t g q ∧ y.a.f = false ∧ q.regs.r13.toBitVec.toNat < g.args.length ∧
    ConLecheX86.Prove.F7.LiveE g.σ.store ta ∧
    ∃ dom body : Handle, ∃ σ₀ : RState, σ₀.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body) ∧
      g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body) ∧
      bodyM L K n y.a y.fe y.e y.σ = spW L W K n y q.regs.rbx.toBitVec.toNat
        (pend W g q.regs.r13.toBitVec.toNat) (g.args.drop q.regs.r13.toBitVec.toNat) σ₀ ∧
      NotLamCase W y dom (g.args.getD q.regs.r13.toBitVec.toNat 0) σ₀ ∧
      (K y.fe n y.e).infer y.a.d (g.args.getD q.regs.r13.toBitVec.toNat 0) σ₀ = .ok (ta, g.σ)

/-- At `sm`, a domain that is a bound variable has no match: the loop reaches `sm` from its bound-variable arm only
when the index is out of the range or the entry is not the argument's type. -/
def BvarMiss (g : G W) (ta : Handle) (q : MachineData) : Prop :=
  ∀ dom body c : Handle, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body) →
    g.σ.store.viewE? dom = some (.bvar c) →
      domMatchSl g.σ.store dom (pend W g q.regs.r13.toBitVec.toNat) ta = false

/-- The facts at `sn` (reached from a match and from `sm`): the loop's registers with `rbx` the `∀` and `r13` the
argument's place, and the model's spine already one step on, at the `∀`'s body and the ghost's state. -/
def NextPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (g : G W)
    (q : MachineData) : Prop :=
  LoopRegs W n y t g q ∧ y.a.f = false ∧ q.regs.r13.toBitVec.toNat < g.args.length ∧
    ∃ dom body : Handle, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body) ∧
      bodyM L K n y.a y.fe y.e y.σ = spW L W K n y body
        (pend W g (q.regs.r13.toBitVec.toNat + 1)) (g.args.drop (q.regs.r13.toBitVec.toNat + 1)) g.σ

/-- The facts at `np` after `d` probes of T1M: the step's facts at the ghost `g` (the state before the argument's
inference; `S_FUEL` stepped from `g.φ`), the `∀` at `rbx`, the argument in `rdi`, and `infer_nio__probe`'s facts
(`ProbePreN`) at the callee's ghost `kargs W y g.x g.σ g.φ ⟨arg, false, d⟩` with the stack area below a call's
return slot. -/
def NioPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (g : G W)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (d : Nat) (q : MachineData) : Prop :=
  LoopRegs W n y t g q ∧ y.a.f = false ∧
    bodyM L K n y.a y.fe y.e y.σ = spW L W K n y q.regs.rbx.toBitVec.toNat
      (pend W g q.regs.r13.toBitVec.toNat) (g.args.drop q.regs.r13.toBitVec.toNat) g.σ ∧
    q.regs.r13.toBitVec.toNat < g.args.length ∧
    (∃ dom body : Handle, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body)) ∧
    1 ≤ g.φ ∧ y.e = false ∧ q.regs.rdi.toBitVec.toNat = g.args.getD q.regs.r13.toBitVec.toNat 0 ∧
    ConLecheX86.Hand.Prove.F7.InferNioM.T1At (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT
      (kargs W y g.x g.σ g.φ (⟨g.args.getD q.regs.r13.toBitVec.toNat 0, false, y.a.d⟩ : HFD))
      (q.regs.rsp.toBitVec - 8#64) a Fr ∧
    ConLecheX86.F2.Prove.Kept.smallU a.us (g.args.getD q.regs.r13.toBitVec.toNat 0) = true ∧
    q.regs.rcx.toBitVec = a.t1.base ∧
    q.regs.rax.toBitVec.toNat = 8 * (ConLecheX86.F2.Prove.Kept.SX a.t1).walk
      ((ConLecheX86.F2.Prove.Kept.SX a.t1).home (g.args.getD q.regs.r13.toBitVec.toNat 0)) d ∧
    d < (ConLecheX86.F2.Prove.Kept.SX a.t1).n ∧
    (ConLecheX86.F2.Prove.Kept.SX a.t1).findAux (g.args.getD q.regs.r13.toBitVec.toNat 0)
        ((ConLecheX86.F2.Prove.Kept.SX a.t1).n - d) d =
      (ConLecheX86.F2.Prove.Kept.SX a.t1).find (g.args.getD q.regs.r13.toBitVec.toNat 0) ∧
    (∀ e, e < d → (ConLecheX86.F2.Prove.Kept.SX a.t1).slot
      ((ConLecheX86.F2.Prove.Kept.SX a.t1).walk
        ((ConLecheX86.F2.Prove.Kept.SX a.t1).home (g.args.getD q.regs.r13.toBitVec.toNat 0)) e) ≠ 0#64) ∧
    ConLecheX86.F2.Prove.F7.Infer.Entry.KeptRead a (g.args.getD q.regs.r13.toBitVec.toNat 0) g.σ

/-- The facts at `nm`, `nc` and `nl`: T1's plain read of the argument is `0` (`g` the state before the argument's
inference, `S_FUEL` stepped from `g.φ`), the `∀` at `rbx`, the argument in `rdi`. -/
def MissPreN (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (g : G W)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (q : MachineData) : Prop :=
  LoopRegs W n y t g q ∧ y.a.f = false ∧
    bodyM L K n y.a y.fe y.e y.σ = spW L W K n y q.regs.rbx.toBitVec.toNat
      (pend W g q.regs.r13.toBitVec.toNat) (g.args.drop q.regs.r13.toBitVec.toNat) g.σ ∧
    q.regs.r13.toBitVec.toNat < g.args.length ∧ 1 ≤ g.φ ∧ y.e = false ∧
    q.regs.rdi.toBitVec.toNat = g.args.getD q.regs.r13.toBitVec.toNat 0 ∧
    ConLecheX86.Hand.Prove.F7.InferNioM.T1At (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT
      (kargs W y g.x g.σ g.φ (⟨g.args.getD q.regs.r13.toBitVec.toNat 0, false, y.a.d⟩ : HFD))
      (q.regs.rsp.toBitVec - 8#64) a Fr ∧
    ConLecheX86.F2.Prove.Kept.TypeGet.plain a = 0 ∧
    keptTypeH false (g.args.getD q.regs.r13.toBitVec.toNat 0) g.σ = .ok (none, g.σ)

def cuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) :
    Cuts (Cut W) where
  lab
    | .app => "infer_body__app"
    | .sl _ => "infer_body__sloop"
    | .st _ => "infer_body__sstep"
    | .sw _ => "infer_body__swhnf"
    | .sio _ => "infer_body__sio"
    | .siow _ => "infer_body__siow"
    | .send _ => "infer_body__send"
    | .sm _ _ => "infer_body__ni_sm"
    | .sn _ _ => "infer_body__snext"
    | .np .. => "infer_body__ni_probe"
    | .nm .. => "infer_body__ni_miss"
    | .nc .. => "infer_body__ni_call"
    | .nl .. => "infer_body__ni_lam"
    | .ng _ _ => "infer_body__ni_got"
  pre
    | .app => fun q => ArmPre W n y t v q
    | .sl g => fun q => LoopRegs W n y t g q ∧ y.a.f = false ∧
        bodyM L K n y.a y.fe y.e y.σ = spW L W K n y q.regs.rbx.toBitVec.toNat
          (pend W g q.regs.r13.toBitVec.toNat) (g.args.drop q.regs.r13.toBitVec.toNat) g.σ
    | .st g => fun q => (LoopRegs W n y t g q ∧ y.a.f = false ∧
        bodyM L K n y.a y.fe y.e y.σ = spW L W K n y q.regs.rbx.toBitVec.toNat
          (pend W g q.regs.r13.toBitVec.toNat) (g.args.drop q.regs.r13.toBitVec.toNat) g.σ) ∧
        q.regs.r13.toBitVec.toNat < g.args.length
    | .sw g => fun q => LoopRegs W n y t g q ∧ y.a.f = false ∧
        bodyM L K n y.a y.fe y.e y.σ = spW L W K n y q.regs.rbx.toBitVec.toNat
          (pend W g q.regs.r13.toBitVec.toNat) (g.args.drop q.regs.r13.toBitVec.toNat) g.σ ∧
        q.regs.r13.toBitVec.toNat < g.args.length ∧
        ∃ v, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some v ∧ tagOf (.e v) ≠ 7
    | .sio g => fun q => LoopRegs W n y t g q ∧ y.a.f = true ∧
        bodyM L K n y.a y.fe y.e y.σ = inferSpineIOHF2 (K y.fe n y.e) y.a.d q.regs.rbx.toBitVec.toNat
          (pend W g q.regs.r13.toBitVec.toNat) (g.args.drop q.regs.r13.toBitVec.toNat) g.σ
    | .siow g => fun q => LoopRegs W n y t g q ∧ y.a.f = true ∧
        bodyM L K n y.a y.fe y.e y.σ = inferSpineIOHF2 (K y.fe n y.e) y.a.d q.regs.rbx.toBitVec.toNat
          (pend W g q.regs.r13.toBitVec.toNat) (g.args.drop q.regs.r13.toBitVec.toNat) g.σ ∧
        q.regs.r13.toBitVec.toNat < g.args.length ∧
        ∃ v, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some v ∧ tagOf (.e v) ≠ 7
    | .send g => fun q => LoopRegs W n y t g q ∧ q.regs.r13.toBitVec.toNat = g.args.length ∧
        bodyM L K n y.a y.fe y.e y.σ = instListRevHF2 q.regs.rbx.toBitVec.toNat (pend W g q.regs.r13.toBitVec.toNat) 0 g.σ
    | .sm g ta => fun q => MatchPre L W K n y t g ta q ∧ BvarMiss W g ta q
    | .sn g _ => fun q => NextPre L W K n y t g q
    | .np g a Fr d => fun q => NioPre L W K probeT n y t g a Fr d q
    | .nm g a Fr => fun q => MissPreN L W K probeT n y t g a Fr q ∧
        ∃ dom body : Handle, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body)
    | .nc g a Fr => fun q => MissPreN L W K probeT n y t g a Fr q ∧ q.regs.rdx.toBitVec.toNat = y.a.d ∧
        ∃ dom body : Handle, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body) ∧
          NotLamCase W y dom (g.args.getD q.regs.r13.toBitVec.toNat 0) g.σ
    | .nl g a Fr => fun q => MissPreN L W K probeT n y t g a Fr q ∧ q.regs.rdx.toBitVec.toNat = y.a.d ∧
        (∃ dom body : Handle, g.σ.store.viewE? q.regs.rbx.toBitVec.toNat = some (.forallE dom body)) ∧
        ∃ ty b : Handle, g.σ.store.viewE? (g.args.getD q.regs.r13.toBitVec.toNat 0) = some (.lam ty b)
    | .ng g ta => fun q => MatchPre L W K n y t g ta q ∧ q.regs.rax.toBitVec.toNat = ta
  mem
    | .app => fun _ => SepProp.Satisfies (ArmMem W y R ra t)
    | .sl g => fun q => SepProp.Satisfies (LoopMem W y R ra t g free24 q)
    | .st g => fun q => SepProp.Satisfies (LoopMem W y R ra t g free24 q)
    | .sw g => fun q => SepProp.Satisfies (LoopMem W y R ra t g free24 q)
    | .sio g => fun q => SepProp.Satisfies (LoopMem W y R ra t g free24 q)
    | .siow g => fun q => SepProp.Satisfies (LoopMem W y R ra t g free24 q)
    | .send g => fun q => SepProp.Satisfies (LoopMem W y R ra t g free24 q)
    | .sm g ta => fun q => SepProp.Satisfies (LoopMemT W y R ra t g ta q)
    | .sn g _ => fun q => SepProp.Satisfies (LoopMem W y R ra t g free24 q)
    | .np g a Fr _ => fun q => SepProp.Satisfies (LoopMemN W y R ra t g a Fr q)
    | .nm g a Fr => fun q => SepProp.Satisfies (LoopMemN W y R ra t g a Fr q)
    | .nc g a Fr => fun q => SepProp.Satisfies (LoopMemN W y R ra t g a Fr q)
    | .nl g a Fr => fun q => SepProp.Satisfies (LoopMemN W y R ra t g a Fr q)
    | .ng g _ => fun q => SepProp.Satisfies (LoopMem W y R ra t g free24 q)
  meas
    | .app => fun _ => 2 ^ 72
    | .sl g => fun q => 4294967296 * (4 * (g.args.length - q.regs.r13.toBitVec.toNat) + 4)
    | .st g => fun q => 4294967296 * (4 * (g.args.length - q.regs.r13.toBitVec.toNat) + 3)
    | .sw g => fun q => 4294967296 * (4 * (g.args.length - q.regs.r13.toBitVec.toNat) + 2)
    | .sio g => fun q => 4294967296 * (4 * (g.args.length - q.regs.r13.toBitVec.toNat) + 3)
    | .siow g => fun q => 4294967296 * (4 * (g.args.length - q.regs.r13.toBitVec.toNat) + 2)
    | .send _ => fun _ => 0
    | .sm g _ => fun q => 4294967296 * (4 * (g.args.length - q.regs.r13.toBitVec.toNat) + 1)
    | .sn g _ => fun q => 4294967296 * (4 * (g.args.length - q.regs.r13.toBitVec.toNat))
    | .np g a _ d => fun q => 4294967296 * (4 * (g.args.length - q.regs.r13.toBitVec.toNat) + 2) + 4 +
        ((ConLecheX86.F2.Prove.Kept.SX a.t1).n - d)
    | .nm g _ _ => fun q => 4294967296 * (4 * (g.args.length - q.regs.r13.toBitVec.toNat) + 2) + 3
    | .nl g _ _ => fun q => 4294967296 * (4 * (g.args.length - q.regs.r13.toBitVec.toNat) + 2) + 2
    | .nc g _ _ => fun q => 4294967296 * (4 * (g.args.length - q.regs.r13.toBitVec.toNat) + 2) + 1
    | .ng g _ => fun q => 4294967296 * (4 * (g.args.length - q.regs.r13.toBitVec.toNat) + 2)

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
