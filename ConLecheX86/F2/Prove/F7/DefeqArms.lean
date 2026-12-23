import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.DefeqArms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Arm
noncomputable section
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Arm

/-! ## The model of `defeq_binders` on two binder nodes -/

/-- `defeq_binders(a, b, d)`: M3c's `defeqBindersH` on the two binder nodes of the same kind (its pre). -/
def bindersM (k : KnotH) (d a b : Nat) : RM Bool := do
  match ← viewE a, ← viewE b with
  | .forallE t₁ b₁, .forallE t₂ b₂ => defeqBindersHF2 k false bindersFuel d #[] t₁ b₁ t₂ b₂
  | .lam t₁ b₁, .lam t₂ b₂ => defeqBindersHF2 k true bindersFuel d #[] t₁ b₁ t₂ b₂
  | _, _ => throw .exhausted

/-! ## The answers -/

/-- A register holds the spine head of `a` in the state `σ`: the head `appFnS` finds, a live node. -/
def HeadR (σ : RState) (a : Handle) (r : BitVec 64) : Prop :=
  ∃ h, Red.appFnS σ.store a = some h ∧ r.toNat = h ∧ LiveE σ.store h

/-- A spine head stays the head when the store grows. -/
theorem appFnS_extH {σ σ' : RState} (hx : σ.store.Ext σ'.store) :
    ∀ (h : Handle) {f : Handle}, Red.appFnS σ.store h = some f → Red.appFnS σ'.store h = some f := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro f hf
    cases hv : σ.store.viewE? h with
    | none => rw [Red.appFnS, hv] at hf; cases hf
    | some v =>
      have hv' := hx.viewE? hv
      by_cases hav : ∃ g a, v = .app g a
      · obtain ⟨g, a, rfl⟩ := hav
        by_cases hgh : g < h
        · rw [Red.appFnS, hv] at hf; simp only [hgh, ite_true] at hf
          rw [Red.appFnS, hv']; simp only [hgh, ite_true]
          exact ih g hgh hf
        · rw [Red.appFnS, hv] at hf; simp only [hgh, ite_false] at hf; cases hf
      · have hna : ∀ g a, v ≠ .app g a := fun g a he => hav ⟨g, a, he⟩
        have e1 : Red.appFnS σ.store h = some h := by
          rw [Red.appFnS, hv]; cases v <;> first | rfl | exact absurd rfl (hna _ _)
        have e2 : Red.appFnS σ'.store h = some h := by
          rw [Red.appFnS, hv']; cases v <;> first | rfl | exact absurd rfl (hna _ _)
        rw [e1] at hf; rw [e2]; exact hf

/-- A head read stays when the store grows. -/
theorem HeadR.ext {σ σ' : RState} {a : Handle} {r : BitVec 64} (hx : σ.store.Ext σ'.store) (h : HeadR σ a r) :
    HeadR σ' a r := by
  obtain ⟨h0, hf, hr, hl⟩ := h
  exact ⟨h0, appFnS_extH hx _ hf, hr, ConLecheX86.Prove.F7.LiveE.ext hx hl⟩

/-- A register holds 0 or the spine head of `a` in the state `σ` (0 is no expression handle). -/
def HeadZ (σ : RState) (a : Handle) (r : BitVec 64) : Prop :=
  r = 0#64 ∨ HeadR σ a r

/-- A held head or 0 stays when the store grows. -/
theorem HeadZ.ext {σ σ' : RState} {a : Handle} {r : BitVec 64} (hx : σ.store.Ext σ'.store) (h : HeadZ σ a r) :
    HeadZ σ' a r :=
  h.imp id (HeadR.ext hx)

/-- `lazy_delta`'s answer: a verdict in `rax`, or `rax = 2` and the pair `a`, `b` in `rdi`, `rdx`, with `r8` the spine head of `a` and `r9` that of `b`
(`lazy_delta__stop` loads them from the step's slots 0 and 8). -/
def resLazyH (v : LazyResH) (σ' : RState) (s : MachineData) : Prop :=
  match v with
  | .verdict b => s.regs.rax.toBitVec.toNat = b.toNat
  | .unknown a b => s.regs.rax.toBitVec.toNat = 2 ∧ s.regs.rdi.toBitVec.toNat = a ∧ s.regs.rdx.toBitVec.toNat = b ∧ a < 2 ^ 32 ∧
      b < 2 ^ 32 ∧ LiveE σ'.store a ∧ LiveE σ'.store b ∧ HeadR σ' a s.regs.r8.toBitVec ∧
      HeadR σ' b s.regs.r9.toBitVec

/-! ## The arguments of `defeq_list` and `lazy_delta_proj` -/

/-! ## The nine contracts -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

def quickC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := ConLecheX86.Prove.F7.Arm.resOB } (fun x fe e => quickDefEqHF2 (K fe n e) x.d x.a x.b) n

/-- **`defeq_offset`**: M3c's `defeqOffsetH`. -/
def offsetC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := ConLecheX86.Prove.F7.Arm.resOB } (fun x fe e => defeqOffsetHF2 (K fe n e) fe x.d x.a x.b) n

/-- **`defeq_list`**: M3a's `defEqListH` on the two buffers (caller-owned cells, given back unchanged). -/
def listC (n : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.Arm.LArgs) :=
  rmC V { regs := ConLecheX86.Prove.F7.Arm.LArgs.regs, res := resB,
          xcells := fun x => ConLecheX86.Prove.Store.pointsToWords32 x.pa x.as ∗
            ConLecheX86.Prove.Store.pointsToWords32 x.pb x.bs,
          xacc := fun x => RdOK x.pa (4 * x.as.length) ∧ RdOK x.pb (4 * x.bs.length) }
    (fun x fe e => defEqListH fe e (K fe n e) x.d (x.as.map BitVec.toNat) (x.bs.map BitVec.toNat)) n

/-- **`defeq_spine`**: M3c's `defeqSpineH`. -/
def spineC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := resB } (fun x fe e => defeqSpineHF2 e (K fe n e) fe x.d x.a x.b) n

/-- **`defeq_binders`**: `bindersM` (M3c's `defeqBindersH` on the two binder nodes of one kind). -/
def bindersC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := fun σ x t => HHD.regs σ x t ∧ ConLecheX86.Prove.F7.Arm.SameBinder σ.store x.a x.b, res := resB }
    (fun x fe e => bindersM (K fe n e) x.d x.a x.b) n

def stepC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := ConLecheX86.Prove.F7.Arm.resStep } (fun x fe e => lazyDeltaStepFHF2 e (K fe n e) fe x.d x.a x.b) n

def lazyC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := fun σ x t => HHD.regs σ x t ∧ HeadZ σ x.a t.regs.rcx.toBitVec ∧ HeadZ σ x.b t.regs.r8.toBitVec,
          res := resLazyH }
    (fun x fe e => lazyDeltaReductionGHF2 e (K fe n e) fe (lazyDeltaStepFHF2 e (K fe n e) fe) x.d defeqLoopFuel x.a x.b) n

def projC (n : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.Arm.PArgs) :=
  rmC V { regs := ConLecheX86.Prove.F7.Arm.PArgs.regs, res := resB }
    (fun x fe e => lazyDeltaProjReductionGHF2 (K fe n e) fe (lazyDeltaStepFHF2 e (K fe n e) fe) x.d x.sn x.i
      defeqLoopFuel x.a x.b) n

def pairC (n : Nat) : Contract (KArgs V HHD) :=
  rmC V { regs := HHD.regs, res := resB }
    (fun x fe e => defeqProjPairGHF2 (K fe n e) fe (lazyDeltaStepFHF2 e (K fe n e) fe) x.d x.a x.b) n

end
end ConLecheX86.F2.Prove.F7.Arm
