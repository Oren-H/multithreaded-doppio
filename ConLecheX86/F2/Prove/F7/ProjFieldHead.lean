import ConLecheX86.F2.Prove.F7.ProjFieldOf
import ConLecheX86.F2.Prove.F7.ProjFieldCode
import ConLecheX86.F2.Prove.F7.PairMeets2
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.Hand.Prove.F7.DefeqLazyCuts
import ConLecheX86.Hand.Prove.F7.ProjLazyLemmas
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.Prove.F7.WcR3Aux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjFieldHead
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split peel8)

/-! ## The model's ends -/

section Model

variable {fe : EnvV} {f h c us : Nat} {σ : RState}

open ConLecheX86.F2.Prove.F7.ProjFieldOf (run_appFn run_view run_findC)

/-- The head is no constant. -/
theorem def_other {v : NodeE} (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some v) (hne : tagOf (.e v) ≠ 4) :
    projFieldDefH fe f σ = .ok (false, σ) := by
  unfold projFieldDefH
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  cases v with
  | const c us => exact absurd rfl hne
  | _ => rfl

/-- The head's name has no declaration number. -/
theorem def_w0 (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some (.const c us)) (h0 : σ.store.declOf c = 0) :
    projFieldDefH fe f σ = .ok (false, σ) := by
  unfold projFieldDefH
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_left h0]
  rfl

/-- The head's constant is no definition. -/
theorem def_nodef (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some (.const c us)) (h0 : σ.store.declOf c ≠ 0)
    (hf : ∀ cv a b, fe.findV σ.store c ≠ some (.defnInfo cv a b)) : projFieldDefH fe f σ = .ok (false, σ) := by
  unfold projFieldDefH
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_right h0, RM.bind_ok run_findC]
  cases hc : fe.findV σ.store c with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv a b => exact absurd hc (hf cv a b)
    | _ => rfl

/-- The head is a definition of the table. -/
theorem def_yes {cv : CValH} {a : Handle} {b : ConLeche.ReducibilityHint} (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some (.const c us))
    (h0 : σ.store.declOf c ≠ 0) (hf : fe.findV σ.store c = some (.defnInfo cv a b)) : projFieldDefH fe f σ = .ok (true, σ) := by
  unfold projFieldDefH
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_right h0, RM.bind_ok run_findC, hf]
  rfl

/-- The question reads only. -/
theorem def_state {v : NodeE} {r : Bool} {σ' : RState} (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some v)
    (hr : projFieldDefH fe f σ = .ok (r, σ')) : σ' = σ := by
  by_cases h4 : tagOf (.e v) = 4
  · obtain ⟨c, us, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4
    by_cases h0 : σ.store.declOf c = 0
    · rw [def_w0 hh hv h0] at hr; cases hr; rfl
    · by_cases hf : ∃ cv a b, fe.findV σ.store c = some (.defnInfo cv a b)
      · obtain ⟨cv, a, b, hf⟩ := hf
        rw [def_yes hh hv h0 hf] at hr; cases hr; rfl
      · rw [def_nodef hh hv h0 (fun cv a b h => hf ⟨cv, a, b, h⟩)] at hr; cases hr; rfl
  · rw [def_other hh hv h4] at hr; cases hr; rfl

end Model

/-! ## The contract and the cut table -/

/-- The argument of `proj_field_def`: the structure. -/
structure HeadA where
  f : Handle

/-- Its register; a live expression. -/
def HeadA.regs (σ : RState) (x : HeadA) (t : MachineData) : Prop := t.regs.rdi.toBitVec.toNat = x.f ∧ LiveE σ.store x.f

/-- The cuts; the state is the call's; `h` is the node reached on the way to the head. -/
inductive Cut where
  | entry
  | walk (h : Nat)
  | head (h : Nat)
  | no

variable [XHost] (V : KView)

/-- The model of the call. -/
abbrev Mdl (x : KArgs V HeadA) : RM Bool := projFieldDefH x.fe x.a.f

/-- The call's state but for `rax`, `r11` and the flags. -/
def Pre0 (n : Nat) (x : KArgs V HeadA) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ HeadA.regs x.σ x.a s ∧ KRep V x.fe x.x x.σ ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ KAcc V x.S x.B x.x ∧ StackArea x.lo s.regs.rsp.toBitVec

/-- The memory. -/
def Mem0 (x : KArgs V HeadA) (R : SepProp) (ra : Int64) (b : BitVec 64) : SepProp :=
  (b ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-! ## The regions -/

section Regions

end Regions

end ConLecheX86.F2.Prove.F7.ProjFieldHead
