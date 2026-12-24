import ConLecheX86.Prove.F9.ClCheckCapAssemble
import ConLecheX86.F2.Prove.F9.TiersE

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOut FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Flush.Tiers (capTiersZC CapTiersZMeets)
open ConLecheX86.Prove.F9.ClCheckCap (exGD exGD_meets frontPure FrontOutT)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
section
variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

variable [XHost] (M : CallArgs → TopModel) (TI : ∀ a, TierI (M a).I)
  {Xt : ∀ _ : CallArgs, BitVec 64 → BitVec 64 → SepProp}
  {XtO : ∀ a : CallArgs, BitVec 64 → BitVec 64 → (M a).I.P.St → (M a).I.G → SepProp}
  (AI : ∀ a, ArenaI (M a).I (TI a) (Xt a) (XtO a)) (Bf lof : CallArgs → BitVec 64)
  (E : ∀ a, (M a).I.G → Prop)

/-- **`cap_tiers` at the capped `cl_check`'s call, one model per call, with `E` at the exit ghost**: `tiersCE` at the
call's own model. -/
def tiersCDE : Contract CallArgs :=
  exGD (β := fun a => FrontGhost (M a).I × List (BitVec 32)) capTiersZC
    (fun a q => argsZ (TI a) (AI a).us (Wof a) (Bf a) q.1.σ0 q.1.g0 q.2)
    (fun a q => (frontPure (M a).I a.b a.pb (Wof a) (Bf a) (lof a) q.1 ∧ E a q.1.g0) ∧
      ((AI a).us q.1.g0 ++ q.2).length = (AI a).n ∧ ((TI a).tw (Wof a) (Bf a) q.1.σ0 q.1.g0).P = (TI a).topOf q.1.σ0 ∧
      (((TI a).tw (Wof a) (Bf a) q.1.σ0 q.1.g0).small ≠ 0 → ConLecheX86.F2.Flush.Tiers.scrBase ((TI a).tw (Wof a) (Bf a) q.1.σ0 q.1.g0).P ≤ ((TI a).tw (Wof a) (Bf a) q.1.σ0 q.1.g0).A → ((TI a).tw (Wof a) (Bf a) q.1.σ0 q.1.g0).P + 1 < (AI a).n))
    (fun a q t => frontRestZ (M a).I (TI a) (AI a) (Wof a) (Bf a) (lof a) q t)

theorem tiersCDE_meets (h : CapTiersZMeets) :
    (tiersCDE M TI AI Bf lof E).Meets 0 (Kraken.Labels.label! ConLecheX86.F2.Flush.Tiers.tiersLab) :=
  exGD_meets (c := capTiersZC) h _ _ _

theorem tiersDE_pre (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a)
    (hB : e.regs.r15.toBitVec = Bf a) :
    FrontOutE (M a).I (E a) a.b a.pb (Wof a) (Bf a) (lof a) e ∗ Xt a (Wof a) (Bf a) ⊢
      (tiersCDE M TI AI Bf lof E).pre a e ∗ emp :=
  tiersE_pre (M a).I (TI a) (AI a) Bf lof (E a) a e hS hB

theorem tiersDE_args (a : CallArgs) (e : MachineData) : (tiersCDE M TI AI Bf lof E).args a e :=
  tiersE_args (M a).I (TI a) (AI a) Bf lof (E a) a e

theorem tiersDE_acc (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a)
    (hB : e.regs.r15.toBitVec = Bf a) (hW : WrOK (Wof a) 4096) (hA : WrOK (Bf a) (4 * (AI a).n)) :
    (tiersCDE M TI AI Bf lof E).acc a e :=
  tiersE_acc (M a).I (TI a) (AI a) Bf lof (E a) a e hS hB hW hA

theorem tiersDE_ends (a : CallArgs) (e : MachineData) (a' : Int64) (s : MachineData)
    (h : (tiersCDE M TI AI Bf lof E).ends a e a' s) : GiveUpAt e a' s :=
  tiersE_ends (M a).I (TI a) (AI a) Bf lof (E a) a e a' s h

theorem tiersDE_post (tier : ∀ a, (M a).I.P.St → (M a).I.P.St) (TierOk : ∀ a, (M a).I.P.St → Prop)
    (Lv : ∀ a, (M a).I.P.St → (M a).I.G → (M a).I.P.Rec → Prop)
    (TL : ∀ a, TierLaw (M a).I (TI a) (tier a) (TierOk a) (Lv a) (XtO a))
    (Tl : ∀ a, (M a).I.P.St → (M a).I.G → Prop) (a : CallArgs)
    (hE : ∀ σ g g1 rs, (M a).I.P.front a.b a.pb = .ok (σ, rs) → (AI a).Same σ g g1 → E a g → E a g1)
    (hT : ∀ (q : FrontGhost (M a).I), frontPure (M a).I a.b a.pb (Wof a) (Bf a) (lof a) q → E a q.g0 →
      ∀ g', (TL a).GtR (Wof a) (Bf a) q.σ0 q.g0 g' →
      (M a).I.V (Wof a) (Bf a) (tier a q.σ0) g' ⊢ ⌜Tl a (tier a q.σ0) g'⌝ ∗ (M a).I.V (Wof a) (Bf a) (tier a q.σ0) g')
    (hFp : ∀ (q : FrontGhost (M a).I), frontPure (M a).I a.b a.pb (Wof a) (Bf a) (lof a) q → E a q.g0 →
      (TL a).Fp q.σ0 q.g0)
    (e e' : MachineData) (hS : e.regs.r14.toBitVec = Wof a) (hB : e.regs.r15.toBitVec = Bf a) :
    (tiersCDE M TI AI Bf lof E).post a e e' ∗ emp ⊢
      FrontOutT (M a).I (tier a) (TierOk a) (Lv a) (Tl a) a.b a.pb (Wof a) (Bf a) (lof a) e ∗ anyHeap :=
  tiersE_post (M a).I (TI a) (AI a) Bf lof (E a) (TL a) (Tl a) a hE hT hFp e e' hS hB

end

end ConLecheX86.F2.Prove.F9.ClCheckCap
