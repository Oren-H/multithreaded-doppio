import ConLecheX86Text.Version9
import ConLecheX86.Prove.F9.ClCheckCapTierLaw
import ConLecheX86.Prove.F9.PartFrontOutE
import ConLecheX86.Prove.F9.ClCheckCapAssemble
import ConLecheX86.F2.Prove.F9.TiersE

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOut FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Flush.Tiers (capTiersC CapTiersMeets)
open ConLecheX86.Prove.F9.ClCheckCap (exGD exGD_meets frontPure FrontOutT)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
section
variable [XHost] (M : CallArgs → TopModel) (TI : ∀ a, TierI (M a).I) (Bf lof : CallArgs → BitVec 64)
  (E : ∀ a, (M a).I.G → Prop)

/-- **`cap_tiers` at the capped `cl_check`'s call, one model per call, with `E` at the exit ghost**: `tiersCD`
with `E a q.g0` conjoined to `exGD`'s `Φ`, last. -/
def tiersCDE : Contract CallArgs :=
  exGD (β := fun a => FrontGhost (M a).I) capTiersC (fun a q => (TI a).tw (Wof a) (Bf a) q.σ0 q.g0)
    (fun a q => frontPure (M a).I a.b a.pb (Wof a) (Bf a) (lof a) q ∧ E a q.g0)
    (fun a q t => frontRest (M a).I (TI a) (Wof a) (Bf a) (lof a) q t)

theorem tiersCDE_meets (h : CapTiersMeets) :
    (tiersCDE M TI Bf lof E).Meets 0 (Kraken.Labels.label! "cap_tiers") :=
  exGD_meets (c := capTiersC) h _ _ _

/-- `tiersDE_pre` with the top room `X` framed through (`TierIn a = CtF a = X`). -/
theorem tiersDE_pre_x (X : SepProp) (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a) :
    FrontOutE (M a).I (E a) a.b a.pb (Wof a) (Bf a) (lof a) e ∗ X ⊢ (tiersCDE M TI Bf lof E).pre a e ∗ X :=
  tiersE_pre_x (M a).I (TI a) Bf lof (E a) X a e hS

theorem tiersDE_args (a : CallArgs) (e : MachineData) : (tiersCDE M TI Bf lof E).args a e :=
  tiersE_args (M a).I (TI a) Bf lof (E a) a e

theorem tiersDE_acc (a : CallArgs) (e : MachineData) (hS : e.regs.r14.toBitVec = Wof a)
    (hW : WrOK (Wof a) 4096) : (tiersCDE M TI Bf lof E).acc a e :=
  tiersE_acc (M a).I (TI a) Bf lof (E a) a e hS hW

theorem tiersDE_ends (a : CallArgs) (e : MachineData) (a' : Int64) (s : MachineData)
    (h : (tiersCDE M TI Bf lof E).ends a e a' s) : GiveUpAt e a' s :=
  tiersE_ends (M a).I (TI a) Bf lof (E a) a e a' s h

theorem tiersDE_post (tier : ∀ a, (M a).I.P.St → (M a).I.P.St) (TierOk : ∀ a, (M a).I.P.St → Prop)
    (Lv : ∀ a, (M a).I.P.St → (M a).I.G → (M a).I.P.Rec → Prop)
    (Xt : ∀ _ : CallArgs, BitVec 64 → BitVec 64 → SepProp)
    (TL : ∀ a, TierLaw (M a).I (TI a) (tier a) (TierOk a) (Lv a) (Xt a))
    (Tl : ∀ a, (M a).I.P.St → (M a).I.G → Prop) (a : CallArgs)
    (hT : ∀ (q : FrontGhost (M a).I), frontPure (M a).I a.b a.pb (Wof a) (Bf a) (lof a) q → E a q.g0 →
      ∀ g', (TL a).GtR (Wof a) (Bf a) q.σ0 q.g0 g' →
      (M a).I.V (Wof a) (Bf a) (tier a q.σ0) g' ⊢ ⌜Tl a (tier a q.σ0) g'⌝ ∗ (M a).I.V (Wof a) (Bf a) (tier a q.σ0) g')
    (hFp : ∀ (q : FrontGhost (M a).I), frontPure (M a).I a.b a.pb (Wof a) (Bf a) (lof a) q → E a q.g0 →
      (TL a).Fp q.σ0 q.g0)
    (e e' : MachineData) (hS : e.regs.r14.toBitVec = Wof a) :
    (tiersCDE M TI Bf lof E).post a e e' ∗ Xt a (Wof a) (Bf a) ⊢
      FrontOutT (M a).I (tier a) (TierOk a) (Lv a) (Tl a) a.b a.pb (Wof a) (Bf a) (lof a) e ∗ anyHeap :=
  tiersE_post (M a).I (TI a) Bf lof (E a) (TL a) (Tl a) a hT hFp e e' hS

end

end ConLecheX86.F2.Prove.F9.ClCheckCap
