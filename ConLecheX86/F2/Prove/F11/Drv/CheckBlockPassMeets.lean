import ConLecheX86.Prove.F11.Drv.CheckBlockPassR4
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR5
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR6
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR7
import ConLecheX86.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.F2.Prove.F11.Drv.PassMonoPL
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassR4
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassR5
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassR6
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassR7
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassR8
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassR9
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassR10

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.Pass
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.Pass
open_if_ns ConLecheX86.F2.Prove.F11.Drv

open ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlockPassCode

variable [XHost] (T : TierI)

/-! ## The assembly -/

theorem ib_check_block_pass_meets_K {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_pass k)
    (nd ni nc nn nk np ns na : Nat)
    (hle : 48 + ni ≤ nd ∧ 64 + (96 + nc) ≤ nd ∧ 48 + nn ≤ nd ∧ nk + 144 ≤ nd ∧ 48 + np ≤ nd ∧ ns + 112 ≤ nd ∧
      na ≤ nd)
    (FA : FlagsView) (hFA : FACopy FA) (L : Leaf.EnvLink T.V)
    (hci : (ciIC T FA ni).Meets 0 (Kraken.Labels.label! "ib_check_inds"))
    (hct : (G2.ctorsC T nc).Meets 0 (Kraken.Labels.label! "ib_check_ctors"))
    (hnx : (NestN.Nctx.ctxC T FA nn).Meets 0 (Kraken.Labels.label! "ib_block_nest_ctx"))
    (hcl : (G4.P4.cbcXC T L nk).Meets 0 (Kraken.Labels.label! "ib_check_block_classes"))
    (hpo : (NestN.Nctx.posC T np).Meets 0 (Kraken.Labels.label! "ib_check_positivity"))
    (hcs : (G4.P3.ClassSeeds.seedsC T L ns).Meets 0 (Kraken.Labels.label! "ib_class_seeds"))
    (hns : (Nest.seedsKC T).Meets 0 (Kraken.Labels.label! "ib_nest_seeds"))
    (htb : (NestSt.tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl"))
    (hal : (G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsz : ∀ (a : IArgs T PassA) (t : MachineData), PassSizeQ T FA nd a t)
    (hcz : ∀ (a : IArgs T PassA) (t : MachineData), PassCtorSizeQ T FA nd a t) :
    (passICE T L (PassRecG FA) (TailStoreK T) (PassPS FA) nd).Meets 0 (Kraken.Labels.label! "ib_check_block_pass") := by
  obtain ⟨hni, hnc, hnn, hnk, hnp, hns', hna⟩ := hle
  have hk' : XInfixAt code k := by
    rw [code_eq_text, ← ConLecheX86.Compose.CutTieC3.F11Drv1_ib_check_block_pass_c3,
      ← ConLecheX86.F2.Tie.Checker5_ib_check_block_pass_f2]
    exact hk
  exact meets_of_reg2 T (L := L) hk' FA hFA nd ni hni hci fun a R ra t =>
    r2 T hk' FA hFA nd nc hnc hct a R ra t <| r3 T hk' FA nd nn hnn hnx a R ra t <|
    r4 T hk' FA nd nk hnk L hcl a R ra t <| r5 T hk' FA nd np hnp hpo a R ra t <|
    r6 T hk' FA nd ns hns' L hcs a R ra t <| r7 T hk' FA nd hns a R ra t <| r8 T hk' FA nd htb a R ra t <|
    r9 T hk' FA nd na hna hal a R ra t <| r10_of T hk' FA hFA nd a R ra t (hsz a t) (hcz a t)

/-- **`ib_check_block_pass` meets its contract with the environment link, at `TailStoreX`**, under the tier's two
laws: `ib_check_block_pass_meets_K` with its
conditional conjunct applied (`tailStoreX_of_K`). The answer's store facts: `TailStore`, the parameters live, the
table's entries `NfLive`. -/
theorem ib_check_block_pass_meets_X {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_pass k)
    (nd ni nc nn nk np ns na : Nat)
    (hle : 48 + ni ≤ nd ∧ 64 + (96 + nc) ≤ nd ∧ 48 + nn ≤ nd ∧ nk + 144 ≤ nd ∧ 48 + np ≤ nd ∧ ns + 112 ≤ nd ∧
      na ≤ nd)
    (FA : FlagsView) (hFA : FACopy FA) (L : Leaf.EnvLink T.V)
    (hci : (ciIC T FA ni).Meets 0 (Kraken.Labels.label! "ib_check_inds"))
    (hct : (G2.ctorsC T nc).Meets 0 (Kraken.Labels.label! "ib_check_ctors"))
    (hnx : (NestN.Nctx.ctxC T FA nn).Meets 0 (Kraken.Labels.label! "ib_block_nest_ctx"))
    (hcl : (G4.P4.cbcXC T L nk).Meets 0 (Kraken.Labels.label! "ib_check_block_classes"))
    (hpo : (NestN.Nctx.posC T np).Meets 0 (Kraken.Labels.label! "ib_check_positivity"))
    (hcs : (G4.P3.ClassSeeds.seedsC T L ns).Meets 0 (Kraken.Labels.label! "ib_class_seeds"))
    (hns : (Nest.seedsKC T).Meets 0 (Kraken.Labels.label! "ib_nest_seeds"))
    (htb : (NestSt.tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl"))
    (hal : (G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsz : ∀ (a : IArgs T PassA) (t : MachineData), PassSizeQ T FA nd a t)
    (hcz : ∀ (a : IArgs T PassA) (t : MachineData), PassCtorSizeQ T FA nd a t)
    (hL : PassLaws T) :
    (passICE T L (PassRecG FA) TailStoreX (PassPS FA) nd).Meets 0 (Kraken.Labels.label! "ib_check_block_pass") :=
  passICE_mono_PL T L (PL := TailStoreK T) (fun _ _ _ _ _ _ _ _ _ _ h => tailStoreX_of_K hL h)
    (ib_check_block_pass_meets_K T hk nd ni nc nn nk np ns na hle FA hFA L hci hct hnx hcl hpo hcs hns htb hal hsz hcz)

end ConLecheX86.F2.Prove.F11.Drv.Pass
