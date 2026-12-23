import ConLecheX86.F2.FlushCone.Cap16.PromoteMeets
import ConLecheX86.F2.FlushCone.Cap16.PromoteByteArm
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoProj
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTwo
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoEntry2
import ConLecheX86.F2.FlushCone.Cap16.PromoteMemoEntry
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoOut2
import ConLecheX86.F2.FlushCone.Cap16.PromoteKid2
import ConLecheX86.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.FlushCone.Cap16.PromoteGoCuts
import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.FlushCone.Cap16.PartTopValue
import ConLecheX86.FlushCone.Cap16.TopInductInv
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.Top.Meets110
open_if_ns ConLecheX86.Prove.Cap16.Top.Meets110

open ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Prove.Cap16.Zero74 (Callees0)
open ConLecheX86.F2.Prove.Cap16.GoTable (LoopCuts)
open ConLecheX86.Prove.Cap16.GoCuts (GoCut)
open ConLecheX86.F2.Prove.Cap16.Top (FromGen)

variable [XHost]

/-! ## The loop cuts and the arm regions of the go table -/

/-- The region of one cut of the go table at `n + 1`, the budget `2 ^ 32` and the loop table `Ls (n + 1)`. -/
abbrev GoRegion (V : Tables2) (Ls : Nat → LoopCuts V) (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (c : GoCut) : Prop :=
  GoTwoArms.GoRegion V Ls n x R ra t c

/-- The Meets of `cap_promote_kid` for the handles below `n`. -/
abbrev KidB (V : Tables2) (n : Nat) : Prop := GoTwoArms.KidB V n

/-- The go row go-leaf2: the arms of `fvar` (2), `const` (4) and `nstr` (25). -/
abbrev Leaf2 (V : Tables2) (Ls : Nat → LoopCuts V) : Prop :=
  ∀ n, KidB V n → ∀ x R ra t,
    GoRegion V Ls n x R ra t (.arm 2) ∧ GoRegion V Ls n x R ra t (.arm 4) ∧ GoRegion V Ls n x R ra t (.arm 25)

abbrev Two (V : Tables2) (Ls : Nat → LoopCuts V) : Prop := GoTwoArms.Two V Ls

structure Rows (V : Tables2) (Ls : Nat → LoopCuts V) : Prop where
  bignat : ∀ n, KidB V n → ∀ x R ra t, GoRegion V Ls n x R ra t (.arm 12)
  copyW : ∀ n, KidB V n → ∀ x R ra t j, GoRegion V Ls n x R ra t (.copyW j)
  copyB : ∀ n, KidB V n → ∀ x R ra t j, GoRegion V Ls n x R ra t (.copyB j)
  llist : ∀ n, KidB V n → ∀ x R ra t i, GoRegion V Ls n x R ra t (.llist i)
  arm21 : ∀ n, KidB V n → ∀ x R ra t, GoRegion V Ls n x R ra t (.arm 21)
  tstr : ∀ n, KidB V n → ∀ x R ra t, GoRegion V Ls n x R ra t (.arm 28)

/-- **An arm with no node**: a cut `arm tg` whose `tg` is not `12` and is no node's tag admits no state. -/
theorem arm_none {V : Tables2} {n nw : Nat} {L : LoopCuts V} {x : GoArgs V} {R : SepProp} {ra : Int64}
    {t : MachineData} {post : MachineState → Prop} {tg : Nat} (h12 : tg ≠ 12)
    (hnt : ∀ nd : Node, tagOf nd ≠ tg) : (GoTable.cuts V n nw L x R ra t).Region post (.arm tg) := by
  intro s hpre m hm
  exfalso
  have hA : GoTable.ArmNode x t.regs.rdi.toBitVec.toNat tg := hpre.2.2
  have hex : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = tg := by
    unfold GoTable.ArmNode at hA
    split at hA
    · first | exact absurd rfl h12 | exact absurd ‹tg = 12› h12 | simp_all
    · exact hA
  obtain ⟨nd, -, ht⟩ := hex
  exact hnt nd ht

/-- **Every arm cut**, from its row or by `arm_none`. -/
theorem arm_region (V : Tables2) (Ls : Nat → LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (hmk : Makers V) (hleaf2 : Leaf2 V Ls) (htwo : Two V Ls) (hrows : Rows V Ls) (n : Nat) (hkid : KidB V n)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : ∀ tg : Nat, GoRegion V Ls n x R ra t (.arm tg)
  | 0 => arm_none (by decide) (fun nd h => by have := ConLecheX86.F2.Prove.Cap16.GoEntry.tag_cases nd; omega)
  | 1 => GoLeafArms.r_bvar hk V n _ _ hmk x R ra t
  | 2 => (hleaf2 n hkid x R ra t).1
  | 3 => GoLeafArms.r_sort hk V n _ _ hmk hkid x R ra t
  | 4 => (hleaf2 n hkid x R ra t).2.1
  | 5 => (htwo n hkid x R ra t).1
  | 6 => (htwo n hkid x R ra t).2.1
  | 7 => (htwo n hkid x R ra t).2.2.1
  | 8 => (htwo n hkid x R ra t).2.2.2.1
  | 9 => GoLeafArms.r_natlit hk V n _ _ hmk x R ra t
  | 10 => GoLeafArms.r_lit hk V n _ _ hmk hkid x R ra t
  | 11 => GoLeafArms.Proj109.r_proj hk V n _ _ hmk hkid x R ra t
  | 12 => hrows.bignat n hkid x R ra t
  | 13 => arm_none (by decide) (fun nd h => by have := ConLecheX86.F2.Prove.Cap16.GoEntry.tag_cases nd; omega)
  | 14 => arm_none (by decide) (fun nd h => by have := ConLecheX86.F2.Prove.Cap16.GoEntry.tag_cases nd; omega)
  | 15 => arm_none (by decide) (fun nd h => by have := ConLecheX86.F2.Prove.Cap16.GoEntry.tag_cases nd; omega)
  | 16 => GoLeafArms.r_lzero hk V n _ _ hmk x R ra t
  | 17 => GoLeafArms.r_lsucc hk V n _ _ hmk hkid x R ra t
  | 18 => (htwo n hkid x R ra t).2.2.2.2.1
  | 19 => (htwo n hkid x R ra t).2.2.2.2.2
  | 20 => GoLeafArms.r_lparam hk V n _ _ hmk hkid x R ra t
  | 21 => hrows.arm21 n hkid x R ra t
  | 22 => arm_none (by decide) (fun nd h => by have := ConLecheX86.F2.Prove.Cap16.GoEntry.tag_cases nd; omega)
  | 23 => arm_none (by decide) (fun nd h => by have := ConLecheX86.F2.Prove.Cap16.GoEntry.tag_cases nd; omega)
  | 24 => GoLeafArms.r_nanon hk V n _ _ hmk x R ra t
  | 25 => (hleaf2 n hkid x R ra t).2.2
  | 26 => GoLeafArms.r_nnum hk V n _ _ hmk hkid x R ra t
  | 27 => arm_none (by decide) (fun nd h => by have := ConLecheX86.F2.Prove.Cap16.GoEntry.tag_cases nd; omega)
  | 28 => hrows.tstr n hkid x R ra t
  | tg + 29 => arm_none (by omega) (fun nd h => by have := ConLecheX86.F2.Prove.Cap16.GoEntry.tag_cases nd; omega)

/-- **The go table's `ArmRegions`** at the budget `2 ^ 32` and `Ls`, from the arm rows and the loops. -/
theorem armRegions_built (V : Tables2) (Ls : Nat → LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (hmk : Makers V) (hleaf2 : Leaf2 V Ls) (htwo : Two V Ls) (hrows : Rows V Ls) :
    GoMeets.ArmRegions V (2 ^ 32) Ls := by
  intro n hkid x R ra t c hce hcm hco hcr
  match c, hce, hcm, hco, hcr with
  | .entry, h, _, _, _ => exact absurd rfl h
  | .miss, _, h, _, _ => exact absurd rfl h
  | .out, _, _, h, _ => exact absurd rfl h
  | .ret, _, _, _, h => exact absurd rfl h
  | .arm tg, _, _, _, _ => exact arm_region V Ls hk hmk hleaf2 htwo hrows n hkid x R ra t tg
  | .copyW j, _, _, _, _ => exact hrows.copyW n hkid x R ra t j
  | .copyB j, _, _, _, _ => exact hrows.copyB n hkid x R ra t j
  | .llist i, _, _, _, _ => exact hrows.llist n hkid x R ra t i

/-! ## The seven callees -/

/-- **The five walkers' rows** (named premise; see the header): each walker's Meets from the go / kid Meets. -/
structure Walkers (V : Tables2) : Prop where
  field : GoM V → (fieldC V).Meets 0 (Kraken.Labels.label! "cap_promote_field")
  list : GoM V → (listC V).Meets 0 (Kraken.Labels.label! "cap_promote_list")
  fire : KidM V → FireM V
  rules : KidM V → FireM V → (rulesC V).Meets 0 (Kraken.Labels.label! "cap_promote_rules")
  proj : KidM V → (projC V).Meets 0 (Kraken.Labels.label! "cap_promote_proj")

/-- **(2) with every green callee row put in.** -/
theorem callees_built (V : Tables2) (Ls : Nat → LoopCuts V) {kg kk : Nat}
    (hkg : XInfixAt GoTable.code kg) (hkk : XInfixAt Kid.code kk) (hmk : Makers V)
    (hleaf2 : Leaf2 V Ls) (htwo : Two V Ls) (hrows : Rows V Ls) (hwalk : Walkers V) : Callees V :=
  callees_meets V (2 ^ 32) Ls
    (fun n x R ra t => ⟨GoEntry.r_entry V n (2 ^ 32) (Ls n) hkg x R ra t,
      GoEntry.r_miss V n (2 ^ 32) (Ls n) hkg x R ra t⟩)
    (fun n x R ra t => ⟨GoOut.r_out V n (2 ^ 32) (Ls n) hkg x R ra t, GoOut.r_ret V n (2 ^ 32) (Ls n) hkg x R ra t⟩)
    (armRegions_built V Ls hkg hmk hleaf2 htwo hrows)
    (PartKid.kidStep V hkk)
    hwalk.field hwalk.list hwalk.fire hwalk.rules hwalk.proj

/-! ## The whole -/

theorem capPromote_whole_callees (V : Tables2) (Ls : Nat → LoopCuts V) {k kg kk k1 k2 k3 : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k)
    (hkg : XInfixAt GoTable.code kg) (hkk : XInfixAt Kid.code kk)
    (h1 : XInfixAt Code.code_cap_promote_list k1) (h2 : XInfixAt Code.code_cap_promote_proj k2)
    (h3 : XInfixAt Code.code_cap_promote_rules k3)
    (hP : PayloadLaw V) (hmk : Makers V) (hleaf2 : Leaf2 V Ls) (htwo : Two V Ls) (hrows : Rows V Ls)
    (hwalk : Walkers V)
    (hentry : EntryRegion V) (hcrec : RegionC V .crec) (hind : RegionC V .ind) (hrec : RegionC V .recr)
    (hnext : RegionC V .next) (hdone : DoneRegion V) :
    Callees V ∧ FromGen V := by
  have hC := callees_built V Ls hkg hkk hmk hleaf2 htwo hrows hwalk
  exact ⟨hC, capPromote_meets_top V hk hP hC (Zero74.callees0 V h1 h2 h3) hentry hcrec
    (value_regionC V) (induct_regionC V) hind hrec hnext hdone⟩

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
