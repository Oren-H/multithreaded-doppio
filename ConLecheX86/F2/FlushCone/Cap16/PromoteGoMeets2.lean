import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.F2.Prove.Cap16.GoMeets
open_if_ns ConLecheX86.Prove.Cap16.GoMeets ConLecheX86.Prove.Cap16 ConLecheX86.Prove

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable

variable [XHost]

/-- **The entry regions**: from the call entry, the guard (`cmpq 56(%r14), %rsp; jb cl_exhausted`) and the memo's
probe reach an end of the function (`cl_exhausted`, which is `goC`'s `ends`), a return with the slot's result, or
`miss`; from `miss`, the save of `rbx` and the 21-way `cmpl/je` chain reach the arm of the node's own tag. -/
def EntryRegion (V : Tables2) (nw : Nat) (L : Nat → LoopCuts V) : Prop :=
  ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
    (cuts V n nw (L n) x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) .entry ∧
      (cuts V n nw (L n) x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) .miss

/-- **The out regions**: from `out` (the slot of the handle is written) and from `ret` (`popq %rbx; retq`), what an
arm left (`GoDone` in the memory) becomes the contract's outcome. -/
def OutRegion (V : Tables2) (nw : Nat) (L : Nat → LoopCuts V) : Prop :=
  ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
    (cuts V n nw (L n) x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) .out ∧
      (cuts V n nw (L n) x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) .ret

/-- **The regions of the 21 arms and the three loops**, at `n + 1`, with `cap_promote_kid` for the handles
below `n` as a premise: every recursive call is on a child, and a child of a handle below `n + 1` is below
`n`. This is the hypothesis the five arm rows discharge, one cut each. -/
def ArmRegions (V : Tables2) (nw : Nat) (L : Nat → LoopCuts V) : Prop :=
  ∀ (n : Nat), (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid") →
    ∀ (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (c : GoCut),
      c ≠ .entry → c ≠ .miss → c ≠ .out → c ≠ .ret →
      (cuts V (n + 1) nw (L (n + 1)) x R ra t).Region ((goBelow V (n + 1)).Outcome 0 x R ra t) c

/-- **`cap_promote_kid` from `cap_promote_go`**, at every `n`: the handle does not change on either path of
`kid`, so the bound hands straight through. -/
def KidStep (V : Tables2) : Prop :=
  ∀ n : Nat, (goBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_go") →
    (kidBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_kid")

theorem goBelow_meets (V : Tables2) (nw : Nat) (L : Nat → LoopCuts V) (hent : EntryRegion V nw L)
    (hout : OutRegion V nw L) (harm : ArmRegions V nw L) (hkid : KidStep V) :
    ∀ n, (goBelow V n).Meets 0 (Kraken.Labels.label! "cap_promote_go") := by
  intro n
  induction n with
  | zero =>
    intro x R ra t _ hargs _ _
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | succ n ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    refine (cuts V (n + 1) nw (L (n + 1)) x R ra t).runs_label (fun c => ?_) .entry rfl
      ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
        hstk.ret (by decide)⟩ hmem
    match c with
    | .entry => exact (hent (n + 1) x R ra t).1
    | .miss => exact (hent (n + 1) x R ra t).2
    | .out => exact (hout (n + 1) x R ra t).1
    | .ret => exact (hout (n + 1) x R ra t).2
    | .arm tg => exact harm n (hkid n ih) x R ra t (.arm tg) (by simp) (by simp) (by simp) (by simp)
    | .copyW j => exact harm n (hkid n ih) x R ra t (.copyW j) (by simp) (by simp) (by simp) (by simp)
    | .copyB j => exact harm n (hkid n ih) x R ra t (.copyB j) (by simp) (by simp) (by simp) (by simp)
    | .llist i => exact harm n (hkid n ih) x R ra t (.llist i) (by simp) (by simp) (by simp) (by simp)

/-- **`cap_promote_go` meets `goC`**: `goBelow` at one above the handle it is called with. -/
theorem goC_meets (V : Tables2) (nw : Nat) (L : Nat → LoopCuts V) (hent : EntryRegion V nw L)
    (hout : OutRegion V nw L) (harm : ArmRegions V nw L) (hkid : KidStep V) :
    (goC V).Meets 0 (Kraken.Labels.label! "cap_promote_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact goBelow_meets V nw L hent hout harm hkid (t.noMem.regs.rdi.toBitVec.toNat + 1) x R ra t hcall
    ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

/-- **`cap_promote_kid` meets `kidC`**, the premise the five piece contracts (`field`, `list`, `rules`,
`fire`, `proj`) take: `kidBelow` at one above the handle. -/
theorem kidC_meets (V : Tables2) (nw : Nat) (L : Nat → LoopCuts V) (hent : EntryRegion V nw L)
    (hout : OutRegion V nw L) (harm : ArmRegions V nw L) (hkid : KidStep V) :
    (kidC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid") := by
  intro x R ra t hcall hargs hacc hstk
  exact hkid (t.noMem.regs.rdi.toBitVec.toNat + 1)
    (goBelow_meets V nw L hent hout harm hkid (t.noMem.regs.rdi.toBitVec.toNat + 1)) x R ra t hcall
    ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.F2.Prove.Cap16.GoMeets
