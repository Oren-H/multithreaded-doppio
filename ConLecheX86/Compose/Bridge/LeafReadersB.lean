import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.DreadCallees
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F7.KFacts
import X86WP.Heap.LendContract
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Compose.Bridge.LeafReadersB

theorem meets_resPost [XHost] {α : Type} {c : Contract α} {d : Nat} {entry : Int64} (h : c.Meets d entry) :
    { c with post := fun x t s => ⌜c.res x t s⌝ ∗ c.post x t s }.Meets d entry := by
  intro x R ra t hcall hargs hacc hstk
  refine eventually_weaken _ _ _ _ (fun st hout => ?_) (h x R ra t hcall hargs hacc hstk)
  rcases hout with ⟨hpc, ⟨hrsp, hdf, hsaved, hmem⟩, hkept, hres⟩ | ⟨hends, hend⟩
  · refine Or.inl ⟨hpc, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
    refine Std.ExtHashMap.sep_mono (fun _ hx => hx) (fun _ hx => Std.ExtHashMap.sep_mono (fun _ hy => hy)
      (fun _ hz => ?_) hx) hmem
    exact Satisfies.mono (sepConj_mono_left (pure_intro hres)) hz
  · exact Or.inr ⟨hends, hend⟩

/-! ## The W_IB list: owned cells lend read-only -/

/-- An owned W_IB list lends read-only, cell by cell (the analogue of `Lends.pointsToWords64` for the u32
lists of `IbList`). -/
theorem lends_ibList (a : BitVec 64) (vs : List (BitVec 32)) :
    Lends (IbList a vs) (pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil =>
    rw [show IbList a [] = SepProp.emp from X86WP.Heap.pointsToWords32_nil a, pointsToWords32RO_nil]
    exact Lends.emp
  | cons v vs ih =>
    rw [show IbList a (v :: vs) = ((a ↦₃₂ v) ∗ IbList (a + 4#64) vs) from
      X86WP.Heap.pointsToWords32_cons a v vs, pointsToWords32RO_cons]
    exact Lends.sepConj (Lends.pointsTo32 _ _) (ih _)

/-! ## The handle looked for, as a cell of the u32 list -/

/-- A handle below `2 ^ 32` is a cell of the u32 list exactly when it is a member of the handle list. -/
theorem mem_u32s {xs : List Handle} (hx : ∀ k ∈ xs, k < 2 ^ 32) {h : Handle} (hh : h < 2 ^ 32) :
    (BitVec.ofNat 32 h ∈ Leaf.u32s xs) ↔ h ∈ xs := by
  constructor
  · intro hm
    obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
    have hkh : k = h := by
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hx k hk), Nat.mod_eq_of_lt hh] at this
      exact this
    exact hkh ▸ hk
  · intro hm
    exact List.mem_map.mpr ⟨h, hm, rfl⟩

section L33

variable [XHost]

open ConLecheX86.Prove.F9.LpsHas (Args lpsHasC)

/-- The native's contract with the list owned by the caller and the answer in the post. -/
abbrev lpsNatC : Contract Args :=
  { lendC lpsHasC (fun x _ => IbList x.p x.as) (fun _ _ => emp) (fun _ _ _ => emp) with
    post := fun x t s => ⌜(lendC lpsHasC (fun x _ => IbList x.p x.as) (fun _ _ => emp)
      (fun _ _ _ => emp)).res x t s⌝ ∗ (IbList x.p x.as ∗ emp) }

/-- Steps 1 and 2: the native contract, lent and with the answer in the post. -/
theorem lpsNatC_meets {d : Nat} {e : Int64} (h : lpsHasC.Meets d e) : lpsNatC.Meets d e :=
  meets_resPost (meets_lend h (fun x _ => IbList x.p x.as) (fun x _ => pointsToWords32RO x.p x.as)
    (fun _ _ => emp) (fun _ _ _ => emp)
    (fun _ _ => lends_ibList _ _)
    (fun _ _ => by rw [sepConj_emp]; exact entails_refl _)
    (fun _ _ _ => by rw [emp_sepConj]; exact entails_anyHeap _)
    (fun _ _ _ => SepProp.NoRO.emp))

end L33

section L32

variable [XHost]

end L32

end ConLecheX86.Compose.Bridge.LeafReadersB
