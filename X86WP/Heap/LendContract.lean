module

public import X86WP.Mech.Contract
public import X86WP.Heap.Lend

open Kraken.X64

@[expose] public section

open Kraken.X64.Stack Kraken.X64.SysV
open X86WP.Mech

namespace X86WP.Heap

open SepProp

/-- **The contract of a call that lends `Own`**: the caller passes `Own ∗ Q` and has `Own ∗ Q'` at the
return; arguments, results and the other ends are the callee's. -/
def lendC {α : Type} (c : Contract α) (Own Q : α → MachineData → SepProp)
    (Q' : α → MachineData → MachineData → SepProp) : Contract α where
  pre := fun x t => Own x t ∗ Q x t
  args := c.args
  acc := c.acc
  post := fun x t s => Own x t ∗ Q' x t s
  res := c.res
  ends := c.ends

/-- **RO lending**: a caller that holds `Own` exclusively lends it read-only
(`Lent`) to a callee whose contract is `c`, and has `Own` again, on the same heap, at the callee's return.
At the callee's other ends the caller's frame `R` is kept, as in every contract. -/
theorem meets_lend [XHost] {α : Type} {c : Contract α} {d : Nat} {entry : Int64}
    (hc : c.Meets d entry)
    (Own Lent Q : α → MachineData → SepProp) (Q' : α → MachineData → MachineData → SepProp)
    (hlend : ∀ x t, Lends (Own x t) (Lent x t))
    (hpre : ∀ x t, Lent x t ∗ Q x t ⊢ c.pre x t)
    (hpost : ∀ x t s, c.post x t s ⊢ Q' x t s ∗ anyHeap)
    (hnoro : ∀ x t s, SepProp.NoRO (Q' x t s)) :
    (lendC c Own Q Q').Meets d entry := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hstart, hdrop, hback⟩ :=
    Lend.core_frame (Own := Own x t.noMem) (Lent := Lent x t.noMem) (Q := Q x t.noMem) (R := R)
      (hlend x t.noMem)
  let R'' := Lend.lendFrame (Own x t.noMem) R
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hcall' : Kraken.X64.SysV.Call d (Satisfies (c.pre x t.noMem ∗ R'')) ra t := by
    refine ⟨hal, hdf, ?_⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun m0 h0 => ?_) h) hm
    exact Satisfies.mono (sepConj_mono_left (hpre x t.noMem)) (hstart m0 h0)
  refine eventually_weaken _ _ _ _ (fun st hout => ?_) (hc x R'' ra t hcall' hargs hacc hstk)
  rcases hout with ⟨hpc, ⟨hrsp, hdf', hsaved, hmem⟩, hkept, hres⟩ | ⟨hends, hend⟩
  · refine Or.inl ⟨hpc, ⟨hrsp, hdf', hsaved, ?_⟩, hkept, hres⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun m h1 => ?_) h) hmem
    have h2 := Satisfies.mono (sepConj_mono_left (hpost x t.noMem st.data.noMem)) h1
    rw [sepConj_assoc] at h2
    exact hback m _ (hnoro x t.noMem st.data.noMem) (Satisfies.drop_mid h2)
  · exact Or.inr ⟨hends, hdrop _ _ hend⟩

end X86WP.Heap
