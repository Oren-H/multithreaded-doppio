import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

section Mono

variable (T : TierI) [XHost]

/-- The post of `ibEC` with the exit fact `P` entails the one with `Q` when `P` implies `Q`. -/
theorem ibEC.post_mono {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {P Q : IArgs T α → β → MachineData → KImg T.V → Prop} (hPQ : ∀ a v s x', P a v s x' → Q a v s x')
    (a : IArgs T α) (t s : MachineData) :
    (ibEC T sig m xargs P).post a t s ⊢ (ibEC T sig m xargs Q).post a t s := by
  refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' =>
    sepExists_elim fun rt' => ?_
  refine Entails.pure_left fun hp => ?_
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' (Entails.sepExists_right rt' (pure_intro ⟨hp.1, hPQ a v s x' hp.2⟩)))))

/-- **A function that meets `ibEC T sig m xargs P` meets `ibEC T sig m xargs Q`** when `P` implies `Q`. -/
theorem ibEC.meets_mono {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {P Q : IArgs T α → β → MachineData → KImg T.V → Prop} {d : Nat} {f : Int64}
    (h : (ibEC T sig m xargs P).Meets d f) (hPQ : ∀ a v s x', P a v s x' → Q a v s x') :
    (ibEC T sig m xargs Q).Meets d f := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ =>
    ⟨y, SepProp.emp, ?_, hargs, hacc, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact fun _ h => h
  · rw [sepConj_emp]; exact ibEC.post_mono T hPQ y t.noMem s

end Mono

end ConLecheX86.F2.Prove.F11
