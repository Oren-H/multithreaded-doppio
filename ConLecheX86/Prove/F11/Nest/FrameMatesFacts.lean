import ConLecheX86.Prove.F11.Nest.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest.Proof.FrameMatesFacts

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest
open ConLecheX86.Prove.Env (EnvImg EnvRep CRecOK ListAt KindAt u32At listWords entOff)

/-- The recorded block of `C` at the store `st`. -/
def blkOf (fe : EnvV) (st : Store) (C : Handle) : List Handle :=
  match fe.findV st C with
  | some (.indInfo _ caps) => caps.all
  | _ => []

theorem fm_model (I : IndCtx RState) (hI : ∀ s, I.store s = s.store) (fe : EnvV) (C : Handle) (σ : RState) :
    @nestFrameMates RState I fe C σ = .ok (nestFrameMates.go C (blkOf fe σ.store C) [], σ) := by
  simp only [nestFrameMates, nestBlockOf, EnvV.find?, getStore, blkOf, hI, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]
  cases EnvV.findV σ.store fe C with
  | none => rfl
  | some c => cases c <;> rfl

theorem go_length_le (C : Handle) : ∀ (l out : List Handle),
    (nestFrameMates.go C l out).length ≤ out.length + l.length
  | [], out => by
    show out.length ≤ out.length + ([] : List Handle).length
    simp
  | n :: ns, out => by
    simp only [nestFrameMates.go]
    split
    · have h := go_length_le C ns out
      simp only [List.length_cons]
      omega
    · have h := go_length_le C ns (out ++ [n])
      simp only [List.length_append, List.length_singleton] at h
      simp only [List.length_cons]
      omega

theorem go_mem (C : Handle) : ∀ (l out : List Handle) (h : Handle),
    h ∈ nestFrameMates.go C l out → h ∈ out ∨ h ∈ l
  | [], out, h, hm => Or.inl (by
      show h ∈ out
      exact hm)
  | n :: ns, out, h, hm => by
    simp only [nestFrameMates.go] at hm
    split at hm
    · rcases go_mem C ns out h hm with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h1)
    · rcases go_mem C ns (out ++ [n]) h hm with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (by simp only [List.mem_singleton] at h2; exact h2 ▸ List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem go_nil_length_le (C : Handle) (l : List Handle) : (nestFrameMates.go C l []).length ≤ l.length := by
  have h := go_length_le C l []
  simpa using h

/-- Every name of the answer is a name of the block. -/
theorem go_nil_mem {C h : Handle} {l : List Handle} (hm : h ∈ nestFrameMates.go C l []) : h ∈ l := by
  rcases go_mem C l [] h hm with h1 | h1
  · exact absurd h1 (by simp)
  · exact h1

/-! ## The block's facts from the environment's image -/

/-- A fact of every member of the recorded block, from the found `.indInfo` entry. -/
theorem blkOf_forall {st : Store} {fe : EnvV} {C : Handle} {P : Handle → Prop}
    (h : ∀ cv caps, EnvV.findV st fe C = some (.indInfo cv caps) → ∀ x ∈ caps.all, P x) :
    ∀ x ∈ blkOf fe st C, P x := by
  unfold blkOf
  cases hf : EnvV.findV st fe C with
  | none => intro x hx; exact absurd hx (by simp)
  | some c =>
    cases c with
    | indInfo cv caps => exact h cv caps hf
    | _ => intro x hx; exact absurd hx (by simp)

/-- A bound on the recorded block's length, from the found `.indInfo` entry. -/
theorem blkOf_length_lt {st : Store} {fe : EnvV} {C : Handle} {N : Nat} (hN : 0 < N)
    (h : ∀ cv caps, EnvV.findV st fe C = some (.indInfo cv caps) → caps.all.length < N) :
    (blkOf fe st C).length < N := by
  unfold blkOf
  cases hf : EnvV.findV st fe C with
  | none => exact hN
  | some c =>
    cases c with
    | indInfo cv caps => exact h cv caps hf
    | _ => exact hN

/-- **The recorded block is a counted u32 list**, so its length is a u32: the count word of the `ListAt` the
IND CREC's word `o + 4` names. -/
theorem all_length_lt {ws : List (BitVec 64)} {lim o : Nat} {cv : CValH} {caps : IndCapsH}
    (h : CRecOK ws lim o (.indInfo cv caps)) : caps.all.length < 2 ^ 32 := by
  have hLA : ListAt ws lim (ConLecheX86.Prove.Store.fld (ws.getD (o + 4) 0#64) 0 32) caps.all :=
    h.2.2.2.2.2.2.2.2.2.2.1
  have hc : ConLecheX86.Prove.Env.u32At ws
      (ConLecheX86.Prove.Store.fld (ws.getD (o + 4) 0#64) 0 32) 0 = caps.all.length := hLA.2.1
  rw [← hc]
  unfold ConLecheX86.Prove.Env.u32At ConLecheX86.Prove.Store.fld
  exact Nat.mod_lt _ (Nat.two_pow_pos 32)

/-! ## The tier's two uses of `KRep` -/

section Tier
variable [XHost]

end Tier

/-! ## The two facts -/

section Facts
variable [XHost] {T : TierI} {W : KView} {fe : EnvV} {x : KImg T.V} {σ σ' : RState} {C : Handle}
  {v : List Handle}

end Facts

end ConLecheX86.Prove.F11.Nest.Proof.FrameMatesFacts
