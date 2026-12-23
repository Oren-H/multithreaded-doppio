import ConLecheX86.Prove.F11.Drv.FreshCtors33

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.Prove.F11.Drv.FreshCtorsGrown33

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.FreshCtors33

/-! ## A post of `checkBlockInds` that keeps its `consBlockInds` run -/

section Posts

variable {σ : Type} [IndCtx σ]

end Posts

theorem rmrel_declared : ∀ {ms v : List MemberShape}, CheckBlock.RMRel ms v →
    v.map (·.declared) = ms.map (·.declared)
  | _, _, h => by
    induction h with
    | nil => rfl
    | @cons a b as bs hab _ ih =>
      obtain ⟨ty, rfl⟩ := hab
      simpa using ih

/-! ## `MissIn` with the view in an existential -/

variable [X86WP.XHost]

/-- Every accepting run of `x` has a view `V` with `Pv V` missing every name of `ns`, read at the ENTRY store. -/
def MissInX {α : Type} (Pv : EnvV → Prop) (ns : List Handle) (x : AM RState α) : Prop :=
  ∀ s a s', x s = .ok (a, s') → ∃ V, Pv V ∧ ∀ n ∈ ns, (V.findV s.store n).isSome = false

theorem MissInX.of_missIn {α : Type} {Pv : EnvV → Prop} {V : EnvV} {ns : List Handle} {x : AM RState α}
    (hV : Pv V) (h : MissIn V ns x) : MissInX Pv ns x :=
  fun s a s' hr => ⟨V, hV, h s a s' hr⟩

theorem MissInX.mono {α : Type} {Pv Pv' : EnvV → Prop} {ns : List Handle} {x : AM RState α}
    (h : MissInX Pv ns x) (hP : ∀ V, Pv V → Pv' V) : MissInX Pv' ns x := by
  intro s a s' hr
  obtain ⟨V, hV, hm⟩ := h s a s' hr
  exact ⟨V, hP V hV, hm⟩

theorem MissInX.names {α : Type} {Pv : EnvV → Prop} {ns ns' : List Handle} {x : AM RState α}
    (h : MissInX Pv ns x) (he : ns = ns') : MissInX Pv ns' x := he ▸ h

theorem MissInX.bind_left {α β : Type} {Pv : EnvV → Prop} {ns : List Handle} {x : AM RState α}
    {f : α → AM RState β} (h : MissInX Pv ns x) : MissInX Pv ns (x >>= f) := by
  intro s b s' hr
  obtain ⟨a, s1, hx, -⟩ := CheckBlock.cb_am_bind_ok hr
  exact h s a s1 hx

theorem MissInX.bind_right {α β : Type} {Pv : EnvV → Prop} {ns : List Handle} {x : AM RState α}
    {f : α → AM RState β} (hdk : ConLecheX86.Prove.F11.DeclKeepA.DK x)
    (h2 : ∀ a, MissInX Pv ns (f a)) : MissInX Pv ns (x >>= f) := by
  intro s b s' hr
  obtain ⟨a, s1, hx, hf⟩ := CheckBlock.cb_am_bind_ok hr
  have hdecl : s1.store.decl = s.store.decl := congrArg Prod.fst (hdk s a s1 hx)
  obtain ⟨V, hV, hm⟩ := h2 a s1 b s' hf
  exact ⟨V, hV, fun n hn => by rw [← findV_eq_of_decl hdecl]; exact hm n hn⟩

theorem MissInX.bind_right_post {α β : Type} {Pv : EnvV → Prop} {ns : List Handle} {x : AM RState α}
    {Q : α → Prop} {f : α → AM RState β} (hdk : ConLecheX86.Prove.F11.DeclKeepA.DK x)
    (hpost : CheckBlock.cbPost x Q) (h2 : ∀ a, Q a → MissInX Pv ns (f a)) : MissInX Pv ns (x >>= f) := by
  intro s b s' hr
  obtain ⟨a, s1, hx, hf⟩ := CheckBlock.cb_am_bind_ok hr
  have hdecl : s1.store.decl = s.store.decl := congrArg Prod.fst (hdk s a s1 hx)
  obtain ⟨V, hV, hm⟩ := h2 a (hpost s a s1 hx) s1 b s' hf
  exact ⟨V, hV, fun n hn => by rw [← findV_eq_of_decl hdecl]; exact hm n hn⟩

theorem MissInX.ite {α : Type} {Pv : EnvV → Prop} {ns : List Handle} {c : Prop} [Decidable c]
    {a b : AM RState α} (ha : MissInX Pv ns a) (hb : MissInX Pv ns b) :
    MissInX Pv ns (if c then a else b) := by
  intro s x s' hr
  by_cases h : c
  · rw [if_pos h] at hr; exact ha s x s' hr
  · rw [if_neg h] at hr; exact hb s x s' hr

theorem MissInX.fail {α : Type} (Pv : EnvV → Prop) (ns : List Handle)
    (e : ConLecheX86.Model.Ind.CheckError) :
    MissInX Pv ns (@ConLecheX86.Model.Ind.fail RState α e) :=
  fun _ _ _ hr => (fail_ne_ok hr).elim

/-! ## The walk, keeping the grown view -/

end ConLecheX86.Prove.F11.Drv.FreshCtorsGrown33
