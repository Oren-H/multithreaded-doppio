import ConLecheX86.Prove.F10.BiInit.Step
import ConLecheX86.Prove.Store.FixMakers
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.BiInit

/-- `omega` after unfolding `Handle` (omega reads `Nat` facts only). -/
local macro "bomega" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-! ## Helpers -/

/-- A name node takes at least three words. -/
theorem bi_name_words (nv : NodeN) : 3 ≤ (Node.n nv).words := by
  cases nv <;> simp only [Node.words] <;> omega

/-- A handle that decodes as a name holds a name node. -/
theorem bi_node_of_decodeN {st : Store} {n : Handle} (hd : (st.decodeN n).isSome) :
    ∃ nv, st.node? n = some (.n nv) := by
  cases hv : st.viewN? n with
  | none =>
    rw [Store.decodeN.eq_def, hv] at hd
    simp at hd
  | some nv =>
    refine ⟨nv, ?_⟩
    unfold Store.viewN? at hv
    cases hn : st.node? n with
    | none => rw [hn] at hv; cases hv
    | some w =>
      rw [hn] at hv
      cases w with
      | n x => simp only [Option.some.injEq] at hv; rw [hv]
      | e x => cases hv
      | l x => cases hv
      | ls x => cases hv
      | s x => cases hv
      | bs x => cases hv

/-- No entry of the list names `h`: its flag is 0. -/
theorem bi_flagT_fresh {fl : List (Handle × Nat)} {h : Handle} (hne : ∀ p ∈ fl, p.1 ≠ h) :
    flagT fl h = 0 := by
  unfold flagT
  rw [List.find?_eq_none.mpr (by intro p hp; simpa using hne p hp)]

/-- The flag of a list whose bytes are below 256 is below 256. -/
theorem bi_flagT_lt {fl : List (Handle × Nat)} (hfl : ∀ p ∈ fl, p.2 < 256) (h : Handle) :
    flagT fl h < 256 := by
  unfold flagT
  split
  · rename_i a b hfd
    exact hfl _ (List.mem_of_find?_eq_some hfd)
  · omega

/-! ## The six facts -/

theorem frel_names_pf {st : Store} : ∀ {fs : List (Handle × Nat)} {gs : List (Name × Nat)}, FRel st fs gs →
    ∀ p ∈ fs, (st.decodeN p.1).isSome := by
  intro fs
  induction fs with
  | nil => intro gs _ p hp; cases hp
  | cons q qs ih =>
    intro gs hF p hp
    cases gs with
    | nil => exact hF.elim
    | cons g gs =>
      obtain ⟨⟨hd, -⟩, hF'⟩ := hF
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [hd]; rfl
      · exact ih hF' p hp

end ConLecheX86.Prove.F10.BiInit
