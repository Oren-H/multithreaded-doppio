import ConLecheX86.F2.Prove.F1.Gap.IdListC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open Std Std.ExtHashMap
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1 (LineArgs LineInv line)

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost]

/-- What `ps_id` gives back at an operand: the state as it was, and the number's place. -/
theorem op_post {y : OpA} {t s : MachineData} :
    psIdC.post ⟨y.a, y.κ, false, y.q.m, y.q.r, y.q.ids, y.q.g, y.q.cs, y.q.F, y.q.fs⟩ t s ⊢
      ⌜y.q.stands y.κ (numOf y.a.L) s.regs.rax.toBitVec.toNat⌝ ∗ opIdC.post y t s := by
  refine sepExists_elim fun ids' => sepExists_elim fun g' => sepExists_elim fun F' => sepExists_elim fun fs' => pure_elim fun hp => ?_
  obtain ⟨h0, -, -, -, -, h5, h6, -⟩ := hp
  obtain ⟨rfl, rfl, rfl⟩ := h6 rfl
  obtain rfl : ids' = y.q.ids := h0.elim id fun ⟨h, _⟩ => Bool.noConfusion (show false = true from h)
  exact pure_intro h5

/-- **An operand's call**: `ps_id`'s contract at an operand. -/
theorem op_meets {d : Nat} {entry : Int64} (h : psIdOprC.Meets d entry) : opIdC.Meets d entry := by
  intro y R ra t hcall ha hacc hstk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ha
  obtain ⟨a1, a2, a3, a4⟩ := hacc
  refine h.use (x := ⟨y.a, y.κ, false, y.q.m, y.q.r, y.q.ids, y.q.g, y.q.cs, y.q.F, y.q.fs⟩) (R := R) hcall ⟨⟨h1, h2, h3, h4, h5, h6, fun h => (by cases h), h7.here⟩, rfl⟩ ⟨a1, a2, a3, a4, fun h => (by cases h)⟩ hstk ?_
  intro st ho
  refine Eventually.done _ ?_
  rcases ho with ⟨hpc, ⟨r1, r2, r3, hmem⟩, hk, ⟨n, e1, e2, e3, e4⟩, e5⟩ | ⟨he, hany⟩
  · have hE := op_post (y := y) (t := t.noMem) (s := st.data.noMem)
    have hsat := satisfies_of_sep_right (sep_mono (fun _ h => h) (fun _ h => satisfies_of_sep_right h) hmem)
    have hst : y.q.stands y.κ (numOf y.a.L) st.data.regs.rax.toBitVec.toNat := by
      obtain ⟨h, hh, _⟩ := Satisfies.mono (sepConj_mono_left hE) hsat
      rw [sepConj_assoc, pure_sepConj] at hh
      exact hh.1
    refine Or.inl ⟨hpc, ⟨r1, r2, r3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (sepConj_mono_left (fun h hh => pure_elim (fun _ => entails_refl _) h (hE h hh))) h) h) hmem⟩, hk,
      ⟨n, _, e1, hst, e2, e3, e4⟩, e5⟩
  · exact Or.inr ⟨he, hany⟩

end ConLecheX86.F2.Prove.F1.Gap
