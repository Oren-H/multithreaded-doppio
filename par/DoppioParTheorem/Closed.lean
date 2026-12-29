import DoppioParAsm.Text
import DoppioParLink.Headline
import ConLecheX86.F2.Compose.ClosedF2

/-!
**NOT CHECKED BY LEAN YET: a draft, until this line is gone.**

# The release's text with the worker's routines behind it is closed

`text_closed`: every label that the longer text names is defined in it, none twice, and its instructions are of the allowed forms. The
release has this of its own text (`f2_closed`). What is new is small: the labels that the worker's routines name in the release's text, each
looked up in the file that defines it; and that all labels of the worker's routines begin with `rg_`, and none of the release's do.
-/

open Kraken.X64

namespace Doppio.Par.Theorem

open ConLecheX86.Check ConLecheX86.Check.Closed

abbrev C : Program := ConLecheX86.Text.Version37.code
abbrev R : Program := ConLecheX86.Text.Version37.rodata

/-- **The worker's routines**, as `checker/par/build.sh` puts them behind the release's text. -/
abbrev workerText : Program := Doppio.Par.Text.Range.code

/-- The label begins with `rg_`. -/
def isRg (l : String) : Bool := l.toByteArray.data.toList.take 3 == [0x72, 0x67, 0x5f]

/-- The routines and exits of the release that the worker's routines call or jump to. -/
def outside : List String := ["basis_names_ok", "cap_flush", "check_axiom", "check_defn_val", "check_opaque_val", "check_quot",
  "check_thm_val", "cl_decline", "cl_exhausted", "cl_mark", "cl_reject", "decl_stores_string", "env_facts_ok", "env_find",
  "env_install_defn", "env_install_opaque", "env_install_thm", "ib_check_ind_decl", "str_cert_pin", "str_table_ok"]

theorem worker_uses : ∀ l ∈ Program.usedLabels workerText, l ∈ Kraken.Program.labels workerText ∨ l ∈ outside := by
  have h : (Program.usedLabels workerText).all (fun l => (Kraken.Program.labels workerText).contains l || outside.contains l) = true := by
    decide +kernel
  intro l hl
  have := List.all_eq_true.mp h l hl
  simpa only [Bool.or_eq_true, List.contains_iff_mem] using this

set_option maxRecDepth 100000 in
theorem outside_in : ∀ l ∈ outside, l ∈ Kraken.Program.labels C := by
  have h : outside.all (fun l => C.any fun | .label m => m == l | _ => false) = true := by decide +kernel
  intro l hl
  obtain ⟨d, hd, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h l hl)
  cases d <;> simp only [Bool.false_eq_true, beq_iff_eq] at e
  subst e
  exact List.mem_filterMap.mpr ⟨_, hd, rfl⟩

theorem worker_rg : ∀ l ∈ Kraken.Program.labels workerText, isRg l = true := by
  have h : (Kraken.Program.labels workerText).all isRg = true := by decide +kernel
  exact List.all_eq_true.mp h

theorem worker_nodup : (Kraken.Program.labels workerText).Nodup := nodup_of_strictB (by decide +kernel)

set_option maxRecDepth 100000 in
/-- No label of the release begins with `rg_`. -/
theorem release_not_rg : ∀ l ∈ Kraken.Program.labels (C ++ R), isRg l = false := by
  have h1 : (Kraken.Program.labels (C ++ (ConLecheX86.Text.Version37.rodataOwn ++ ConLecheX86.Text.Version37.rodataPad))).all (fun l => !isRg l) = true := by
    decide +kernel
  have h2 : (ConLecheX86.Text.PinData_7dff9c53.labels.map Prod.fst).all (fun l => !isRg l) = true := by decide +kernel
  have e : Kraken.Program.labels (C ++ R) =
      Kraken.Program.labels (C ++ (ConLecheX86.Text.Version37.rodataOwn ++ ConLecheX86.Text.Version37.rodataPad)) ++
        ConLecheX86.Text.PinData_7dff9c53.labels.map Prod.fst := by
    show Kraken.Program.labels (C ++ (ConLecheX86.Text.Version37.rodataOwn ++ (ConLecheX86.Text.Version37.rodataPad ++ ConLecheX86.Text.PinData_7dff9c53.body))) = _
    rw [← ConLecheX86.Text.PinData_7dff9c53.closed.labels]
    simp only [labels_append, List.append_assoc]
  intro l hl
  rw [e] at hl
  rcases List.mem_append.mp hl with h | h
  · simpa using List.all_eq_true.mp h1 l h
  · simpa using List.all_eq_true.mp h2 l h

set_option maxRecDepth 100000 in
/-- The least size of the longer text. -/
theorem text_size : ((C ++ (ConLecheX86.Text.Version37.rodataOwn ++ ConLecheX86.Text.Version37.rodataPad)).map minSize).sum +
    ConLecheX86.Text.PinData_7dff9c53.bytes + (workerText.map minSize).sum ≤ 2 ^ 40 := by
  decide +kernel

theorem release_size : ((C ++ R).map minSize).sum =
    ((C ++ (ConLecheX86.Text.Version37.rodataOwn ++ ConLecheX86.Text.Version37.rodataPad)).map minSize).sum + ConLecheX86.Text.PinData_7dff9c53.bytes := by
  show ((C ++ (ConLecheX86.Text.Version37.rodataOwn ++ (ConLecheX86.Text.Version37.rodataPad ++ ConLecheX86.Text.PinData_7dff9c53.body))).map minSize).sum = _
  rw [← ConLecheX86.Text.PinData_7dff9c53.closed.size]
  simp only [List.map_append, List.sum_append, Nat.add_assoc]

/-- **The longer text is closed.** -/
theorem text_closed : V2.ClosedText (C ++ workerText) R := by
  have h := ConLecheX86.F2.Compose.f2_closed
  have hmem : ∀ l, l ∈ Kraken.Program.labels (C ++ R) → l ∈ Kraken.Program.labels (C ++ workerText ++ R) := by
    intro l hl
    simp only [labels_append, List.mem_append] at hl ⊢
    rcases hl with hl | hl
    · exact .inl (.inl hl)
    · exact .inr hl
  refine ⟨⟨?_, ?_, h.base.roData, ?_⟩, ?_⟩
  · intro l hl
    have hl' : l ∈ Program.usedLabels (C ++ R) ∨ l ∈ Program.usedLabels workerText := by
      simp only [usedLabels_append, List.mem_append] at hl ⊢
      rcases hl with (hl | hl) | hl
      · exact .inl (.inl hl)
      · exact .inr hl
      · exact .inl (.inr hl)
    rcases hl' with hl | hl
    · exact hmem l (h.base.labelsClosed l hl)
    · rcases worker_uses l hl with hl | hl
      · simp only [labels_append, List.mem_append]
        exact .inl (.inr hl)
      · simp only [labels_append, List.mem_append]
        exact .inl (.inl (outside_in l hl))
  · have hp : (Kraken.Program.labels (C ++ workerText ++ R)).Perm (Kraken.Program.labels (C ++ R) ++ Kraken.Program.labels workerText) := by
      simp only [labels_append, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    refine hp.nodup_iff.mpr (List.nodup_append.mpr ⟨h.base.labelsNodup, worker_nodup, ?_⟩)
    intro a ha b hb e
    subst e
    exact absurd (worker_rg _ hb) (by rw [release_not_rg _ ha]; decide)
  · have e : ((C ++ workerText ++ R).map minSize).sum = ((C ++ R).map minSize).sum + (workerText.map minSize).sum := by
      simp only [List.map_append, List.sum_append]
      omega
    rw [e, release_size]
    exact text_size
  · rw [formsNamedB_append, h.formsNamed, Bool.true_and]
    decide +kernel

/-- The three routines that the start code calls are in the text. -/
theorem parse_in : V2.PARSE_ENTRY ∈ Kraken.Program.labels (C ++ workerText) := by
  have h : C.any (fun | .label m => m == V2.PARSE_ENTRY | _ => false) = true := by decide +kernel
  obtain ⟨d, hd, e⟩ := List.any_eq_true.mp h
  cases d <;> simp only [Bool.false_eq_true, beq_iff_eq] at e
  exact labels_append C workerText ▸ List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hd, by rw [← e]⟩)

theorem fold_in : V2.FOLD_ENTRY ∈ Kraken.Program.labels (C ++ workerText) := by
  have h : C.any (fun | .label m => m == V2.FOLD_ENTRY | _ => false) = true := by decide +kernel
  obtain ⟨d, hd, e⟩ := List.any_eq_true.mp h
  cases d <;> simp only [Bool.false_eq_true, beq_iff_eq] at e
  exact labels_append C workerText ▸ List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hd, by rw [← e]⟩)

theorem worker_in : Doppio.Par.Fork.WORKER_ENTRY ∈ Kraken.Program.labels (C ++ workerText) :=
  labels_append C workerText ▸ List.mem_append_right _ (by decide +kernel)

end Doppio.Par.Theorem

#print axioms Doppio.Par.Theorem.text_closed
