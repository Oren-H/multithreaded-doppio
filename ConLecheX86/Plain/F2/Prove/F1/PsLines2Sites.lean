import ConLecheX86.Plain.F2.Prove.F1.PsLines2Read

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open X86WP X86WP.Mech X86WP.Loop

namespace ConLecheX86.F2.Prove.F1.PsLines2

theorem arg_rd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "arg_rd") (rComma (.of "arg_rd"))) k' := by
  unfold code at hk
  iterate 44 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, arg_out] at h
  exact ⟨_, h⟩

theorem fn_rd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "fn_rd") (rBrace (.of "fn_rd"))) k' := by
  unfold code at hk
  iterate 41 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, fn_out] at h
  exact ⟨_, h⟩

theorem app_ierd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "app_ierd") []) k' := by
  unfold code at hk
  iterate 38 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, app_ierd_out] at h
  exact ⟨_, h⟩

theorem lam_ierd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "lam_ierd") []) k' := by
  unfold code at hk
  iterate 34 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, lam_ierd_out] at h
  exact ⟨_, h⟩

theorem lam_brd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "lam_brd") []) k' := by
  unfold code at hk
  iterate 31 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, lam_brd_out] at h
  exact ⟨_, h⟩

theorem lam_ty_rd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "lam_ty_rd") []) k' := by
  unfold code at hk
  iterate 28 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, lam_ty_rd_out] at h
  exact ⟨_, h⟩

theorem pi_brd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "pi_brd") []) k' := by
  unfold code at hk
  iterate 24 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, pi_brd_out] at h
  exact ⟨_, h⟩

theorem pi_ierd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "pi_ierd") []) k' := by
  unfold code at hk
  iterate 21 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, pi_ierd_out] at h
  exact ⟨_, h⟩

theorem pi_ty_rd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "pi_ty_rd") []) k' := by
  unfold code at hk
  iterate 18 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, pi_ty_rd_out] at h
  exact ⟨_, h⟩

theorem nn_i_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "nn_i") []) k' := by
  unfold code at hk
  iterate 15 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, nn_i_out] at h
  exact ⟨_, h⟩

theorem nm_rd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "nm_rd") []) k' := by
  unfold code at hk
  iterate 12 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, nm_rd_out] at h
  exact ⟨_, h⟩

theorem ns_rd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "ns_rd") []) k' := by
  unfold code at hk
  iterate 9 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, ns_rd_out] at h
  exact ⟨_, h⟩

theorem nn_rd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "nn_rd") []) k' := by
  unfold code at hk
  iterate 6 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, nn_rd_out] at h
  exact ⟨_, h⟩

theorem cn_rd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "cn_rd") []) k' := by
  unfold code at hk
  iterate 3 replace hk := hk.append_left
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, cn_rd_out] at h
  exact ⟨_, h⟩

theorem cl_rd_at [XHost] {k : Nat} (hk : XInfixAt code k) : ∃ k', XInfixAt (outR (.of "cl_rd") []) k' := by
  unfold code at hk
  rw [List.append_assoc, List.append_assoc] at hk
  have h := hk.append_right
  rw [← List.append_assoc, cl_rd_out] at h
  exact ⟨_, h⟩

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
