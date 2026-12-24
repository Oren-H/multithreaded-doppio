-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.Drv.CheckBlockModel
open Kraken.X64

namespace ConLecheX86.Prove.F11.Drv.PartNameNodup

open ConLecheX86.Model ConLecheX86.Model.Ind

/-- **The guard IS `Nodup`, at handles.** Both directions, as `BT.name_nodup_iff` has them for decoded
names. -/
theorem nameNodup_iff : ∀ l : List Handle, nameNodup l = true ↔ l.Nodup
  | [] => ⟨fun _ => List.nodup_nil, fun _ => rfl⟩
  | n :: ns => by
    simp only [nameNodup, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons,
      nameNodup_iff ns]
    constructor
    · intro h
      refine ⟨fun hm => ?_, h.2⟩
      have hc : ns.contains n = true := List.contains_iff_mem.mpr hm
      rw [hc] at h
      exact Bool.noConfusion h.1
    · intro h
      refine ⟨?_, h.2⟩
      cases hcc : ns.contains n with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hcc) h.1

/-- The direction the producer needs: the checker's accepting guard gives the Prop. -/
theorem nodup_of_nameNodup {l : List Handle} (h : nameNodup l = true) : l.Nodup :=
  (nameNodup_iff l).mp h

theorem bridge : ∀ l : List Handle, nameNodup l = true → l.Nodup :=
  fun _ h => nodup_of_nameNodup h

end ConLecheX86.Prove.F11.Drv.PartNameNodup
