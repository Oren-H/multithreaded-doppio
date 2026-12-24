import ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Prove.F0.ZoneRoom

open ConLecheX86.F2.Prove.F0.LayoutMap

theorem zone_room {M : LMap} {L z : Nat} (hz : z ≤ 2 ^ 28) (hM : M.Is L) (hL : L < ConLecheX86.F2.Model.Layout.W_END) :
    M.arenaLimit + z + 2 ≤ M.arenaWords := by
  rcases hM with ⟨rfl, h⟩ | ⟨rfl, h, -⟩
  · exact absurd hL (Nat.not_lt.mpr h)
  · have h1 := smHoist_end h
    have h2 : 134217728 ≤ smIdmap L := by
      unfold smIdmap
      split <;> decide
    have h3 : ConLecheX86.F2.Model.Layout.C_HOISTIX_SM = 268435456 := rfl
    show smArenaLimit L + z + 2 ≤ smArenaWords L
    rw [h3] at h1
    omega

end ConLecheX86.F2.Prove.F0.ZoneRoom
