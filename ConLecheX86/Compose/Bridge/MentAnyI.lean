import ConLecheX86.Compose.Bridge.MentAnyK
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.NestC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.Prove.F11.MentionsGo (mentAnyC MAArgs EntryAfter EntryOK mentKind names bw)
open ConLecheX86.Compose.Bridge.RfvK (walkW kept_split keptOf keptOK_walk kept_walkLen kept_stamps
  keptOf_wb keptOf_gen keptOf_walk)
open ConLecheX86.Compose.Bridge.MentAnyK (names_u32s bw_toNat)
open ConLecheX86.Prove.F11.Nest (restrictC)

namespace ConLecheX86.Compose.Bridge.MentAnyI

variable [XHost]

/-! ## The read-only list -/

omit [XHost] in
theorem u32s_map (vs : List (BitVec 32)) : u32s (vs.map BitVec.toNat) = vs := by
  unfold u32s
  rw [List.map_map]
  conv => rhs; rw [← List.map_id vs]
  refine List.map_congr_left fun a _ => ?_
  apply BitVec.eq_of_toNat_eq
  simp only [Function.comp_apply, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt a.isLt

/-- The facts of a read-only list in a satisfied memory. -/
theorem hsRO_facts {P Q R : SepProp} {L : BitVec 64} {hs : List Handle} {m : Mem 64} (he : P ⊢ HsRO L hs ∗ Q)
    (h : m ⊨ P ∗ R) : ∃ vs : List (BitVec 32), vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length) := by
  have e : P ∗ R ⊢ ∃∗ vs : List (BitVec 32), ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗ anyHeap := by
    refine entails_trans (sepConj_mono_left he) ?_
    unfold HsRO
    simp only [sepConj_assoc, sepExists_sepConj]
    refine sepExists_elim fun vs => Entails.sepExists_right vs ?_
    exact sepConj_mono_right (entails_anyHeap _)
  obtain ⟨_, ⟨vs, hvs⟩, -⟩ := SepProp.Satisfies.mono e h
  dsimp only at hvs
  rw [pure_sepConj] at hvs
  exact ⟨vs, hvs.1⟩

/-- The list opened: its words are `u32s hs`. -/
theorem hsRO_elim (L : BitVec 64) (hs : List Handle) : HsRO L hs ⊢ (L ↦₃₂ᵣ* u32s hs) := by
  unfold HsRO
  refine sepExists_elim fun vs => pure_elim fun hP => ?_
  rw [← hP.1, u32s_map]
  exact entails_refl _

/-- The list closed again. -/
theorem hsRO_intro {L : BitVec 64} {hs : List Handle} (hb : ∀ x ∈ hs, x < 2 ^ 32) (hrd : RdOK L (4 * hs.length)) :
    (L ↦₃₂ᵣ* u32s hs) ⊢ HsRO L hs := by
  unfold HsRO
  refine Entails.sepExists_right (u32s hs) (Entails.pure_right ⟨names_u32s hb, ?_⟩ (entails_refl _))
  rw [List.length_map]; exact hrd

/-! ## The kept tables' access facts at a new walk -/

omit [XHost] in
theorem keptOf_x (k : KeptW) (g : BitVec 32) (ws : List (BitVec 64)) : keptOf k g ws = { k with gen := g, walk := ws } :=
  rfl

theorem keptAcc_keptOf {S B : BitVec 64} {k : KeptW} {g : BitVec 32} {ws : List (BitVec 64)}
    (h : keptAccW S B k) (hl : ws.length = k.walk.length) : keptAccW S B (keptOf k g ws) := by
  unfold keptAccW at *
  rw [keptOf_x]
  dsimp only
  rw [hl]
  exact h

/-! ## The form -/

end ConLecheX86.Compose.Bridge.MentAnyI
