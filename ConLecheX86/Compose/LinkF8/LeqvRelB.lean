import ConLecheX86.Compose.LinkF8.Rule
import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86.Prove.Lvl.EquivN

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Kept ConLecheX86.Prove.View
open ConLecheX86.Prove.Lvl.EquivN (SlotRel LeqvRel)

namespace ConLecheX86.Compose.LinkF8

theorem lo32_lt (a : BitVec 64) : lo32 a < 2 ^ 32 := by
  rw [lo32_eq]; exact Nat.mod_lt _ (by decide)

theorem hi32_lt (a : BitVec 64) : hi32 a < 2 ^ 32 := by
  rw [hi32_eq]
  have := a.isLt
  exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact this)

theorem slotRel_none {w0 w1 : BitVec 64} (h : w0 = 0#64) : SlotRel none w0 w1 := h

theorem slotRel_some {a b : Nat} {r : Bool} {w0 w1 : BitVec 64}
    (h : 1 ≤ a ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ w0 = keyW a b ∧ w1 = BitVec.ofNat 64 (1 + r.toNat)) :
    SlotRel (some ((a, b), r)) w0 w1 := h

theorem slotRel_some_iff {a b : Nat} {r : Bool} {w0 w1 : BitVec 64} :
    SlotRel (some ((a, b), r)) w0 w1 ↔
      (1 ≤ a ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ w0 = keyW a b ∧ w1 = BitVec.ofNat 64 (1 + r.toNat)) :=
  Iff.rfl

/-- A slot of a table with `LeqvVals`, inside the table, against its decoded cell. -/
theorem slotRel_of_cell {q : DImg} (hq : LeqvVals q) {i : Nat} (hi : i < 2 ^ q.lg) :
    SlotRel (leqvCellOf q i) (q.w0 i) (q.w1 i) := by
  have hv := hq i hi
  unfold leqvCellOf DImg.w0 DImg.w1
  generalize q.ws.getD (2 * i) 0#64 = a at hv ⊢
  generalize q.ws.getD (2 * i + 1) 0#64 = b at hv ⊢
  by_cases ha : a = 0#64
  · rw [if_pos ha]; exact slotRel_none ha
  · rw [if_neg ha]
    obtain ⟨h1, hb⟩ := hv ha
    have hkey : a = keyW (lo32 a) (hi32 a) := (eq_keyW_iff (lo32_lt a) (hi32_lt a)).mpr ⟨rfl, rfl⟩
    rcases hb with rfl | rfl
    · have e : bdec (lo32 (1#64 : BitVec 64)) = some false := rfl
      rw [e]
      exact slotRel_some ⟨h1, lo32_lt a, hi32_lt a, hkey, rfl⟩
    · have e : bdec (lo32 (2#64 : BitVec 64)) = some true := rfl
      rw [e]
      exact slotRel_some ⟨h1, lo32_lt a, hi32_lt a, hkey, rfl⟩

theorem leqvRel_of_side {σ : RState} {r q : DImg} (hr : SideRel σ r q) (hq : LeqvVals q) : LeqvRel σ q where
  lg := hr.qlg
  slot i hi := by
    have hc := hr.leqv i
    rw [if_pos (show i < 2 ^ q.lg from hi)] at hc
    rw [hc]
    exact slotRel_of_cell hq hi
  big i hi := by
    have hc := hr.leqv i
    rw [if_neg (show ¬ i < 2 ^ q.lg from by unfold DImg.cap at hi; omega)] at hc
    exact hc

/-- **`LeqvRel` is the view's T12 clause and `LeqvVals`.** -/
theorem side_of_leqvRel {σ : RState} {q : DImg} (hr : LeqvRel σ q) :
    (∀ i, σ.leqvC[i]? = if i < 2 ^ q.lg then leqvCellOf q i else none) ∧ LeqvVals q := by
  refine ⟨fun i => ?_, fun i hi hne => ?_⟩
  · by_cases hi : i < 2 ^ q.lg
    · rw [if_pos hi]
      have hs := hr.slot i hi
      unfold leqvCellOf
      unfold DImg.w0 DImg.w1 at hs
      generalize q.ws.getD (2 * i) 0#64 = a at hs ⊢
      generalize q.ws.getD (2 * i + 1) 0#64 = b at hs ⊢
      cases hcell : σ.leqvC[i]? with
      | none =>
        rw [hcell] at hs
        have ha : a = 0#64 := hs
        rw [if_pos ha]
      | some c =>
        obtain ⟨⟨u, v⟩, r⟩ := c
        rw [hcell] at hs
        obtain ⟨h1, hu, hv, hka, hkb⟩ := slotRel_some_iff.mp hs
        rw [if_neg (by rw [hka]; exact keyW_ne_zero' h1 hu hv)]
        have hk := (eq_keyW_iff (a := a) hu hv).mp hka
        have e : bdec (lo32 b) = some r := by
          rw [hkb]; cases r <;> rfl
        rw [e]
        simp only [Option.map_some, hk.1, hk.2]
    · rw [if_neg hi]
      exact hr.big i (by unfold DImg.cap; omega)
  · have hs := hr.slot i hi
    unfold DImg.w0 DImg.w1 at hs
    cases hcell : σ.leqvC[i]? with
    | none =>
      rw [hcell] at hs
      exact absurd hs hne
    | some c =>
      obtain ⟨⟨u, v⟩, r⟩ := c
      rw [hcell] at hs
      obtain ⟨h1, hu, hv, hka, hkb⟩ := slotRel_some_iff.mp hs
      have hk := (eq_keyW_iff hu hv).mp hka
      refine ⟨by rw [hk.1]; exact h1, ?_⟩
      rw [hkb]
      cases r
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- **After a run that keeps `ruleC` and `sideLog` and leaves T12 in `LeqvRel`** (as `lvl_equiv`'s post), the
whole `SideRel` and `LeqvVals` hold again, T10 the one before. -/
theorem sideRel_of_leqvRel {σ σ0 : RState} {r q0 q : DImg} (h0 : SideRel σ0 r q0) (hrule : σ.ruleC = σ0.ruleC)
    (hlog : σ.sideLog = σ0.sideLog) (hr : LeqvRel σ q) (hok : DOK q) : SideRel σ r q ∧ LeqvVals q := by
  obtain ⟨hl, hv⟩ := side_of_leqvRel hr
  exact ⟨⟨by rw [hlog]; exact h0.rlg, hr.lg, h0.rshape, hok, fun i => by rw [hrule]; exact h0.rule i, hl⟩, hv⟩

end ConLecheX86.Compose.LinkF8
