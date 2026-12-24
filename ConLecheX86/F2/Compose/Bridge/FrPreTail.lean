import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F1.IdMaps
import ConLecheX86.Hand.Prove.F0.XlimWord

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F0.Layout (at' at'_add)
open ConLecheX86.Prove.F9.ClCheck (zbytes)
open ConLecheX86.Prove.F1.Apply (xmB)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Hand.Prove.F0.XlimWord (XlOK)

namespace ConLecheX86.F2.Compose.Bridge.FrPreTail

/-- The expressions' map begins where the levels' ends. -/
theorem emap_eq {M : LMap} {L : Nat} (hM : M.Is L) : M.emap = M.lmap + 4 * M.cIdmap := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · rfl
  · show ConLecheX86.F2.Model.Layout.W_ARENA_SM + _ + 8 * ConLecheX86.F2.Prove.F0.LayoutMap.smIdmap L =
      ConLecheX86.F2.Model.Layout.W_ARENA_SM + _ + 4 * ConLecheX86.F2.Prove.F0.LayoutMap.smIdmap L + 4 * ConLecheX86.F2.Prove.F0.LayoutMap.smIdmap L
    omega

/-- **The masks begin where the levels' places end.** -/
theorem xmB_tail {M : LMap} {L xl : Nat} (hM : M.Is L) (hx : XlOK M xl) (h0 : xl ≠ 0) (W : BitVec 64) :
    xmB (at' W M.emap) = at' W M.lmap + BitVec.ofNat 64 (4 * (M.cIdmap - xl)) := by
  obtain h | ⟨rfl, hc⟩ := hx
  · exact absurd h h0
  have e : M.emap = M.lmap + 4 * (M.cIdmap - 134217200) + 536868800 := by rw [emap_eq hM]; omega
  rw [at'_add]
  unfold xmB
  rw [e, ← at'_add]
  generalize at' W (M.lmap + 4 * (M.cIdmap - 134217200)) = p
  exact BitVec.add_sub_cancel p 536868800#64

/-- **The zero bytes of the levels' whole map are its places and the expressions' masks, all zero.** -/
theorem tail_split {M : LMap} {L xl : Nat} (hM : M.Is L) (hx : XlOK M xl) (W : BitVec 64) :
    zbytes (at' W M.lmap) (4 * M.cIdmap) =
      ConLecheX86.Prove.Store.pointsToWords32 (at' W M.lmap) (List.replicate (M.cIdmap - xl) 0#32) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (xmB (at' W M.emap)) (List.replicate xl 0#32) := by
  have hw : ∀ (p : BitVec 64) (n : Nat), zbytes p (4 * n) = ConLecheX86.Prove.Store.pointsToWords32 p (List.replicate n 0#32) :=
    fun p n => (ConLecheX86.Prove.F0.Layout.words32_zero p n).symm
  by_cases h0 : xl = 0
  · subst h0
    rw [hw, Nat.sub_zero, List.replicate_zero, ConLecheX86.Prove.Store.pointsToWords32_nil, sepConj_emp]
  · have hc := hx.le.2
    rw [xmB_tail hM hx h0, ← hw, ← hw, show 4 * M.cIdmap = 4 * (M.cIdmap - xl) + 4 * xl by omega]
    exact ConLecheX86.Prove.F0.Layout.zbytes_add _ _ _

/-- The access to the masks, from the access to the levels' whole map. -/
theorem xm_wr [XHost] {M : LMap} {L xl : Nat} (hM : M.Is L) (hx : XlOK M xl) {W : BitVec 64} (h : WrOK (at' W M.lmap) (4 * M.cIdmap)) :
    WrOK (xmB (at' W M.emap)) (4 * xl) := by
  by_cases h0 : xl = 0
  · subst h0
    intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  · have hc := hx.le.2
    rw [xmB_tail hM hx h0]
    exact h.sub (4 * (M.cIdmap - xl)) (4 * xl) (by omega)

end ConLecheX86.F2.Compose.Bridge.FrPreTail
