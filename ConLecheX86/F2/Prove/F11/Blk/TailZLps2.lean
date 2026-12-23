import ConLecheX86.F2.Prove.F11.Blk.TailRoHalves2
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP.Heap SepProp
open ConLecheX86.Prove.Env.Halves (halves length_halves)
open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## The cells of `halves` -/

theorem zHalvesGetD : ∀ (ws : List (BitVec 64)) (i : Nat),
    ((halves ws).getD i 0#32).toNat = (ws.getD (i / 2) 0#64).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32
  | [], i => by simp [halves]
  | w :: ws, 0 => by
    simp only [halves, List.getD_cons_zero, BitVec.extractLsb'_toNat, Nat.zero_div, Nat.zero_mod,
      Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.shiftRight_zero]
  | w :: ws, 1 => by
    simp only [halves, List.getD_cons_succ, List.getD_cons_zero, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow]
    rfl
  | w :: ws, i + 2 => by
    simp only [halves, List.getD_cons_succ]
    rw [zHalvesGetD ws i, show (i + 2) / 2 = i / 2 + 1 by omega, show (i + 2) % 2 = i % 2 by omega,
      List.getD_cons_succ]

/-- **Cell `2 l + j` of `halves ws` is the j-th u32 of the list at word `l`.** -/
theorem zHalvesU32 (ws : List (BitVec 64)) (l j : Nat) :
    ((halves ws).getD (2 * l + j) 0#32).toNat = ConLecheX86.Prove.F1.Decl.u32At ws l j := by
  rw [zHalvesGetD]
  unfold ConLecheX86.Prove.F1.Decl.u32At
  rw [show (2 * l + j) / 2 = l + j / 2 by omega, show (2 * l + j) % 2 = j % 2 by omega]

theorem zU32Cell {ws : List (BitVec 64)} {l : Nat} (hl : 8 * l < 2 ^ 64) :
    (BitVec.setWidth 32 (ws.getD ((BitVec.ofNat 64 (8 * l)).toNat / 8) 0#64 >>>
        (8 * ((BitVec.ofNat 64 (8 * l)).toNat % 8)))).toNat
      = ConLecheX86.Prove.F1.Decl.u32At ws l 0 := by
  have h1 : (BitVec.ofNat 64 (8 * l)).toNat = 8 * l := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  rw [h1, show 8 * l / 8 = l by omega, show 8 * l % 8 = 0 by omega]
  unfold ConLecheX86.Prove.F1.Decl.u32At
  simp [BitVec.toNat_setWidth]

/-- The same for any u32 index, the byte offset given as a `Nat` the stepping tactic has already folded. -/
theorem zU32CellN {ws : List (BitVec 64)} {l j n : Nat} (hn : n = 8 * l + 4 * j) :
    (BitVec.setWidth 32 (ws.getD (n / 8) 0#64 >>> (8 * (n % 8)))).toNat
      = ConLecheX86.Prove.F1.Decl.u32At ws l j := by
  subst hn
  rw [show (8 * l + 4 * j) / 8 = l + j / 2 by omega,
    show (8 * l + 4 * j) % 8 = 4 * (j % 2) by omega]
  unfold ConLecheX86.Prove.F1.Decl.u32At
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show 8 * (4 * (j % 2)) = 32 * (j % 2) by omega]

/-! ## The handles of a list read out of BLOCK -/

/-- Every handle of a list read out of BLOCK is a u32. -/
theorem zLpsBound {ws : List (BitVec 64)} {l : Nat} {lps : List Handle}
    (hel : ∀ i (hi : i < lps.length), ConLecheX86.Prove.F1.Decl.u32At ws l (i + 1) = lps[i]) :
    ∀ h ∈ lps, h < 2 ^ 32 := by
  intro h hh
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hh
  rw [← hel i hi]
  unfold ConLecheX86.Prove.F1.Decl.u32At
  exact Nat.mod_lt _ (by omega)

/-! ## The run of cells a list occupies -/

/-- **The run of cells past the first `d` handles IS the list's u32 image.** -/
theorem zLpsRun {ws : List (BitVec 64)} {l d : Nat} {lps : List Handle}
    (hfit : 2 * l + 1 + lps.length ≤ 2 * ws.length)
    (hel : ∀ i (hi : i < lps.length), ConLecheX86.Prove.F1.Decl.u32At ws l (i + 1) = lps[i]) :
    ((halves ws).drop (2 * l + 1 + d)).take (lps.length - d) =
      (lps.drop d).map (BitVec.ofNat 32) := by
  have hlen : (halves ws).length = 2 * ws.length := length_halves ws
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_map, hlen]
    omega
  · intro i h1 h2
    have hi1 : i < lps.length - d := by
      have hc := h1
      simp only [List.length_take, List.length_drop, hlen] at hc
      omega
    have hid : d + i < lps.length := by omega
    have hbnd : 2 * l + 1 + d + i < (halves ws).length := by rw [hlen]; omega
    have hL : (((halves ws).drop (2 * l + 1 + d)).take (lps.length - d))[i]
        = (halves ws)[2 * l + 1 + d + i]'hbnd := by
      rw [List.getElem_take, List.getElem_drop]
    have hgd : (halves ws)[2 * l + 1 + d + i]'hbnd = (halves ws).getD (2 * l + 1 + d + i) 0#32 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbnd, Option.getD_some]
    have he : ((halves ws)[2 * l + 1 + d + i]'hbnd).toNat = lps[d + i] := by
      rw [hgd, show 2 * l + 1 + d + i = 2 * l + (d + i + 1) by omega, zHalvesU32]
      exact hel (d + i) hid
    have hb : lps[d + i] < 2 ^ 32 := zLpsBound hel _ (List.getElem_mem hid)
    have hR : ((lps.drop d).map (BitVec.ofNat 32))[i] = BitVec.ofNat 32 lps[d + i] := by
      rw [List.getElem_map, List.getElem_drop]
    rw [hL, hR]
    apply BitVec.eq_of_toNat_eq
    rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

/-! ## The callees' answer, as a fact about the handles -/

/-- The u32 image of a handle list determines it, when the handles are u32s. -/
theorem zMap32_inj : ∀ {xs ys : List Handle}, (∀ h ∈ xs, h < 2 ^ 32) → (∀ h ∈ ys, h < 2 ^ 32) →
    xs.map (BitVec.ofNat 32) = ys.map (BitVec.ofNat 32) → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hxv : x < 2 ^ 32 := hx x (by simp)
    have hyv : y < 2 ^ 32 := hy y (by simp)
    have hxy : x = y := by
      have := congrArg BitVec.toNat h.1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxv, Nat.mod_eq_of_lt hyv] at this
      exact this
    rw [hxy, zMap32_inj (fun h hh => hx h (by simp [hh])) (fun h hh => hy h (by simp [hh])) h.2]

/-- **The callees' test on the cells is the model's test on the handles.** -/
theorem zRun_eq_iff {xs ys : List Handle} (hx : ∀ h ∈ xs, h < 2 ^ 32) (hy : ∀ h ∈ ys, h < 2 ^ 32) :
    (xs.map (BitVec.ofNat 32) = ys.map (BitVec.ofNat 32)) ↔ xs = ys :=
  ⟨zMap32_inj hx hy, fun h => by rw [h]⟩

/-- **Membership in the u32 image is membership in the list**, for a u32 handle. -/
theorem zMem32_iff {xs : List Handle} (hx : ∀ h ∈ xs, h < 2 ^ 32) {h : Handle} (hh : h < 2 ^ 32) :
    (BitVec.ofNat 32 h ∈ xs.map (BitVec.ofNat 32)) ↔ h ∈ xs := by
  constructor
  · intro hm
    obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
    have : k = h := by
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hx k hk),
        Nat.mod_eq_of_lt hh] at this
      exact this
    exact this ▸ hk
  · intro hm; exact List.mem_map.mpr ⟨h, hm, rfl⟩

end ConLecheX86.F2.Prove.F11.Blk.RbTail
