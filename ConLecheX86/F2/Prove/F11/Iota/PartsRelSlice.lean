import ConLecheX86.F2.Prove.F11.Iota.ListEqForms
import ConLecheX86.Prove.F9.Halves
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F9.Pin (halves halves_length halves_getD)
open ConLecheX86.Prove.F11.G0 (cells32)

namespace ConLecheX86.F2.Prove.F11.Iota.PartsRelSlice
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

/-! ## The u32 cells of a word list are `halves` -/

/-- **`segU32` is `halves`**: the `k`-th u32 cell of a word list is cell `k` of the list's
u32 halves. -/
theorem segU32_halves (ws : List (BitVec 64)) (k : Nat) :
    segU32 ws k = ((halves ws).getD k 0#32).toNat := by
  have h := halves_getD ws (k / 2) (k % 2)
  rw [show 2 * (k / 2) + k % 2 = k from by omega] at h
  rw [h, show ConLecheX86.Prove.F1.Decl.u32At ws (k / 2) (k % 2) =
      (ws.getD (k / 2 + (k % 2) / 2) 0#64).toNat / 2 ^ (32 * ((k % 2) % 2)) % 2 ^ 32 from rfl,
    show (k % 2) / 2 = 0 from by omega, show (k % 2) % 2 = k % 2 from by omega, Nat.add_zero]
  simp only [segU32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## The slice a `SegList` occupies -/

theorem seg_bound {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Handle}
    (hseg : SegList base ws a hs) (hne : hs ≠ []) : (a - base.toNat) / 4 + hs.length ≤ 2 * ws.length := by
  obtain ⟨hba, -, hin⟩ := hseg.1 hne
  omega

/-- **The slice a `SegList` occupies IS its handles as u32 cells.** -/
theorem slice_eq_cells {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Handle}
    (hseg : SegList base ws a hs) (hb8 : base.toNat % 8 = 0) :
    ((halves ws).drop ((a - base.toNat) / 4)).take hs.length = cells32 hs := by
  clear hb8
  by_cases hne : hs = []
  · subst hne; simp [cells32]
  have hbd : (a - base.toNat) / 4 + hs.length ≤ 2 * ws.length := seg_bound hseg hne
  apply List.ext_getElem
  · simp only [cells32, List.length_map, List.length_take, List.length_drop, halves_length]
    omega
  · intro j h1 h2
    have hj : j < hs.length := by simpa [cells32] using h2
    have hlt : (a - base.toNat) / 4 + j < (halves ws).length := by
      rw [halves_length]; omega
    have hb : hs[j] < 2 ^ 32 := seg_lt hseg hj
    refine BitVec.eq_of_toNat_eq ?_
    have hg : (((halves ws).drop ((a - base.toNat) / 4)).take hs.length)[j]'h1
        = (halves ws)[(a - base.toNat) / 4 + j]'hlt := by
      rw [List.getElem_take, List.getElem_drop]
    have hd : (halves ws).getD ((a - base.toNat) / 4 + j) 0#32
        = (halves ws)[(a - base.toNat) / 4 + j]'hlt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, ← hd, ← segU32_halves, hseg.2 j hj]
    simp only [cells32, List.getElem_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

/-! ## `cells32` is injective on handles -/

/-- **`cells32` is injective** on lists of handles below `2 ^ 32`. -/
theorem cells32_inj {as bs : List Handle} (ha : ∀ h ∈ as, h < 2 ^ 32) (hb : ∀ h ∈ bs, h < 2 ^ 32)
    (h : cells32 as = cells32 bs) : as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => simp [cells32] at h
  | cons a as ih =>
    cases bs with
    | nil => simp [cells32] at h
    | cons b bs =>
      simp only [cells32, List.map_cons, List.cons.injEq] at h
      have hab : a = b := by
        have e := congrArg BitVec.toNat h.1
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ha a (by simp)),
          Nat.mod_eq_of_lt (hb b (by simp))] at e
        exact e
      subst hab
      have htl : as = bs :=
        ih (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
          (by simpa [cells32] using h.2)
      rw [htl]

/-- Every handle of a `SegList` is below `2 ^ 32`. -/
theorem seg_mem_lt {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Handle}
    (hseg : SegList base ws a hs) : ∀ h ∈ hs, h < 2 ^ 32 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact seg_lt hseg hi

/-! ## The two together -/

/-! ## The list's pointer from the segment's base -/

/-- **A nonempty `SegList`'s pointer is the base plus four times its cell index**, the form `LS.args` asks of
the two slices. -/
theorem seg_addr {base : BitVec 64} {ws : List (BitVec 64)} {a : Nat} {hs : List Handle} {r : BitVec 64}
    (hseg : SegList base ws a hs) (hb8 : base.toNat % 8 = 0) (hw : 8 * ws.length ≤ 2 ^ 64)
    (hr : r.toNat = a) (hne : hs ≠ []) :
    r = base + BitVec.ofNat 64 (4 * ((a - base.toNat) / 4)) := by
  obtain ⟨hba, hal, hin⟩ := hseg.1 hne
  have hrl := r.isLt
  have hbl := base.isLt
  refine BitVec.eq_of_toNat_eq ?_
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hr]
  rw [Nat.mod_eq_of_lt (show 4 * ((a - base.toNat) / 4) < 2 ^ 64 by omega)]
  omega

end ConLecheX86.F2.Prove.F11.Iota.PartsRelSlice
