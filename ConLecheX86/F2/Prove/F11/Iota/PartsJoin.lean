import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Iota
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

/-! ## `List.getD` on an append -/

theorem getD_append_left {α : Type _} {l₁ l₂ : List α} {i : Nat} {d : α} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right {α : Type _} {l₁ l₂ : List α} {i : Nat} {d : α} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-! ## The two cells of a segment -/

/-- A word below `|ws1|` is where it was when the list grows on the right. -/
theorem segW_append_left {base : BitVec 64} {ws1 ws2 : List (BitVec 64)} {a : Nat}
    (h : (a - base.toNat) / 8 < ws1.length) :
    segW base (ws1 ++ ws2) a = segW base ws1 a := by
  simp only [segW, getD_append_left h]

/-- A u32 cell below `|ws1|` words is where it was when the list grows on the right. -/
theorem segU32_append_left {ws1 ws2 : List (BitVec 64)} {k : Nat} (h : k / 2 < ws1.length) :
    segU32 (ws1 ++ ws2) k = segU32 ws1 k := by
  simp only [segU32, getD_append_left h]

/-- **The same word, read from the earlier base**: `base'` is `base` plus `|ws1|` words, so the word index grows
by exactly `|ws1|` and lands in `ws2` unchanged. -/
theorem segW_append_right {base base' : BitVec 64} {ws1 ws2 : List (BitVec 64)} {a : Nat}
    (hb : base'.toNat = base.toNat + 8 * ws1.length) (ha : base'.toNat ≤ a) :
    segW base (ws1 ++ ws2) a = segW base' ws2 a := by
  have e1 : a - base.toNat = (a - base'.toNat) + 8 * ws1.length := by omega
  have e2 : (a - base.toNat) / 8 = (a - base'.toNat) / 8 + ws1.length := by
    rw [e1, Nat.add_mul_div_left _ _ (by decide : 0 < 8)]
  simp only [segW, e2]
  rw [getD_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]

/-- **The same u32 cell, read from the earlier base**: `|ws1|` words are `2 |ws1|` cells. -/
theorem segU32_append_right {ws1 ws2 : List (BitVec 64)} {k : Nat} :
    segU32 (ws1 ++ ws2) (k + 2 * ws1.length) = segU32 ws2 k := by
  have e1 : (k + 2 * ws1.length) / 2 = k / 2 + ws1.length :=
    Nat.add_mul_div_left _ _ (by decide : 0 < 2)
  have e2 : (k + 2 * ws1.length) % 2 = k % 2 := by omega
  simp only [segU32, e1, e2]
  rw [getD_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]

/-! ## Records and lists -/

theorem SegRec_append_left {base : BitVec 64} {ws1 ws2 : List (BitVec 64)} {R k : Nat}
    (h : SegRec base ws1 R k) : SegRec base (ws1 ++ ws2) R k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  simp only [List.length_append]
  omega

theorem SegRec_append_right {base base' : BitVec 64} {ws1 ws2 : List (BitVec 64)} {R k : Nat}
    (hb : base'.toNat = base.toNat + 8 * ws1.length) (h : SegRec base' ws2 R k) :
    SegRec base (ws1 ++ ws2) R k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, h2, ?_⟩
  simp only [List.length_append]
  omega

/-- A u32 list of the segment is the same list when the words grow on the right: its own bounds put every cell
it names below `|ws1|` words. -/
theorem SegList_append_left {base : BitVec 64} {ws1 ws2 : List (BitVec 64)} {a : Nat} {hs : List Nat}
    (h : SegList base ws1 a hs) : SegList base (ws1 ++ ws2) a hs := by
  obtain ⟨hbd, hu⟩ := h
  refine ⟨fun hne => ?_, fun j hj => ?_⟩
  · obtain ⟨p1, p2, p3⟩ := hbd hne
    refine ⟨p1, p2, ?_⟩
    simp only [List.length_append]
    omega
  · have hne : hs ≠ [] := by
      intro he
      rw [he] at hj
      exact absurd hj (by simp)
    obtain ⟨p1, -, p3⟩ := hbd hne
    rw [segU32_append_left (by omega)]
    exact hu j hj

/-- A u32 list of the second piece, read from the earlier base. -/
theorem SegList_append_right {base base' : BitVec 64} {ws1 ws2 : List (BitVec 64)} {a : Nat}
    {hs : List Nat} (hb : base'.toNat = base.toNat + 8 * ws1.length) (h : SegList base' ws2 a hs) :
    SegList base (ws1 ++ ws2) a hs := by
  obtain ⟨hbd, hu⟩ := h
  refine ⟨fun hne => ?_, fun j hj => ?_⟩
  · obtain ⟨p1, p2, p3⟩ := hbd hne
    refine ⟨by omega, p2, ?_⟩
    simp only [List.length_append]
    omega
  · have hne : hs ≠ [] := by
      intro he
      rw [he] at hj
      exact absurd hj (by simp)
    obtain ⟨p1, -, -⟩ := hbd hne
    have ek : (a - base.toNat) / 4 + j = ((a - base'.toNat) / 4 + j) + 2 * ws1.length := by
      have e1 : a - base.toNat = (a - base'.toNat) + 4 * (2 * ws1.length) := by omega
      rw [e1, Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
      omega
    rw [ek, segU32_append_right]
    exact hu j hj

/-! ## The parts record in the joined room words -/

/-- **The first callee's record in the joined words**: same base, same address, a longer word list. -/
theorem PartsIn_append_left {base : BitVec 64} {ws1 ws2 : List (BitVec 64)} {P : Nat} {p : IIotaParts}
    {pd : List Handle} (h : PartsIn base ws1 P p pd) : PartsIn base (ws1 ++ ws2) P p pd := by
  obtain ⟨hR, h8, hFD, h24, hIDX, h32, h48, hPAR, h64, hPD⟩ := h
  obtain ⟨q1, q2, q3⟩ := id hR
  have e : ∀ x : Nat, P ≤ x → x + 8 ≤ P + 72 → segW base (ws1 ++ ws2) x = segW base ws1 x := by
    intro x hx1 hx2
    exact segW_append_left (by omega)
  refine ⟨SegRec_append_left hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e (P + 8) (by omega) (by omega)]; exact h8
  · rw [e P (by omega) (by omega)]; exact SegList_append_left hFD
  · rw [e (P + 24) (by omega) (by omega)]; exact h24
  · rw [e (P + 16) (by omega) (by omega)]; exact SegList_append_left hIDX
  · rw [e (P + 32) (by omega) (by omega)]; exact h32
  · rw [e (P + 48) (by omega) (by omega)]; exact h48
  · rw [e (P + 40) (by omega) (by omega)]; exact SegList_append_left hPAR
  · rw [e (P + 64) (by omega) (by omega)]; exact h64
  · rw [e (P + 56) (by omega) (by omega)]; exact SegList_append_left hPD

/-- **The second callee's record in the joined words**: same address, read from the earlier base `base`, with
`base'` one `ws1` above it. -/
theorem PartsIn_append_right {base base' : BitVec 64} {ws1 ws2 : List (BitVec 64)} {P : Nat}
    {p : IIotaParts} {pd : List Handle} (hb : base'.toNat = base.toNat + 8 * ws1.length)
    (h : PartsIn base' ws2 P p pd) : PartsIn base (ws1 ++ ws2) P p pd := by
  obtain ⟨hR, h8, hFD, h24, hIDX, h32, h48, hPAR, h64, hPD⟩ := h
  obtain ⟨q1, q2, q3⟩ := id hR
  have e : ∀ x : Nat, base'.toNat ≤ x → segW base (ws1 ++ ws2) x = segW base' ws2 x :=
    fun x hx => segW_append_right hb hx
  refine ⟨SegRec_append_right hb hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e (P + 8) (by omega)]; exact h8
  · rw [e P (by omega)]; exact SegList_append_right hb hFD
  · rw [e (P + 24) (by omega)]; exact h24
  · rw [e (P + 16) (by omega)]; exact SegList_append_right hb hIDX
  · rw [e (P + 32) (by omega)]; exact h32
  · rw [e (P + 48) (by omega)]; exact h48
  · rw [e (P + 40) (by omega)]; exact SegList_append_right hb hPAR
  · rw [e (P + 64) (by omega)]; exact h64
  · rw [e (P + 56) (by omega)]; exact SegList_append_right hb hPD

example {rt : BitVec 64} {ws1 ws2 : List (BitVec 64)} {Q' : Nat} {p' : IIotaParts}
    (h : PartsIn rt ws1 Q' p' []) : PartsIn rt (ws1 ++ ws2) Q' p' [] :=
  PartsIn_append_left h

example {rt rt1 : BitVec 64} {ws1 ws2 : List (BitVec 64)} {Q : Nat} {p : IIotaParts} {pd : List Handle}
    (hrt1 : rt1.toNat = rt.toNat + 8 * ws1.length) (h : PartsIn rt1 ws2 Q p pd) :
    PartsIn rt (ws1 ++ ws2) Q p pd :=
  PartsIn_append_right hrt1 h

/-! ## The parts record `ib_iota_parts_of` made, in the joined room words -/

/-- **`ib_iota_parts_of`'s record in the joined words**: same room base, same address, a longer word list. The
PAR clause reads the CALLER's segment (`base`, `ws`) and is untouched by the room's growth. -/
theorem PartsOfIn_append_left {base : BitVec 64} {ws : List (BitVec 64)} {R : Nat} {rt : BitVec 64}
    {ws1 ws2 : List (BitVec 64)} {P : Nat} {p : IIotaParts}
    (h : PartsOfIn base ws R rt ws1 P p) : PartsOfIn base ws R rt (ws1 ++ ws2) P p := by
  obtain ⟨hR, h8, hFD, h24, hIDX, h32, h40, h48, h56, h64⟩ := h
  obtain ⟨q1, q2, q3⟩ := id hR
  have e : ∀ x : Nat, P ≤ x → x + 8 ≤ P + 72 → segW rt (ws1 ++ ws2) x = segW rt ws1 x := by
    intro x hx1 hx2
    exact segW_append_left (by omega)
  refine ⟨SegRec_append_left hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e (P + 8) (by omega) (by omega)]; exact h8
  · rw [e P (by omega) (by omega)]; exact SegList_append_left hFD
  · rw [e (P + 24) (by omega) (by omega)]; exact h24
  · rw [e (P + 16) (by omega) (by omega)]; exact SegList_append_left hIDX
  · rw [e (P + 32) (by omega) (by omega)]; exact h32
  · rw [e (P + 40) (by omega) (by omega)]; exact h40
  · rw [e (P + 48) (by omega) (by omega)]; exact h48
  · rw [e (P + 56) (by omega) (by omega)]; exact h56
  · rw [e (P + 64) (by omega) (by omega)]; exact h64

end ConLecheX86.F2.Prove.F11.Iota
