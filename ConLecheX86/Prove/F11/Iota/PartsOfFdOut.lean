import ConLecheX86.Prove.F11.Iota.PartsOfCuts
import ConLecheX86.Prove.F11.Iota.PartsOfFdExit
import ConLecheX86.Prove.F11.CrestForms
import ConLecheX86.Prove.F11.G0.Strip
import ConLecheX86.Prove.F7.KArm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.PartsOf

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
open ConLecheX86.Prove.F11.G0 (cells32 IbOut StripOut LArgs bodyOr0)
open ConLecheX86.Prove.F11.G0.Strip (cells32_length iblist_snoc bv_eq_add split4 low32_toNat)

namespace Fd2

/-- `rax`'s low half as the cell of a handle. -/
theorem sw32_ofNat {r : BitVec 64} {q : Nat} (h : r.toNat = q) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 q := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]

theorem nat_lt {x y : Nat} (h : x < y) : x < y := h

/-- A handle put into `edi` (`movl 32(%rsp), %edi` from a 64-bit cell) and read back as a number is itself.
Stated as ONE theorem with its bound, for the reason given at `cell_setWidth`: `omega` at the use site does not
see a `Handle`-typed bound on the same atom as the goal's. -/
theorem sw32_id {d : Nat} (h32 : d < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 d))).toNat = d := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem acc_mono [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; omega

/-- The `j`-th u32 cell of a W_IB list of handles. -/
theorem cells32_getD {hs : List Handle} {j : Nat} (hj : j < hs.length) :
    (cells32 hs).getD j 0#32 = BitVec.ofNat 32 hs[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [cells32_length]; exact hj),
    Option.getD_some]
  simp only [cells32, List.getElem_map]

/-- The u32 cell `j` of a W_IB list, widened back to 64 bits, is the handle itself. Stated as ONE theorem
because `omega` inside a region does not see a `Handle`-typed bound on `hs[j]` as a bound on the SAME atom
as the `hs[j]` of the goal: both occurrences have to be elaborated in one statement. -/
theorem cell_setWidth {hs : List Handle} {j d : Nat} (hj : j < hs.length) (hd : hs[j] = d)
    (h32 : d < 2 ^ 32) {b : BitVec 64} (hb : b.toNat = j) :
    (BitVec.setWidth 64 ((cells32 hs).getD b.toNat 0#32)).toNat = d := by
  rw [hb, cells32_getD hj, hd, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A 64-bit register's low half widened back, with the value's bound in the SAME statement (`sw32_id`'s
reason): `movl %edx, %edi` keeps a handle. -/
theorem sw32_reg {r : BitVec 64} {d : Nat} (hr : r.toNat = d) (h32 : d < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = d := by
  simp only [BitVec.toNat_setWidth, hr]
  omega

/-- A pure factor of the memory assertion is a fact. -/
theorem sat_pure [XHost] {Q F : SepProp} {m : Mem 64} {p : Prop} (hq : Q ⊢ ⌜p⌝ ∗ F) (hm : m ⊨ Q) : p := by
  obtain ⟨hp, hh, -⟩ := hm
  obtain ⟨-, -, -, -, ⟨-, hpp⟩, -⟩ := hq hp hh
  exact hpp

/-- A pure factor of the precondition is a fact of the continuation (`wpS` is `∀ m, M m → ...`). -/
theorem wpS_pure [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {φ : Prop} (hq : P ⊢ ⌜φ⌝ ∗ F)
    (kk : φ → X86WP.wpS p Q E s (SepProp.Satisfies P)) : X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  by_cases hφ : φ
  · exact kk hφ
  · intro m hm; exact absurd (sat_pure hq hm) hφ

/-- An existential factor of the memory assertion names a witness. -/
theorem sat_ex [XHost] {α : Sort _} {P : α → SepProp} {m : Mem 64} (h : m ⊨ ∃∗ x, P x) : ∃ x, m ⊨ P x := by
  obtain ⟨hh, ⟨x, hp⟩, hk⟩ := h
  exact ⟨x, hh, hp, hk⟩

/-- An existential factor of the precondition names a witness for the continuation (`ib_alloc`'s fresh bytes
read as u32 cells: `spine_fill`'s buffer). -/
theorem wpS_sepExists [XHost] {α : Sort _} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {f : α → SepProp}
    (he : P ⊢ ∃∗ x, f x) (kk : ∀ x, X86WP.wpS p Q E s (SepProp.Satisfies (f x))) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨x, hx⟩ := sat_ex (SepProp.Satisfies.mono he hm)
  exact kk x m hx

theorem numArgsS_le {st : ConLecheX86.Model.Store} : ∀ (N : Nat) {h : Handle} {n k : Nat}, h < N →
    ConLecheX86.Model.Red.numArgsS st h n = some k → k ≤ n + h
  | 0, _, _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, n, k, hh, hk => by
    cases hv : st.viewE? h with
    | none => rw [ConLecheX86.Model.Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hna : ∃ f b, v = .app f b
      · obtain ⟨f, b, rfl⟩ := hna
        by_cases hf : f < h
        · rw [ConLecheX86.Prove.F5.Spine.numArgsS_app hv hf] at hk
          have := numArgsS_le N (h := f) (by simp only [Handle] at *; omega) hk
          simp only [Handle] at *; omega
        · rw [ConLecheX86.Model.Red.numArgsS, hv] at hk; simp [hf] at hk
      · have hna' : ∀ f b, v ≠ .app f b := fun f b he => hna ⟨f, b, he⟩
        rw [ConLecheX86.Prove.F5.Spine.numArgsS_other hv hna'] at hk
        cases hk; simp only [Handle] at *; omega

theorem appArgsAccS_live {st : ConLecheX86.Model.Store} (hwf : st.WF) :
    ∀ (N : Nat) {h : Handle} {acc r : List Handle}, h < N → (∀ b ∈ acc, LiveE st b) →
      ConLecheX86.Model.Red.appArgsAccS st h acc = some r → ∀ b ∈ r, LiveE st b
  | 0, _, _, _, hh, _, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, acc, r, hh, hacc, hr => by
    cases hv : st.viewE? h with
    | none => rw [ConLecheX86.Model.Red.appArgsAccS, hv] at hr; cases hr
    | some v =>
      by_cases hna : ∃ f b, v = .app f b
      · obtain ⟨f, b, rfl⟩ := hna
        obtain ⟨hf, -, -, hb⟩ := ConLecheX86.Prove.F5.Spine.app_kids hwf hv
        rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf] at hr
        refine appArgsAccS_live hwf N (h := f) (by simp only [Handle] at *; omega) ?_ hr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact hacc x hx
      · have hna' : ∀ f b, v ≠ .app f b := fun f b he => hna ⟨f, b, he⟩
        rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna'] at hr; cases hr; exact hacc

/-- **`ib_alloc`'s rounding fits in the room**: it checks `nbytes ≤ lim - top` and then advances the top by
`round8 nbytes`; with both ends 8-aligned the rounded block still fits. -/
theorem round8_fit {rt rl n : Nat} (h8 : rt % 8 = 0) (hl8 : rl % 8 = 0) (h : rt + n ≤ rl) :
    rt + round8 n ≤ rl := by
  unfold round8
  omega

end Fd2

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.Iota.PartsOf
