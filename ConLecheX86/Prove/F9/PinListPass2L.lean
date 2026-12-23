import ConLecheX86.Prove.F9.PinListPass2Base
import ConLecheX86.Prove.F9.BasisHitAt
import ConLecheX86.Prove.F9.BlkMember

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.Prove.F9.PinList

/-! ## Small word facts -/

theorem l_ult_ofNat (j : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    j.ult (BitVec.ofNat 64 n) = decide (j.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem l_ne_ofNat {j : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : ¬ j = BitVec.ofNat 64 n) :
    j.toNat ≠ n := by
  intro e; apply h; apply BitVec.eq_of_toNat_eq; rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem l_eq_ofNat {j : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : j = BitVec.ofNat 64 n) :
    j.toNat = n := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-! ## The member walk of PASS 2 -/

theorem l_mw_cons (c : CInfoH) (l : List CInfoH) :
    membersWords (c :: l) = ciWords c + membersWords l := rfl

theorem l_ciWords_ge (c : CInfoH) : 4 ≤ ciWords c := by
  cases c <;> simp only [ciWords] <;> omega

theorem l_mw_take_le : ∀ (l : List CInfoH) (i : Nat), membersWords (l.take i) ≤ membersWords l
  | [], _ => by simp
  | _ :: _, 0 => by
      simp only [List.take_zero, l_mw_cons]
      exact Nat.le_add_left _ _
  | c :: l, i + 1 => by
      have := l_mw_take_le l i
      simp only [List.take_succ_cons, l_mw_cons]
      omega

/-- The level-parameter list of a member sits at the high half of its word 1. -/
theorem l_lps_of_member {ws : List (BitVec 64)} {top p : Nat} {c : CInfoH}
    (h : MemberAt ws top p c) : LpsAt ws top (hi32 ws (p + 1)) c.cv.lps := by
  have e : hi32 ws (p + 1) = (ws.getD (p + 1) 0#64).toNat / 2 ^ 32 := hi32_eq ws (p + 1)
  cases c with
  | indInfo cv caps => obtain ⟨-, -, ⟨-, h2, -⟩, -⟩ := h; rw [e]; exact h2
  | ctorInfo cv nP nF T => obtain ⟨-, ⟨-, h2, -⟩, -⟩ := h; rw [e]; exact h2
  | recInfo cv major pre isK rules => obtain ⟨-, ⟨-, h2, -⟩, -⟩ := h; rw [e]; exact h2
  | axiomInfo _ => exact h.elim
  | defnInfo _ _ _ => exact h.elim
  | thmInfo _ => exact h.elim

/-! ## `lps_eq`'s answer on the two slices is the equality of `lpsL` -/

theorem l_map_toNat_inj : ∀ {u v : List (BitVec 32)},
    u.map BitVec.toNat = v.map BitVec.toNat → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: u, b :: v, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [BitVec.eq_of_toNat_eq h.1, l_map_toNat_inj h.2]

/-- The `|l|` cells after cell `2L` of `halves ws`, as a list of naturals, ARE `lpsL ws L`. -/
theorem l_sl_lpsL (ws : List (BitVec 64)) (L : Nat)
    (h : 2 * L + 1 + u32At ws L 0 ≤ 2 * ws.length) :
    (LpsEqRW.sl (halves ws) (2 * L + 1) (u32At ws L 0)).map BitVec.toNat = lpsL ws L := by
  have hlen : (halves ws).length = 2 * ws.length := halves_length ws
  have hb : 2 * L + 1 + u32At ws L 0 ≤ (halves ws).length := by omega
  have hsl := LpsEqRW.sl_length hb
  apply List.ext_getElem
  · rw [List.length_map, hsl, lpsL, List.length_map, List.length_range]
  · intro k h1 h2
    rw [List.length_map, hsl] at h1
    have ek : (LpsEqRW.sl (halves ws) (2 * L + 1) (u32At ws L 0))[k]'(by rw [hsl]; exact h1) =
        (halves ws).getD (2 * L + (k + 1)) 0#32 := by
      simp only [LpsEqRW.sl, List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show 2 * L + (k + 1) < (halves ws).length by omega)]
      congr 1
      omega
    simp only [List.getElem_map, lpsL, List.getElem_range]
    rw [ek, halves_getD]

/-- **The bridge**: `lps_eq`'s answer about the two slices of `halves bw` is the test `linkOkM_ctor` asks
for.  The two lists may be the SAME list; nothing here says they lie apart. -/
theorem l_slices_iff (ws : List (BitVec 64)) (L L' : Nat)
    (h : 2 * L + 1 + u32At ws L 0 ≤ 2 * ws.length)
    (h' : 2 * L' + 1 + u32At ws L' 0 ≤ 2 * ws.length) :
    (LpsEqRW.sl (halves ws) (2 * L + 1) (u32At ws L 0) =
        LpsEqRW.sl (halves ws) (2 * L' + 1) (u32At ws L' 0)) ↔ lpsL ws L = lpsL ws L' := by
  constructor
  · intro e
    rw [← l_sl_lpsL ws L h, ← l_sl_lpsL ws L' h', e]
  · intro e
    refine l_map_toNat_inj ?_
    rw [l_sl_lpsL ws L h, l_sl_lpsL ws L' h', e]

variable [XHost]

/-! ## A member's level-parameter list, inside BLOCK -/

/-! ## The existentials of the cuts' memory, inside a `wpS` -/

/-! ## The frame may be read and written -/

/-- A scaled index of eight bytes, as `leaq (%rax,%rcx,8)` leaves it. -/
theorem l_scale8 (a c : BitVec 64) (n : Nat) (hc : c.toNat = n) (hn : n < 2 ^ 32) :
    a + c * 8#64 = a + BitVec.ofNat 64 (8 * n) := by
  subst hc
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := c.isLt
  omega

/-- The high half of a word, as `movl 12(%rbx), %ecx` leaves it in a 64-bit register. -/
theorem l_hi_toNat (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = w.toNat / 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  omega

/-- Member 0's list address, as `movl 12(%rbx), %ecx; leaq (%rax,%rcx,8), %rax` leaves it in `rax`. -/
theorem l_lp0 (bb : BitVec 64) (ws : List (BitVec 64)) (o k : Nat) (ho : 8 * o + 20 < 2 ^ 64)
    (hk : o + 2 = k) :
    bb + BitVec.setWidth 64 (BitVec.setWidth 32
          (ws.getD (((BitVec.ofNat 64 (8 * o)).toNat + 20) / 8) 0#64 >>>
            (8 * (((BitVec.ofNat 64 (8 * o)).toNat + 20) % 8)))) * 8#64
      = bb + BitVec.ofNat 64 (8 * hi32 ws k) := by
  have he : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by
    simp only [BitVec.toNat_ofNat]; omega
  rw [he, show (8 * o + 20) / 8 = k from by omega, show (8 * o + 20) % 8 = 4 from by omega,
    show (8 * 4 : Nat) = 32 from rfl]
  refine l_scale8 _ _ _ ?_ ?_
  · rw [l_hi_toNat, hi32_eq]
  · rw [hi32_eq]
    have := (ws.getD k 0#64).isLt
    omega

/-- A 64-bit read of a cell of the memory. -/
theorem l_rd64 {Q : SepProp} {a : BitVec 64} {v : BitVec 64}
    (h : ∃ F : SepProp, Q ⊢ (a ↦₆₄ v) ∗ F) : MemRd (SepProp.Satisfies Q) a .W64 v := by
  obtain ⟨F, h⟩ := h; exact MemRd.of_pts64 h

/-- A 32-bit read of cell `q` of a list of 32-bit cells. -/
theorem l_rd_slot {Q : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {q : Nat}
    (h : ∃ F : SepProp, Q ⊢ X86WP.Heap.pointsToWords32 a vs ∗ F)
    (hea : ea = a + BitVec.ofNat 64 (4 * q))
    (hq : q < vs.length) : MemRd (SepProp.Satisfies Q) ea .W32 (vs.getD q 0#32) := by
  obtain ⟨F, h⟩ := h; exact BasisHitAt.rd_slot h hea hq

/-- A 32-bit read of the high half of word `q` of a word list. -/
theorem l_rd_hi {Q : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {q : Nat}
    (h : ∃ F : SepProp, Q ⊢ (a ↦₆₄* ws) ∗ F) (hea : ea = a + BitVec.ofNat 64 (8 * q) + 4#64)
    (hq : q < ws.length) :
    MemRd (SepProp.Satisfies Q) ea .W32 ((ws.getD q 0#64 >>> 32).setWidth 32) := by
  obtain ⟨F, h⟩ := h; exact BlkMember.rd_hi h hea hq

/-- **A return is a return in the X form too**: `Contract.Outcome`'s first disjunct names only `post` and
`res`, and `Exh.exh` changes only `ends`. -/
theorem l_outX {α : Type} {c : Contract α} {d : Nat} {x : α} {R : SepProp} {ra : Int64}
    {t : MachineData} {st : MachineState}
    (h : st.pc = ra ∧
      Kraken.X64.SysV.Ret d (SepProp.Satisfies (c.post x t.noMem st.data.noMem ∗ R)) ra t st.data ∧
      Kept t st.data ∧ c.res x t.noMem st.data.noMem) :
    (Exh.exh c).Outcome d x R ra t st := Or.inl h

/-- `rbx` after `leaq 8(%rdi), %rbx`. -/
theorem l_add8 (a : BitVec 64) (n : Nat) :
    a + BitVec.ofNat 64 n + 8#64 = a + BitVec.ofNat 64 (n + 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `12(%rbx)` with `rbx = a + 8 m`: the high half of word `m + 1`. -/
theorem l_addr_hi1 (a : BitVec 64) (m : Nat) :
    a + BitVec.ofNat 64 (8 * m) + 12#64 = a + BitVec.ofNat 64 (8 * (m + 1)) + 4#64 := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- A constant offset added to an address that is already an offset of a base. -/
theorem l_addk (a : BitVec 64) (n k : Nat) (hk : k < 2 ^ 64) :
    a + BitVec.ofNat 64 n + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (n + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## The region of the cut `pin_list_ok__l` (the member loop) -/

end ConLecheX86.Prove.F9.PinList
