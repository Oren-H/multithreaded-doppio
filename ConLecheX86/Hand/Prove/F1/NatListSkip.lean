import ConLecheX86.Prove.F1.NatList

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Hand.Prove.F1.NatListSkip

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.NatList (Args put Cells Res AccX natListC Inv Cont ro_split rd_from lineInv_drop wpS_rd
  nolf_one put_nil getD_zero line_cons_of line_ne_cons line_open grant32 nl_ret any_frame nl_rej words_at put_length
  put_snoc_split nl_end getD_dropk top_next len_next all_next ofNat_add2 pre_eq line_drop_eq nolf_add nolf_succ
  drop_drop' cont_open value_empty cont_step value_end)

/-- The facts at `pi_natlist__open_ok`: the cursor `c` after the opening bracket and the whitespace after it. -/
def OpenF (x : Args) (c : Nat) : Prop :=
  c ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take c ∧ line x.L = 0x5B :: line (x.L.drop 1) ∧
    ConLeche.Json.skipWs (line (x.L.drop 1)) = line (x.L.drop c)

variable [XHost]

/-! ## Helpers -/

omit [XHost] in
theorem getD_at {L : List (BitVec 8)} {k : Nat} (h : k < L.length) : L.getD k 0#8 = L[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

omit [XHost] in
theorem getD_drop0 {L : List (BitVec 8)} {c : Nat} (h : c < L.length) : (L.drop c).getD 0 0#8 = L[c] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem h, Option.getD_some]

omit [XHost] in
/-- No LF before the cursor: the cursor is inside the bytes (the line's LF comes at or after it). -/
theorem lt_of_nolf {L : List (BitVec 8)} {c : Nat} (hL : LineInv L) (h : 0x0A#8 ∉ L.take c) :
    c < L.length := by
  obtain ⟨⟨e, -, hlen⟩, -⟩ := lineInv_drop hL h
  simp only [List.length_drop] at hlen
  omega

omit [XHost] in
/-- A byte above `0x20` is no JSON whitespace byte and no LF. -/
theorem gt32_ws {b : BitVec 8} (h : 32 < b.toNat) : ¬ SkipWs.IsWsB b ∧ b ≠ 0x0A#8 := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl) <;> exact absurd h (by decide)
  · rintro rfl; exact absurd h (by decide)

omit [XHost] in
/-- At a byte above `0x20`, con-leche's `skipWs` leaves the line as it is. -/
theorem skipWs_gt32 {L : List (BitVec 8)} {c : Nat} (hc : c < L.length) (h : 32 < (L[c]).toNat) :
    ConLeche.Json.skipWs (line (L.drop c)) = line (L.drop c) := by
  obtain ⟨hnot, hlf⟩ := gt32_ws h
  rw [ConLeche.Json.skipWs, line_of_ne hc hlf, List.dropWhile_cons, SkipWs.not_isWs_json_of hnot hlf]
  first | rfl | simp

omit [XHost] in
/-- The taken `ja` after `cmpb $32`: the byte is above `0x20`. -/
theorem gt32_of_ult {b : BitVec 8} (h : (32#8).ult b = true) : 32 < b.toNat := by
  simpa [BitVec.ult] using h

/-! ## The regions -/

end ConLecheX86.Hand.Prove.F1.NatListSkip
