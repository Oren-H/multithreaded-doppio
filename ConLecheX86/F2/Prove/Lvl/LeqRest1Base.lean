import ConLecheX86.F2.Prove.Lvl.LeqExit
import ConLecheX86.F2.Prove.Lvl.LeqFacts
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Lvl.LeqRest1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel

namespace ConLecheX86.F2.Prove.Lvl.Leq

open ConLecheX86.Hand.Prove.Lvl.LeqLlq (HasLlq)

open ConLecheX86.Prove.Lvl.Leq (msplit toNat_sub_k toNat_add_k split56 frame56 r1_succ_kid r1_param_lt r1_imax_kids
  r1_ofNat32_ne r1_pack_ne r1_msb_false r1_msb_true r1_sub1 r1_add1 r1stops)

variable [XHost]

omit [XHost] in
/-- The first field of a level node as a unit (`movl 8(%r15,%rbx,4)`, `cmpl 8(%r15,%rbp,4)`): unit `h + 2`. -/
theorem r1_lo {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD (h + 2) 0#32 = BitVec.ofNat 32 a :=
  (u64At_pack hf ha hb).1

omit [XHost] in
/-- The register a 32-bit load of the first field leaves (`movl 8(%r15,%rbx,4), %ebx`). -/
theorem r1_lo64 {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (BitVec.setWidth 64 (us.getD (h + 2) 0#32)).toNat = a :=
  unit_val (u64At_pack hf ha hb).1 ha

omit [XHost] in
theorem tagL_lt (v : NodeL) : tagOf (.l v) < 256 := by cases v <;> simp [tagOf]

/-! ## The shapes of the arms -/

omit [XHost] in
theorem r1_c_pp {vl vr : NodeL} (h : rcase vl vr = .pp) : ∃ a b, vl = .param a ∧ vr = .param b := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

omit [XHost] in
theorem r1_c_pz {vl vr : NodeL} (h : rcase vl vr = .pz) : ∃ a, vl = .param a ∧ vr = .zero := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

omit [XHost] in
theorem r1_c_zp {vl vr : NodeL} (h : rcase vl vr = .zp) : ∃ b, vl = .zero ∧ vr = .param b := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

omit [XHost] in
theorem r1_c_sl {vl vr : NodeL} (h : rcase vl vr = .sl) : ∃ c, vl = .succ c := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

omit [XHost] in
theorem r1_c_sr {vl vr : NodeL} (h : rcase vl vr = .sr) :
    (vl = .zero ∨ (∃ a, vl = .param a) ∨ (∃ a b, vl = .max a b) ∨ (∃ a b, vl = .imax a b)) ∧
      ∃ c, vr = .succ c := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

omit [XHost] in
theorem r1_c_ii {vl vr : NodeL} (h : rcase vl vr = .ii) : ∃ a b c d, vl = .imax a b ∧ vr = .imax c d := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

omit [XHost] in
theorem r1_c_ir {vl vr : NodeL} (h : rcase vl vr = .ir) :
    (vl = .zero ∧ vr = .zero) ∨ (vl = .zero ∧ ∃ x y, vr = .imax x y) ∨
      ((∃ a, vl = .param a) ∧ ∃ x y, vr = .imax x y) ∨ ((∃ a b, vl = .imax a b) ∧ vr = .zero) ∨
      ((∃ a b, vl = .imax a b) ∧ ∃ x, vr = .param x) ∨ ((∃ a b, vl = .imax a b) ∧ ∃ x y, vr = .max x y) := by
  revert h; cases vl <;> cases vr <;> simp [rcase]

/-! ## The regions -/

end ConLecheX86.F2.Prove.Lvl.Leq
