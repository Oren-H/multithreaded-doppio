import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M1.LinkBase
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.Prove.Lvl.Zeroness

/-! ## The code (the reader's reading of the pinned text, by `rfl`) -/

/-! ## The value: the zero-ness class -/

/-- The class of a `PropWhen`: `0` never zero, `1` always zero, `2` zero exactly when some parameters are. -/
def zcode : PropWhen → Nat
  | .never => 0
  | .ifAllZero [] => 1
  | .ifAllZero (_ :: _) => 2

theorem zo_param (n : Name) : Level.zeronessOf (.param n) = .ifAllZero [n] := rfl
theorem zo_max (a b : Level) : Level.zeronessOf (.max a b) = (Level.zeronessOf a).inter (Level.zeronessOf b) := rfl
theorem inter_nv (q : PropWhen) : PropWhen.inter .never q = .never := rfl
theorem inter_iz_nv (ps : List Name) : PropWhen.inter (.ifAllZero ps) .never = .never := rfl
theorem inter_iz_iz (ps qs : List Name) :
    PropWhen.inter (.ifAllZero ps) (.ifAllZero qs) = .ifAllZero (ps ++ qs) := rfl

/-- The zero-ness class of a level: what `lvl_zeroness` answers. -/
def zclass (l : Level) : Nat := zcode (Level.zeronessOf l)

theorem zcode_le (p : PropWhen) : zcode p ≤ 2 := by
  rcases p with _ | _ | _ <;> simp [zcode]

theorem zclass_le (l : Level) : zclass l ≤ 2 := zcode_le _

/-- `0` exactly when `(zeronessOf l).isNever`. -/
theorem zclass_eq_zero_iff (l : Level) : zclass l = 0 ↔ (Level.zeronessOf l).isNever = true := by
  unfold zclass
  rw [PropWhen.isNever_iff]
  rcases Level.zeronessOf l with _ | _ | _ <;> simp [zcode]

/-- `1` exactly when `isAlwaysZero l`. -/
theorem zclass_eq_one_iff (l : Level) : zclass l = 1 ↔ Level.isAlwaysZero l = true := by
  have e : ∀ p : PropWhen, (zcode p = 1 ↔ (match p with | .ifAllZero [] => true | _ => false) = true) := by
    intro p; rcases p with _ | _ | _ <;> simp [zcode]
  exact e (Level.zeronessOf l)

theorem zcode_inter (p q : PropWhen) :
    zcode (p.inter q) = if zcode p = 0 ∨ zcode q = 0 then 0 else max (zcode p) (zcode q) := by
  rcases p with _ | ps <;> rcases q with _ | qs <;> simp only [inter_nv, inter_iz_nv, inter_iz_iz, zcode]
  · simp
  · simp
  · simp
  · rcases ps with _ | _ <;> rcases qs with _ | _ <;> simp [zcode]

/-- The loop's combination: `acc` stands for the `max`-left parts already read (none of them never zero). -/
def comb (acc c : Nat) : Nat := if c = 0 then 0 else max acc c

theorem comb_one {c : Nat} (h : c ≤ 2) : comb 1 c = c := by
  unfold comb; split <;> lia

theorem comb_zero (acc : Nat) : comb acc 0 = 0 := by simp [comb]

theorem comb_max {acc c d : Nat} (hc : c ≠ 0) :
    comb acc (if c = 0 ∨ d = 0 then 0 else max c d) = comb (max acc c) d := by
  unfold comb
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hc, hd, or_self, ite_false]
    split <;> lia

theorem zclass_zero : zclass .zero = 1 := rfl
theorem zclass_succ (a : Level) : zclass (.succ a) = 0 := rfl
theorem zclass_param (n : Name) : zclass (.param n) = 2 := rfl
theorem zclass_imax (a b : Level) : zclass (.imax a b) = zclass b := rfl
theorem zclass_max (a b : Level) :
    zclass (.max a b) = if zclass a = 0 ∨ zclass b = 0 then 0 else max (zclass a) (zclass b) :=
  zcode_inter _ _

/-! ## Reading a level node in the arena -/

/-! ## The contract -/

variable [XHost]

/-! ## The stack area -/

omit [XHost] in
/-- The top 8 bytes of a stack area `[lo, r)` beside the rest `[lo, r - 8)`. -/
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]

omit [XHost] in
/-- The function's three frame words at the top of the stack area. -/
theorem split24 {lo T : BitVec 64} (h : lo.toNat + 24 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion lo ((T - 24#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e8 : (T - 8#64).toNat = T.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e16 : (T - 16#64).toNat = T.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e1 : T - 8#64 - 8#64 = T - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : T - 16#64 - 8#64 = T - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [split8 (by lia), split8 (r := T - 8#64) (by lia), e1, split8 (r := T - 16#64) (by lia), e2]

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-! ## The tag read -/

omit [XHost] in
theorem tagNe {X : BitVec 32} {c : Nat} (hX : X = BitVec.ofNat 32 c) (d : Nat)
    (hcd : c ≠ d ∧ c < 2 ^ 32 ∧ d < 2 ^ 32 := by decide) : X ≠ BitVec.ofNat 32 d := by
  rw [hX]; intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  lia

/-! ## The cut table -/

/-! ## The whole function, by induction on the handle -/

end ConLecheX86.Prove.Lvl.Zeroness
