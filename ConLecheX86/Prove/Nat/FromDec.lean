import ConLecheX86.Prove.Nat.NatEntries
import ConLecheX86.Prove.Nat.Make
import ConLecheX86.Prove.Nat.Mul1Add
import ConLecheX86.Prove.Nat.FromDecCode
import ConLecheX86.Prove.F1.Line
import X86WP.Heap.LendContract
import X86WP.Loop.Tactic
import X86WP.Rules.Gap.Stack

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Nat.FromDec

open ConLecheX86 ConLecheX86.Prove.Nat.Node

attribute [local xrule] X86WP.wpS_divq_hi0

/-! ## The value of a digit string -/

/-- con-leche's value of a run of decimal digits. -/
abbrev dv (ds : List UInt8) : Nat := ConLeche.Json.digitsValue ds

theorem foldl_acc (B : List UInt8) (n : Nat) :
    B.foldl (fun n d => 10 * n + (d.toNat - 0x30)) n =
      n * 10 ^ B.length + B.foldl (fun n d => 10 * n + (d.toNat - 0x30)) 0 := by
  induction B generalizing n with
  | nil => simp
  | cons d B ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (10 * 0 + _), Nat.pow_succ]
    generalize 10 ^ B.length = P
    generalize List.foldl (fun n d => 10 * n + (d.toNat - 0x30)) 0 B = F
    have e1 : (10 * n + (d.toNat - 0x30)) * P = n * (P * 10) + (d.toNat - 0x30) * P := by
      rw [Nat.add_mul, Nat.mul_comm 10 n, Nat.mul_assoc, Nat.mul_comm 10 P]
    rw [e1, Nat.mul_zero, Nat.zero_add, Nat.add_assoc]

theorem dv_append (A B : List UInt8) : dv (A ++ B) = dv A * 10 ^ B.length + dv B := by
  unfold dv ConLeche.Json.digitsValue
  rw [List.foldl_append, foldl_acc]

theorem dv_snoc (A : List UInt8) (d : UInt8) : dv (A ++ [d]) = 10 * dv A + (d.toNat - 48) := by
  unfold dv ConLeche.Json.digitsValue
  rw [List.foldl_append]
  rfl

theorem dv_cons (d : UInt8) (A : List UInt8) : dv (d :: A) = (d.toNat - 48) * 10 ^ A.length + dv A := by
  rw [show d :: A = [d] ++ A from rfl, dv_append]
  congr 2
  show 10 * 0 + (d.toNat - 0x30) = _
  rw [Nat.mul_zero, Nat.zero_add]

theorem dv_zeros (A : List UInt8) (h : ∀ d ∈ A, d.toNat = 48) : dv A = 0 := by
  induction A with
  | nil => rfl
  | cons d A ih =>
    rw [dv_cons, ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), h d List.mem_cons_self]
    simp

theorem dv_lt (A : List UInt8) (h : ∀ d ∈ A, 48 ≤ d.toNat ∧ d.toNat ≤ 57) : dv A < 10 ^ A.length := by
  induction A with
  | nil => decide
  | cons d A ih =>
    have h1 := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have h2 := h d List.mem_cons_self
    rw [dv_cons, List.length_cons, Nat.pow_succ]
    have h3 : (d.toNat - 48) * 10 ^ A.length ≤ 9 * 10 ^ A.length := Nat.mul_le_mul_right _ (by lia)
    generalize (d.toNat - 48) * 10 ^ A.length = Q at *
    generalize 10 ^ A.length = P at *
    lia

/-- The digits from `a` to `b`. -/
def sl (ds : List UInt8) (a b : Nat) : List UInt8 := (ds.drop a).take (b - a)

theorem sl_self (ds : List UInt8) (a : Nat) : sl ds a a = [] := by simp [sl]

theorem sl_succ (ds : List UInt8) {a j : Nat} (haj : a ≤ j) (hj : j < ds.length) :
    sl ds a (j + 1) = sl ds a j ++ [ds[j]] := by
  unfold sl
  rw [show j + 1 - a = (j - a) + 1 by lia, List.take_add_one, List.getElem?_drop, Nat.add_sub_cancel' haj,
    List.getElem?_eq_getElem hj]
  rfl

theorem sl_length (ds : List UInt8) {a b : Nat} (hab : a ≤ b) (hb : b ≤ ds.length) :
    (sl ds a b).length = b - a := by
  simp only [sl, List.length_take, List.length_drop]; lia

theorem take_sl (ds : List UInt8) {a b : Nat} (hab : a ≤ b) : ds.take b = ds.take a ++ sl ds a b := by
  unfold sl
  conv => lhs; rw [show b = a + (b - a) by lia]
  rw [List.take_add]

theorem sl_full (ds : List UInt8) (a : Nat) : sl ds a ds.length = ds.drop a := by
  unfold sl; rw [List.take_of_length_le]; simp

theorem sl_digits {ds : List UInt8} (h : ∀ d ∈ ds, 48 ≤ d.toNat ∧ d.toNat ≤ 57) (a b : Nat) :
    ∀ d ∈ sl ds a b, 48 ≤ d.toNat ∧ d.toNat ≤ 57 :=
  fun d hd => h d (List.mem_of_mem_drop (List.mem_of_mem_take hd))

theorem dv_sl_lt {ds : List UInt8} (h : ∀ d ∈ ds, 48 ≤ d.toNat ∧ d.toNat ≤ 57) {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ ds.length) : dv (sl ds a b) < 10 ^ (b - a) := by
  have := dv_lt _ (sl_digits h a b)
  rwa [sl_length ds hab hb] at this

theorem zeros_succ {ds : List UInt8} {i : Nat} (hi : i < ds.length) (h : ∀ d ∈ ds.take i, d.toNat = 48)
    (hd : ds[i].toNat = 48) : ∀ d ∈ ds.take (i + 1), d.toNat = 48 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  intro d hd'
  rcases List.mem_append.1 hd' with h1 | h1
  · exact h d h1
  · simp only [Option.toList_some, List.mem_singleton] at h1; rw [h1]; exact hd

/-- The value of the digits when the first `cs` are zeros. -/
theorem dv_of_zeros {ds : List UInt8} {cs : Nat} (h : ∀ d ∈ ds.take cs, d.toNat = 48) :
    dv ds = dv (ds.drop cs) := by
  conv => lhs; rw [← List.take_append_drop cs ds]
  rw [dv_append, dv_zeros _ h, Nat.zero_mul, Nat.zero_add]

theorem lt_2_64_of_19 : (10 : Nat) ^ 19 < 2 ^ 64 := by decide

/-- One more digit: `10 a + d` from the slice up to `j` to the slice up to `j + 1`. -/
theorem dv_step {ds : List UInt8} {a j : Nat} (haj : a ≤ j)
    (hj : j < ds.length) :
    dv (sl ds a (j + 1)) = 10 * dv (sl ds a j) + (ds[j].toNat - 48) := by
  rw [sl_succ ds haj hj, dv_snoc]

/-! ## The bytes -/

/-- The digits as the bytes the code reads. -/
abbrev Bs (ds : List UInt8) : List (BitVec 8) := ds.map UInt8.toBitVec

theorem bs_length (ds : List UInt8) : (Bs ds).length = ds.length := by simp

theorem bs_get {ds : List UInt8} {j : Nat} (h : j < (Bs ds).length) :
    ((Bs ds)[j]).toNat = (ds[j]'(by simpa using h)).toNat := by
  simp only [Bs, List.getElem_map]; rfl

/-- The byte loaded at `j`, as a number. -/
theorem byte_at {ds : List UInt8} {j : Nat} (h : j < ds.length) :
    (wordOfBytes .W8 (((Bs ds).drop j).take 1)).toNat = ds[j].toNat := by
  rw [ConLecheX86.Prove.F1.wob8_at (by simpa using h), bs_get]

/-! ## `nat_make` on owned limbs -/

variable [XHost]

/-! ## The cut table -/

inductive Cut | entry | zeros (i : Nat) | digit (j cs e : Nat) (l : List (BitVec 64)) | sdigit (j cs : Nat) | mk

/-- The frame above a cut's `rsp` `r = rsp₀ - 24`: the return cell and the three saved registers. -/
abbrev frameTop (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (r ↦₆₄ t.regs.r12.toBitVec)

/-- The access facts of the frame at a cut whose `rsp` is `r = rsp₀ - 24`: the 32 bytes from `r` up to the return
cell, the call's return slot and the callee's grant below `r`. -/
def FrameOK (dg : Nat) (r : BitVec 64) : Prop :=
  X86WP.WrOK r 32 ∧ X86WP.WrOK (r - 8#64 - BitVec.ofNat 64 dg) (dg + 8)

/-! ## The regions -/

omit [XHost] in
theorem any_base {A R : SepProp} : A ∗ R ⊢ anyHeap ∗ R :=
  SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
theorem any_step {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]; exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
theorem peel (r : BitVec 64) (d : Nat) (hd : d + 8 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (d + 8)) (d + 8) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 d) d := by
  have ha : r - BitVec.ofNat 64 (d + 8) = r - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [memRegion_split_top (n := 8) (by lia) hd, show d + 8 - 8 = d by lia, ha]

theorem frame_of_entry {r : BitVec 64} {dg : Nat} (hdg : dg + 32 < 2 ^ 64)
    (hW : X86WP.WrOK (r - BitVec.ofNat 64 (dg + 32)) (dg + 32 + 8)) : FrameOK dg (r - 24#64) := by
  refine ⟨hW.within ?_, hW.within ?_⟩
  · rw [X86WP.sub_sub_sub_cancel]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  · have e : r - 24#64 - 8#64 - BitVec.ofNat 64 dg - (r - BitVec.ofNat 64 (dg + 32)) = 0#64 := by
      rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]; simp

/-- A load of width `w` at `off` inside the read-only digits: the fact `xstep` takes by assumption, in the
continuation of the goal. -/
theorem with_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} (off : Nat) (w : Width)
    (h : P ⊢ (a ↦ᵣ L) ∗ F) (hoff : off + w.bytes ≤ L.length) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 off)
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w (wordOfBytes w ((L.drop off).take w.bytes)) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  k (ConLecheX86.Prove.F1.rd_at off w h hoff haddr)

omit [XHost] in
theorem ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at h; lia

omit [XHost] in
theorem ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simpa [BitVec.ult] using h

omit [XHost] in
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [XHost] in
theorem ofNat_sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem add_ofNat_succ (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i + 1#64 = p + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc, show (1#64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]

omit [XHost] in
theorem canon_nil : Canonical ([] : List (BitVec 64)) := Or.inl rfl

omit [XHost] in
/-- `rax ← 10 rax + (byte - 48)`, as the code computes it (`subl $48` on the loaded byte, two `leaq`), with no
wrap below `10^18`. -/
theorem acc_step {v : BitVec 8} {a : BitVec 64} {d : Nat} (hv : v.toNat = d) (h48 : 48 ≤ d) (h57 : d ≤ 57)
    (ha : a.toNat < 10 ^ 18) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v - 48#32) + (a + a * 4#64) * 2#64).toNat = 10 * a.toNat + (d - 48) := by
  have hv8 := v.isLt
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem dv_bound {ds : List UInt8} (hD : ∀ d ∈ ds, 48 ≤ d.toNat ∧ d.toNat ≤ 57) {cs j : Nat} (hcj : cs ≤ j)
    (hj : j ≤ ds.length) (h18 : j - cs ≤ 18) : dv (sl ds cs j) < 10 ^ 18 :=
  Nat.lt_of_lt_of_le (dv_sl_lt hD hcj hj) (Nat.pow_le_pow_right (by decide) h18)

omit [XHost] in
/-- `nat_mul1add`'s result when it is not `NOFIT`: the limbs fit, the value is `a · m + c`. -/
theorem mul_fit {x : Mul1Add.Args} {r : BitVec 64} {o' : List (BitVec 64)} (h : Mul1Add.MulResult x r o')
    (hr : r ≠ Mul1Add.NOFIT) :
    o'.length = x.o.length ∧ x.a.length < x.o.length ∧ r.toNat ≤ x.a.length + 1 ∧
      natOfWords (o'.take r.toNat) = natOfWords x.a * x.m.toNat + x.c.toNat ∧ Canonical (o'.take r.toNat) := by
  obtain ⟨hl, h⟩ := h
  split at h
  · exact absurd h.1 hr
  · exact ⟨hl, by lia, h.1, h.2.1, h.2.2.1⟩

omit [XHost] in
/-- A chunk of digits added to the limbs' value: `L · 10^19 + c` is the value of the digits up to the chunk's end
(a chunk of 19 digits, or the first chunk, after zeros only). -/
theorem chunk_val {ds : List UInt8} {cs e : Nat} (hce : cs ≤ e) (hen : e ≤ ds.length)
    (hch : e - cs = 19 ∨ dv (ds.take cs) = 0) :
    dv (ds.take cs) * 10 ^ 19 + dv (sl ds cs e) = dv (ds.take e) := by
  rw [take_sl ds hce, dv_append, sl_length ds hce hen]
  rcases hch with h | h
  · rw [h]
  · rw [h]; simp

omit [XHost] in
theorem take_split (p : BitVec 64) (l : List (BitVec 64)) (n : Nat) (hn : n ≤ l.length) :
    (p ↦₆₄* l) = (p ↦₆₄* l.take n) ∗ ((p + BitVec.ofNat 64 (8 * n)) ↦₆₄* l.drop n) := by
  conv => lhs; rw [← List.take_append_drop n l]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left hn]

end ConLecheX86.Prove.Nat.FromDec
