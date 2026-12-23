import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.StreamClosed
import ConLecheX86.Prove.F11.G4.Part144.CbcModel
import ConLecheX86Text.F11Gen1
import ConLecheX86.Prove.F11.G4T.MajorNfs
import ConLecheX86.Prove.F11.G4.Part144.CbcEntryModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)

namespace ConLecheX86.Prove.F11.G4.Part144.Cbc.Part90

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4.P4
open ConLecheX86.Prove.F11.G4T.MajorNfs (roomOK_alloc wpS_sat_ex wpS_sat_pure end_any' callEntry_r14'
  callEntry_r15' callEntry_rdi callEntry_rdi')

/-- One word peeled from the top of the stack area. -/
theorem peel8 {lo x : BitVec 64} (h : lo.toNat + 8 ≤ x.toNat) :
    memRegion lo (x.toNat - lo.toNat) =
      memRegion (x - 8#64) 8 ∗ memRegion lo ((x - 8#64).toNat - lo.toNat) := by
  have hx := x.isLt
  rw [memRegion_split_below (n := 8) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- The `n` words below `r`, with the rest of the area innermost. -/
def FrameCells (lo : BitVec 64) : BitVec 64 → Nat → SepProp
  | r, 0 => memRegion lo (r.toNat - lo.toNat)
  | r, n + 1 => memRegion (r - 8#64) 8 ∗ FrameCells lo (r - 8#64) n

theorem frameCells_eq (lo : BitVec 64) : ∀ (r : BitVec 64) (n : Nat), lo.toNat + 8 * n ≤ r.toNat →
    memRegion lo (r.toNat - lo.toNat) = FrameCells lo r n
  | _, 0, _ => rfl
  | r, n + 1, h => by
    have hx := r.isLt
    have h8 : (r - 8#64).toNat = r.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [peel8 (by omega), frameCells_eq lo (r - 8#64) n (by omega)]
    rfl

theorem frame17 {lo r : BitVec 64} (h : lo.toNat + 136 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
      (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 64#64) 8 ∗ (memRegion (r - 72#64) 8 ∗
      (memRegion (r - 80#64) 8 ∗ (memRegion (r - 88#64) 8 ∗ (memRegion (r - 96#64) 8 ∗
      (memRegion (r - 104#64) 8 ∗ (memRegion (r - 112#64) 8 ∗ (memRegion (r - 120#64) 8 ∗
      (memRegion (r - 128#64) 8 ∗ (memRegion (r - 136#64) 8 ∗
        memRegion lo ((r - 136#64).toNat - lo.toNat))))))))))))))))) := by
  rw [frameCells_eq lo r 17 (by omega)]
  have a2 : r - 8#64 - 8#64 = r - 16#64 := by rw [BitVec.sub_sub]; rfl
  have a3 : r - 16#64 - 8#64 = r - 24#64 := by rw [BitVec.sub_sub]; rfl
  have a4 : r - 24#64 - 8#64 = r - 32#64 := by rw [BitVec.sub_sub]; rfl
  have a5 : r - 32#64 - 8#64 = r - 40#64 := by rw [BitVec.sub_sub]; rfl
  have a6 : r - 40#64 - 8#64 = r - 48#64 := by rw [BitVec.sub_sub]; rfl
  have a7 : r - 48#64 - 8#64 = r - 56#64 := by rw [BitVec.sub_sub]; rfl
  have a8 : r - 56#64 - 8#64 = r - 64#64 := by rw [BitVec.sub_sub]; rfl
  have a9 : r - 64#64 - 8#64 = r - 72#64 := by rw [BitVec.sub_sub]; rfl
  have a10 : r - 72#64 - 8#64 = r - 80#64 := by rw [BitVec.sub_sub]; rfl
  have a11 : r - 80#64 - 8#64 = r - 88#64 := by rw [BitVec.sub_sub]; rfl
  have a12 : r - 88#64 - 8#64 = r - 96#64 := by rw [BitVec.sub_sub]; rfl
  have a13 : r - 96#64 - 8#64 = r - 104#64 := by rw [BitVec.sub_sub]; rfl
  have a14 : r - 104#64 - 8#64 = r - 112#64 := by rw [BitVec.sub_sub]; rfl
  have a15 : r - 112#64 - 8#64 = r - 120#64 := by rw [BitVec.sub_sub]; rfl
  have a16 : r - 120#64 - 8#64 = r - 128#64 := by rw [BitVec.sub_sub]; rfl
  have a17 : r - 128#64 - 8#64 = r - 136#64 := by rw [BitVec.sub_sub]; rfl
  simp only [FrameCells, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17]

/-- The RD's 32 bytes: the 24 `ib_class_read` writes and the `RD_MS` word the caller keeps. -/
theorem region32 (b : BitVec 64) :
    memRegion b 32 = memRegion b 24 ∗ memRegion (b + BitVec.ofNat 64 24) 8 :=
  memRegion_split b 24 8 (by omega)

/-- A cons of the motive positions: position 0 when the head is a motive, then the tail's shifted by one. -/
theorem motPosOf_cons (a : ClassSlot) (sls : List ClassSlot) :
    Dread.motPosOf (a :: sls) =
      (match a with | .motive _ => [0] | _ => []) ++ (Dread.motPosOf sls).map (· + 1) := by
  unfold Dread.motPosOf
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
  have hmap : ∀ (f : Nat → Bool), ((List.range sls.length).map (· + 1)).filter f =
      ((List.range sls.length).filter (fun s => f (s + 1))).map (· + 1) := by
    intro f
    rw [List.filter_map]
    rfl
  cases a with
  | motive k =>
    simp only [List.getElem?_cons_zero]
    rw [hmap]
    simp only [List.cons_append, List.nil_append]
    congr 1
  | minor c cn ihs =>
    simp only [List.getElem?_cons_zero]
    rw [hmap]
    simp only [List.nil_append]
    congr 1

/-- A cons of the classes: the head's key when it is a motive, then the tail's. -/
theorem classes_cons (a : ClassSlot) (sls : List ClassSlot) :
    ClassRead.classes (a :: sls) =
      (match a with | .motive k => [k] | _ => []) ++ ClassRead.classes sls := by
  cases a <;> rfl

/-- **The motive positions and the classes have the same count.** -/
theorem motPos_length_eq : ∀ (sls : List ClassSlot),
    (Dread.motPosOf sls).length = (ClassRead.classes sls).length
  | [] => rfl
  | a :: sls => by
    have ih : (Dread.motPosOf sls).length = (ClassRead.classes sls).length := motPos_length_eq sls
    rw [motPosOf_cons, classes_cons]
    cases a <;> simp [ih]

/-- The pure part of a callee's post brought to the front of the return assertion `A ∗ (post ∗ F)` (no simp
set: `sepConj_pure_left_comm` loops when the frame holds a second pure block). -/
theorem pure_out_w90 {A Q F : SepProp} {φ : Prop} : A ∗ ((⌜φ⌝ ∗ Q) ∗ F) ⊢ ⌜φ⌝ ∗ (A ∗ (Q ∗ F)) :=
  Entails.of_eq (by ac_rfl)

/-- The pure part of `ib_class_read`'s post (`readOut` on `some`, its three witnesses taken) brought to the
front of the call's return assertion (`IAt`'s shape; no simp set). -/
theorem pure_out_read_w90 {A B C X Q Lo F : SepProp} {φ : Prop} :
    A ∗ (B ∗ (C ∗ ((X ∗ (⌜φ⌝ ∗ Q)) ∗ (Lo ∗ F)))) ⊢ ⌜φ⌝ ∗ (A ∗ (B ∗ (C ∗ ((X ∗ Q) ∗ (Lo ∗ F))))) :=
  Entails.of_eq (by ac_rfl)

theorem holds_left_w90 {P Q : SepProp} {h : Heap} (hh : (P ∗ Q).holds h) : ∃ h1, P.holds h1 := by
  obtain ⟨h1, h2, -, -, hP, -⟩ := hh
  exact ⟨h1, hP⟩

theorem holds_right_w90 {P Q : SepProp} {h : Heap} (hh : (P ∗ Q).holds h) : ∃ h2, Q.holds h2 := by
  obtain ⟨h1, h2, -, -, -, hQ⟩ := hh
  exact ⟨h2, hQ⟩

theorem pure_of_holds_w90 {φ : Prop} {P : SepProp} {h : Heap} (hh : (⌜φ⌝ ∗ P).holds h) : φ := by
  rw [pure_sepConj] at hh
  exact hh.1

theorem wpS_exists_front_w90 [XHost] {α : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : α → SepProp}
    (h : ∀ x, wpS p Q E s (Satisfies (P x))) : wpS p Q E s (Satisfies (∃∗ x, P x)) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := hm
  exact h x m ⟨hh, hx, hk⟩

theorem wpS_fact_front_w90 [XHost] {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {φ : Prop} {P : SepProp}
    (hφ : ∀ hp : Heap, P.holds hp → φ) (h : φ → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  exact h (hφ _ hp) m ⟨hh, hp, hk⟩

/-- A SLOT region's slot count is below `2^32` (its own pure part, read off a heap it holds on). -/
theorem slotsReg_len_w90 {sls : List ClassSlot} {A M w : BitVec 64} {h : Heap}
    (hh : (Dread.SlotsReg sls A M w).holds h) : sls.length < 2 ^ 32 := by
  unfold Dread.SlotsReg at hh
  obtain ⟨Ps, hh⟩ := hh
  dsimp only at hh
  exact (pure_of_holds_w90 hh).2.2.2

/-- The empty key segments, from a cursor to itself. -/
theorem keySegs_nil_self_w90 (q : BitVec 64) : keySegs [] [] q q = SepProp.emp := by
  show (⌜q = q⌝ : SepProp) = SepProp.emp
  rw [show (q = q) = True from eq_self q, pure_true]

/-- `ib_alloc`'s size for the KEY array: `24 · n` as the text computes it (`movl; imulq $24`). -/
theorem keyArr_size_w90 {n : Nat} (h : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 n) * 24#64).toNat = 24 * n := by
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e1 : n % 2 ^ 32 = n := Nat.mod_eq_of_lt h
  have e2 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  have e3 : (24 : Nat) % 2 ^ 64 = 24 := by decide
  rw [e1, e2, e3]
  have e4 : n * 24 % 2 ^ 64 = n * 24 := Nat.mod_eq_of_lt (by omega)
  rw [e4, Nat.mul_comm]

/-- A u32 zero-extended to 64 bits, as a number (`movl`'s result). -/
theorem u32_toNat_w90 {n : Nat} (h : n < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

/-- A u32 word zero-extended (P4Majors' `word_u32`, which this module does not import). -/
theorem word_u32_w90 {w : BitVec 32} {n : Nat} (h : w.toNat = n) : BitVec.setWidth 64 w = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans w.isLt (by decide)),
    Nat.mod_eq_of_lt (h ▸ Nat.lt_trans w.isLt (by decide)), h]

/-- A word given by its number (P4Majors' `word_of_toNat`). -/
theorem word_of_toNat_w90 {w : BitVec 64} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt w.isLt]

end ConLecheX86.Prove.F11.G4.Part144.Cbc.Part90
