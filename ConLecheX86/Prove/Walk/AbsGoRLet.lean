import ConLecheX86.Prove.Walk.AbsGoEnds
import ConLecheX86.Prove.Walk.AbsGoModel
import X86WP.Mech.Conseq
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.Prove.Walk

variable [XHost]

/-- The callee's room of a call made at `r` (five words pushed below the entry's `r + 40`): its return cell and the
rest of `abs_go`'s reservation `dd` below it (`dd - 48` bytes: a recursive call's reservation; a maker's `mk` by
`Contract.Meets.mono_room`). -/
theorem letB_room (r : BitVec 64) {dd : Nat} (h : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 40#64 - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  have e1 : r + 40#64 - BitVec.ofNat 64 dd = r - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [e1, top8 (q := r) (by lia) (by lia), show dd - 40 - 8 = dd - 48 by lia]

omit [XHost] in
/-- The memory after a maker's return: its post opens three ghost values under a pure fact. -/
theorem letB_sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : DataMem} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

/-- `letB_sat_open3` under a WP judgement. -/
theorem letB_wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := letB_sat_open3 hm; h a b c hφ m hm'

omit [XHost] in
theorem letB_sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

/-- Opening one ghost value of a callee's post under a WP judgement. -/
theorem letB_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := letB_sat_openE hm; h a m hm'

omit [XHost] in
theorem letB_sat_pure {φ : Prop} {A B C F : SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

/-- The pure fact of a callee's post under a WP judgement. -/
theorem letB_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := letB_sat_pure hm; h hφ m hm'

/-- The callee's stack `d` at `r - j` lies in a reservation `dd ≥ j + d` at `r`. -/
theorem letB_stk {dd j d : Nat} {r : BitVec 64} (h : StackAt dd r) (hj : j + d ≤ dd) (hd : dd < 2 ^ 64) :
    StackAt d (r - BitVec.ofNat 64 j) := by
  have e : (r - BitVec.ofNat 64 j - BitVec.ofNat 64 d - (r - BitVec.ofNat 64 dd)).toNat = dd - j - d := by
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  exact ⟨h.1.within (by rw [e]; lia), h.2.within (by rw [e]; lia)⟩

omit [XHost] in
/-- The F_FVAR test of the text (`testl $256` of the low half of a header word) is bit 8 of the word. -/
theorem letB_bit (w : BitVec 64) :
    (BitVec.setWidth 32 (w >>> 0) &&& 256#32 = 0#32) ↔ fld w 8 1 = 0 := by
  rw [BitVec.ushiftRight_zero]
  have h256 : (256#32 : BitVec 32) = BitVec.twoPow 32 8 := by decide
  have hf : fld w 8 1 = if w.toNat.testBit 8 then 1 else 0 := by
    unfold fld
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one]
    have := Nat.mod_lt (w.toNat / 2 ^ 8) (show 2 > 0 by decide)
    by_cases h : w.toNat / 2 ^ 8 % 2 = 1
    · simp only [h, decide_true, ite_true]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]; lia
  rw [h256, BitVec.and_twoPow, BitVec.getLsbD_setWidth, ← BitVec.testBit_toNat, hf]
  cases w.toNat.testBit 8 <;> decide

omit [XHost] in
theorem letB_fld_lt (w : BitVec 64) : fld w 8 1 < 2 := by
  unfold fld; exact Nat.mod_lt _ (by decide)

omit [XHost] in
/-- The text's `shlq $32, %rdi; orq %rdi, %r12` with both halves below `2^32`. -/
theorem letB_or (a b : BitVec 64) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| b <<< 32).toNat = a.toNat + b.toNat * 2 ^ 32 := by
  rw [BitVec.or_comm, key_or ha hb]
  simp only [absKey, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The rest of the grant at `abs_go__let` (`r` = the cut's `rsp`, the entry's `rsp - 16`): the three cells the
arm pushes and the rest of the reservation below them. -/
theorem rLett_split (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 16#64 - BitVec.ofNat 64 dd) (dd - 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        memRegion (r + 16#64 - BitVec.ofNat 64 dd) (dd - 40))) := by
  have ea : r + 16#64 - BitVec.ofNat 64 dd = r - BitVec.ofNat 64 (dd - 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  have eb : r - 24#64 - BitVec.ofNat 64 (dd - 16 - 8 - 8 - 8) = r - BitVec.ofNat 64 (dd - 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, region_top_split (n := 8) (by lia) (by lia), show r - BitVec.ofNat 64 8 = r - 8#64 from rfl,
    region_top_split (r := r - 8#64) (n := 8) (by lia) (by lia), show r - 8#64 - 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    region_top_split (r := r - 16#64) (n := 8) (by lia) (by lia), show r - 16#64 - 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    eb, show dd - 16 - 8 - 8 - 8 = dd - 40 by lia]

omit [XHost] in
/-- The rest of the reservation below the five words, as a call made at `r - 24` holds it (`r` = the entry's
`rsp - 16`): the callee's return cell and the `dd - 48` bytes below it. -/
theorem rLett_join (r : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r + 16#64 - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  have ea : r + 16#64 - BitVec.ofNat 64 dd = r - 24#64 - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [ea, region_top_split (n := 8) (by lia) (by lia), show r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show dd - 40 - 8 = dd - 48 by lia]

end ConLecheX86.Prove.Walk.AbsGo
