import ConLecheX86.Prove.F11.G2.CapsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G2.Caps

open ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf

/-! ## Small facts -/

/-- A copy of a record of the chunks, in the memory (IdxSorts' `sat_take`). -/
theorem r_ctd_sat_take {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {m : Mem 64} (he : P ⊢ ROCells R ∗ Q) (hm : m ⊨ P) : m ⊨ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q) :=
  Satisfies.mono (SepProp.entails_trans he (SepProp.entails_trans (sepConj_mono_left (ro_take h)) (by xent))) hm

/-- A copy of a record given back to the chunks (IdxSorts' `sat_give`). -/
theorem r_ctd_sat_give {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {m : Mem 64} (he : P ⊢ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)) (hm : m ⊨ P) : m ⊨ ROCells R ∗ Q :=
  Satisfies.mono (SepProp.entails_trans he (SepProp.entails_trans (by xent) (sepConj_mono_left (ro_give h)))) hm

variable [XHost] in
/-- A copy of a record of the chunks taken into the memory assertion of a WP goal (IdxSorts' `wpS_take`). -/
theorem r_ctd_wpS_take {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {p : Program} {Qp : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (he : P ⊢ ROCells R ∗ Q) (hw : wpS p Qp E s (SepProp.Satisfies ((a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)))) :
    wpS p Qp E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => r_ctd_sat_take h he hm) hw

variable [XHost] in
/-- A copy of a record given back to the chunks in the memory assertion of a WP goal. -/
theorem r_ctd_wpS_give {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {p : Program} {Qp : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (he : P ⊢ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)) (hw : wpS p Qp E s (SepProp.Satisfies (ROCells R ∗ Q))) :
    wpS p Qp E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => r_ctd_sat_give h he hm) hw

theorem r_ctd_bit12_of_and {w : BitVec 64} (h : (BitVec.setWidth 32 w &&& 4096#32 = 0#32)) :
    w.getLsbD 12 = false := by
  have := congrArg (fun v => v.getLsbD 12) h
  simpa [BitVec.getLsbD_and, BitVec.getLsbD_setWidth] using this

theorem r_ctd_bit12_of_and_ne {w : BitVec 64} (h : ¬(BitVec.setWidth 32 w &&& 4096#32 = 0#32)) :
    w.getLsbD 12 = true := by
  rw [show (4096#32) = BitVec.twoPow 32 12 by decide, BitVec.and_twoPow] at h
  by_cases hb : (BitVec.setWidth 32 w).getLsbD 12
  · simpa [BitVec.getLsbD_setWidth] using hb
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, not_true_eq_false] at h

/-! ## The model's eta bit -/

theorem r_ctd_lt {p : BlockShape} {i : Nat} {isRec nz : Bool} (h : (capsV p i isRec nz).ctors.length = 1) :
    i < p.members.length := by
  unfold capsV at h
  by_cases hi : i < p.members.length
  · exact hi
  · rw [dite_eq_right hi] at h; simp at h

theorem r_ctd_len {p : BlockShape} {i : Nat} {isRec nz : Bool} (hi : i < p.members.length) :
    (capsV p i isRec nz).ctors.length = (p.members[i]).ctors.length := by
  unfold capsV; rw [dite_eq_left hi]; simp

theorem r_ctd_nz (p : BlockShape) (i : Nat) (isRec nz : Bool) : (capsV p i isRec nz).neverZero = nz := by
  unfold capsV; split <;> rfl

theorem r_ctd_eta_n {p : BlockShape} {i : Nat} {isRec nz : Bool} (h : (capsV p i isRec nz).ctors.length ≠ 1) :
    (capsV p i isRec nz).eta = false := by
  by_cases hi : i < p.members.length
  · rw [r_ctd_len hi] at h
    unfold capsV; rw [dite_eq_left hi]; simp [h]
  · unfold capsV; rw [dite_eq_right hi]

theorem r_ctd_eta_rec {p : BlockShape} {i : Nat} {nz : Bool} : (capsV p i true nz).eta = false := by
  unfold capsV; split <;> simp

theorem r_ctd_eta_idx {p : BlockShape} {i : Nat} {isRec nz : Bool} (hi : i < p.members.length)
    (h : (p.members[i]).nIdx ≠ 0) : (capsV p i isRec nz).eta = false := by
  unfold capsV; rw [dite_eq_left hi]; simp [h]

theorem r_ctd_eta_yes {p : BlockShape} {i : Nat} {nz : Bool} (hi : i < p.members.length)
    (h1 : (p.members[i]).ctors.length = 1) (h2 : (p.members[i]).nIdx = 0) :
    (capsV p i false nz).eta = (p.flagsAt i).hasEta := by
  unfold capsV; rw [dite_eq_left hi]; simp [h1, h2]

/-- Word 0 with the eta bit set. -/
theorem r_ctd_w0t {v : IndCapsH} {nz : Bool} (he : v.eta = true) (hz : v.neverZero = nz) :
    BitVec.ofNat 64 (4 + 131072 * nz.toNat) ||| 65536#64 = capsW0 v := by
  unfold capsW0; rw [he, hz]; cases nz <;> rfl

/-- Word 0 with the eta bit clear. -/
theorem r_ctd_w0f {v : IndCapsH} {nz : Bool} (he : v.eta = false) (hz : v.neverZero = nz) :
    BitVec.ofNat 64 (4 + 131072 * nz.toNat) = capsW0 v := by
  unfold capsW0; rw [he, hz]; cases nz <;> rfl

section Regions

variable [XHost] (T : TierI)

end Regions

end ConLecheX86.Prove.F11.G2.Caps
