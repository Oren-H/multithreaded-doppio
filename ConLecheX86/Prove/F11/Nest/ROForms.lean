import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.Lend

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.Nest

open ConLecheX86.Prove.F11

variable [XHost]

/-! ## The pieces -/

theorem roPlain_words32RO (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => rw [pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih => rw [pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem roPlain_HsRO (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

theorem roPlain_LpsRO (A : BitVec 64) (l : List Handle) : ROPlain (LpsRO A l) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

/-! ## The records -/

theorem roPlain_NctxFix (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) :
    ROPlain (NctxFix C ctx holes) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj ((roPlain_HsRO _ _).sepConj ((roPlain_LpsRO _ _).sepConj
      ((roPlain_HsRO _ _).sepConj ((roPlain_HsRO _ _).sepConj ((roPlain_HsRO _ _).sepConj
        (roPlain_HsRO _ _)))))))

theorem roPlain_KeyRO (A : BitVec 64) (k : NestKey) : ROPlain (KeyRO A k) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_HsRO _ _))

theorem roPlain_KeyPRO (A : BitVec 64) (k : NestKey) (nPc : Nat) : ROPlain (KeyPRO A k nPc) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_HsRO _ _))

theorem roPlain_HoleNRO (H : BitVec 64) (hl : NestHole) : ROPlain (HoleNRO H hl) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_HsRO _ _))

theorem roPlain_HolesNRO : ∀ (H : BitVec 64) (prog : List NestHole), ROPlain (HolesNRO H prog)
  | _, [] => ROPlain.emp
  | H, hl :: hs => (roPlain_HoleNRO H hl).sepConj (roPlain_HolesNRO (H + 32#64) hs)

theorem roPlain_ProgRO (P : BitVec 64) (prog : List NestHole) : ROPlain (ProgRO P prog) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj
    ((ROPlain.pointsTo64RO _ _).sepConj (roPlain_HolesNRO _ _))

theorem roPlain_KChain : ∀ (h : BitVec 64) (ks : List NestKey), ROPlain (KChain h ks)
  | _, [] => ROPlain.pure _
  | _, k :: ks =>
    ROPlain.sepExists fun nx => (ROPlain.pure _).sepConj
      ((ROPlain.pointsTo64RO _ _).sepConj ((roPlain_KeyRO _ _).sepConj (roPlain_KChain nx ks)))

theorem roPlain_GrpRO (G : BitVec 64) (grp : List (Handle × Handle)) :
    ROPlain (ConLecheX86.Prove.F11.Nest.GrpRO G grp) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj
    ((ROPlain.pointsTo64RO _ _).sepConj (ROPlain.pointsToWords64RO _ _))

/-- **The form used at a call**: a read-only record `P` the function holds gives the callee the view `Q` it asks
and stays with the function. -/
theorem dupW {P Q : SepProp} (h : ROPlain P) (hw : P ⊢ Q) : P ⊢ Q ∗ P :=
  entails_trans (Lend.dup h) (sepConj_mono_left hw)

/-- A read-only record the function holds twice. -/
theorem dupRO {P : SepProp} (h : ROPlain P) : P ⊢ P ∗ P := Lend.dup h

/-! ## The frame of a function of the cycle: four saved words and `m` slot bytes -/

/-- A split of a region whose total length is written as one number. -/
theorem msplit (a : BitVec 64) {i j n : Nat} (hn : i + j = n) (hij : i + j ≤ 2 ^ 64) :
    memRegion a n = memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j := by
  subst hn; exact memRegion_split a i j hij

theorem frame4 {lo r : BitVec 64} {m : Nat} (h : lo.toNat + (m + 32) ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 (m + 32)) m ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - BitVec.ofNat 64 (m + 32)).toNat - lo.toNat))))) := by
  have hr := r.isLt
  have em : (r - BitVec.ofNat 64 (m + 32)).toNat = r.toNat - (m + 32) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a1 : r - BitVec.ofNat 64 (m + 32) + BitVec.ofNat 64 m = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [memRegion_split_below (n := m + 32) h, em,
    msplit (r - BitVec.ofNat 64 (m + 32)) (i := m) (j := 32) (n := m + 32) rfl (by lia), a1,
    msplit (r - 32#64) (i := 8) (j := 24) (n := 32) rfl (by lia), a2,
    msplit (r - 24#64) (i := 8) (j := 16) (n := 24) rfl (by lia), a3,
    msplit (r - 16#64) (i := 8) (j := 8) (n := 16) rfl (by lia), a4]
  simp only [sepConj_assoc]

end ConLecheX86.Prove.F11.Nest
