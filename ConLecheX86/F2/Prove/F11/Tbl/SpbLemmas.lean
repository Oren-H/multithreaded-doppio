import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Tbl
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Tbl
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.Spb
open_if_ns ConLecheX86.Prove

/-- Weaken one factor `A` of an assertion (picked by cancellation) to `B`. -/
theorem sat_weak {m : DataMem} {G A B F : SepProp} (hm : m ⊨ G) (hG : G ⊢ A ∗ F) (hAB : A ⊢ B) : m ⊨ B ∗ F :=
  Satisfies.mono (entails_trans hG (sepConj_mono_left hAB)) hm

theorem zext32_toNat (x : BitVec 64) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x))).toNat = (x.setWidth 32).toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
    Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem zext64_toNat (x : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 x)).toNat = (x.setWidth 32).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

theorem ofNat64_toNat {k : Nat} (h : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat64_succ (k : Nat) : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- The value `b` written at the next index of the value buffer (the cells `cv` after the values `vs`). -/
theorem set_u32s (vs : List Handle) (cv : List (BitVec 32)) (hc : 0 < cv.length) (w : BitVec 32) (b : Handle)
    (hw : w = BitVec.ofNat 32 b) :
    (u32s vs ++ cv).set vs.length w = u32s (vs ++ [b]) ++ cv.tail := by
  cases cv with
  | nil => simp at hc
  | cons c cs =>
    subst hw
    have hl : (u32s vs).length = vs.length := by simp [u32s]
    rw [List.set_append_right _ _ (by lia), hl, Nat.sub_self]
    simp [u32s]

/-- The low 32 bits of a register that holds a handle `b`. -/
theorem lo32_handle {x : BitVec 64} {b : Nat} (h : x.toNat = b) : x.setWidth 32 = BitVec.ofNat 32 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]

/-- A true pure fact added in front of an assertion. -/
theorem sat_pure_add {m : DataMem} {G : SepProp} {p : Prop} (hp : p) (hm : m ⊨ G) : m ⊨ ⌜p⌝ ∗ G := by
  obtain ⟨hh, hx, hk⟩ := hm
  refine ⟨hh, ?_, hk⟩
  rw [pure_sepConj]
  exact ⟨hp, hx⟩

/-- The image's cells besides the arena words (`KCells` without the arena units `pointsToWords32 B us`). -/
def KRest (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    ConLecheX86.Prove.Store.HotCellsApp2 S x.img.tapp ∗
    ConLecheX86.Prove.Store.HotCellsLam2 S x.img.tlam ∗
    ConLecheX86.Prove.Store.HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

/-- `KCells` with the arena words apart, at the address `B'` (the register that holds `B`). -/
theorem kcells_split {V : ConLecheX86.F2.Prove.F7.KView} {S B B' : BitVec 64} {x : ConLecheX86.F2.Prove.F7.KImg V}
    (h : B' = B) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = X86WP.Heap.pointsToWords32 B' x.img.us ∗ KRest V S B x := by
  subst h
  simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2, KRest, sepConj_assoc]

theorem tag7_iff (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) = 7 ↔ ∃ ty b, v = .forallE ty b := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

/-- The frame's cells from the loop's `rsp` `r - 56` (`r` the entry's). -/
theorem frame_offs (r : BitVec 64) :
    r - 56#64 + 56#64 = r ∧ r - 56#64 + 48#64 = r - 8#64 ∧ r - 56#64 + 40#64 = r - 16#64 ∧
      r - 56#64 + 32#64 = r - 24#64 ∧ r - 56#64 + 24#64 = r - 32#64 ∧ r - 56#64 + 16#64 = r - 40#64 ∧
      r - 56#64 + 8#64 = r - 48#64 := by
  refine ⟨BitVec.sub_add_cancel _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`: the factors associated to the left, the frame `R`
last, then `any_frame` (no search over the positions). -/
syntax "xdropL " ident : tactic
macro_rules
  | `(tactic| xdropL $h) => `(tactic| (simp only [← sepConj_assoc] at $h:ident; exact ConLecheX86.Prove.F7.any_frame $h))

variable [XHost]

/-- The value buffer's two parts joined again (after a callee that reads the first part). -/
theorem wpS_rejoin32 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {xs ys : List (BitVec 32)}
    (hP : P ⊢ X86WP.Heap.pointsToWords32 a xs ∗
      (X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * xs.length)) ys ∗ F))
    (h : wpS p Q E s (Satisfies (X86WP.Heap.pointsToWords32 a (xs ++ ys) ∗ F))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  apply h m
  refine Satisfies.mono ?_ hm
  rw [WordList.words32_append, sepConj_assoc]
  exact hP

/-- A pure factor of the precondition of a `wpS` taken into the context. -/
theorem wpS_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {φ : Prop} (hP : P ⊢ ⌜φ⌝ ∗ F) (h : φ → wpS p Q E s (Satisfies F)) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  have hm1 := Satisfies.mono hP hm
  rw [pure_sepConj] at hm1
  obtain ⟨hh, ⟨hφ, hx⟩, hk⟩ := hm1
  exact h hφ m ⟨hh, hx, hk⟩

end ConLecheX86.F2.Prove.F11.Tbl.Spb
