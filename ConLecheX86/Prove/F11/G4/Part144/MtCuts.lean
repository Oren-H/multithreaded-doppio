import ConLecheX86.Prove.F11.G4.Part144.MtModel
import ConLecheX86.Prove.F11.G4.Part144.MtFrame
import ConLecheX86.Prove.F11.G4.P6Spec
import ConLecheX86.Prove.F11.G4.P6RO
import ConLecheX86.Prove.F11.G4.P1Spec
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.G4T.ACallees
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F7.OffCycle
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.Mt

/-- The code is the one the tree reads from the pinned text: the name is written out so that
the stepping tactics see the blocks (they unfold the code's definition one step). -/
scoped notation "mtCode" => ConLecheX86.Prove.F11.G4.P6.MinorTy.code

variable [XHost] (T : TierI)

/-! ## The ghost of a cut -/

/-- What the first four steps of the function left: the class record `ci` (at `ciA`), the opened fields `fvs`
(the list at `fvsA`), the residual `res`, the walked domains `ws` (at `wsA`), the ihs array at `ihsA`. -/
structure Pre4 where
  ci : TargetMajor
  ciA : BitVec 64
  fvs : List Handle
  fvsA : BitVec 64
  res : Handle
  ws : List Handle
  wsA : BitVec 64
  ihsA : BitVec 64

def GhLive (st : Store) (p : Pre4) (ihs : List Handle) : Prop :=
  LiveE st p.res ∧ (∀ h ∈ p.fvs, LiveE st h) ∧ (∀ h ∈ p.ws, LiveE st h) ∧
    (∀ h ∈ ihs, LiveE st h) ∧ P1.TmLive st p.ci ∧ (∀ h ∈ p.ci.ds, LiveE st h)

/-- The u32 cells of a handle list. -/
abbrev u32s (hs : List Handle) : List (BitVec 32) := hs.map (BitVec.ofNat 32)

/-- The thirteen slots of the frame at a cut inside the loop: the first seven hold the steps' results, the six
above them are scratch. -/
def LoopSlots (a : IArgs T MtA) (p : Pre4) (sp : BitVec 64) : SepProp :=
  (sp ↦₆₄ BitVec.ofNat 64 a.a.c) ∗ ((sp + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.d) ∗
    ((sp + 16#64) ↦₆₄ p.ciA) ∗ ((sp + 24#64) ↦₆₄ p.fvsA) ∗
    ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 p.res) ∗ ((sp + 40#64) ↦₆₄ p.wsA) ∗
    ((sp + 48#64) ↦₆₄ p.ihsA) ∗ cellsDown (sp + 56#64) 6

/-- The four saved registers and the return address above the slots. -/
def SavedSlots (sp : BitVec 64) (ra : Int64) (t : MachineData) : SepProp :=
  ((sp + 104#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((sp + 112#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 120#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 128#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((sp + 136#64) ↦₆₄ ra.toBitVec)

def slotLo (sp : BitVec 64) (v : BitVec 32) : SepProp := (sp ↦₃₂ v) ∗ memRegion (sp + 4#64) 4

/-- A 32-bit cell is four owned bytes. -/
theorem pointsTo32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (unpack32 v)
  rw [← pointsTo32_eq_pointsToBytes] at h
  rwa [unpack32_length] at h

/-- **A W_IB list is its bytes**: `4 |vs|` owned bytes at `L`. -/
theorem ibList_memRegion : ∀ (vs : List (BitVec 32)) (L : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    IbList L vs ⊢ memRegion L (4 * vs.length)
  | [], L, _ => by
    rw [show 4 * ([] : List (BitVec 32)).length = 0 from rfl, memRegion_zero]
    exact Entails.refl _
  | v :: vs, L, hle => by
    rw [List.length_cons] at hle
    have hl : 4 * vs.length ≤ 2 ^ 64 := by omega
    rw [show (v :: vs).length = vs.length + 1 from rfl,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length from by omega,
      memRegion_split L 4 (4 * vs.length) (by omega)]
    exact sepConj_mono (pointsTo32_memRegion L v) (ibList_memRegion vs (L + BitVec.ofNat 64 4) hl)

/-- The address `n` bytes above `lo`, as a number, when nothing wraps. -/
theorem toNat_add_ofNat {lo : BitVec 64} {n : Nat} (h : lo.toNat + n < 2 ^ 64) :
    (lo + BitVec.ofNat 64 n).toNat = lo.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **Two neighbouring regions are one**: `[lo, mid)` and `[mid, hi)` joined. -/
theorem memRegion_join {lo mid hi : BitVec 64} (h1 : lo.toNat ≤ mid.toNat) (h2 : mid.toNat ≤ hi.toNat) :
    memRegion lo (mid.toNat - lo.toNat) ∗ memRegion mid (hi.toNat - mid.toNat) =
      memRegion lo (hi.toNat - lo.toNat) := by
  have hhi := hi.isLt
  rw [show hi.toNat - lo.toNat = (mid.toNat - lo.toNat) + (hi.toNat - mid.toNat) from by omega,
    memRegion_split lo (mid.toNat - lo.toNat) (hi.toNat - mid.toNat) (by omega)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat (by omega)]
  omega

/-- **A list of 64-bit words is its bytes.** -/
theorem words64_memRegion : ∀ (vs : List (BitVec 64)) (L : BitVec 64), 8 * vs.length ≤ 2 ^ 64 →
    (L ↦₆₄* vs) ⊢ memRegion L (8 * vs.length)
  | [], L, _ => by
    rw [show 8 * ([] : List (BitVec 64)).length = 0 from rfl, memRegion_zero]
    exact Entails.refl _
  | v :: vs, L, hle => by
    rw [List.length_cons] at hle
    have hl : 8 * vs.length ≤ 2 ^ 64 := by omega
    rw [show (v :: vs).length = vs.length + 1 from rfl,
      show 8 * (vs.length + 1) = 8 + 8 * vs.length from by omega,
      memRegion_split L 8 (8 * vs.length) (by omega)]
    exact sepConj_mono (pointsTo64_memRegion L v) (words64_memRegion vs (L + BitVec.ofNat 64 8) hl)

/-- **One step of the give-back**: the first two of a chain of neighbouring regions joined. -/
theorem regions_join_left {lo mid hi : BitVec 64} {X : SepProp} (h1 : lo.toNat ≤ mid.toNat)
    (h2 : mid.toNat ≤ hi.toNat) :
    memRegion lo (mid.toNat - lo.toNat) ∗ (memRegion mid (hi.toNat - mid.toNat) ∗ X) ⊢
      memRegion lo (hi.toNat - lo.toNat) ∗ X := by
  rw [← sepConj_assoc, memRegion_join h1 h2]
  exact Entails.refl _

/-- **Every 4-byte list is the little-endian bytes of one 32-bit word** (the `W32` form of the engine's
`bytesW_W64_surj`). -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- **Four owned bytes are a 32-bit cell of an unknown value** (the `W32` form of `memRegion_eight`). The copy
loops need it: `ib_alloc` hands the `all` array back as bytes, and a 32-bit store at a scaled index
(`movl %edx, (%rax,%rcx,4)`) is stepped only against a CELL LIST at the array's base. -/
theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨rfl, hv⟩

/-- **One cell appended to a cell list** (the copy loops write the array one cell at a time). -/
theorem words32_snoc (a : BitVec 64) (vs : List (BitVec 32)) (v : BitVec 32) :
    X86WP.Heap.pointsToWords32 a (vs ++ [v]) =
      X86WP.Heap.pointsToWords32 a vs ∗ ((a + BitVec.ofNat 64 (4 * vs.length)) ↦₃₂ v) := by
  rw [WordList.words32_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil,
    sepConj_emp]

/-- **The copy loops' step on the array**: the written prefix and the next four bytes of the unwritten part
are the prefix with one more (unknown) cell, which is the form a 32-bit store at a scaled index is stepped
against. `X` is everything the assertion holds to the right of the array. -/
theorem cp_merge (a : BitVec 64) (vs : List (BitVec 32)) (m n : Nat) (X : SepProp)
    (hm : m = 4 + n) (hn : 4 + n ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a vs ∗ (memRegion (a + BitVec.ofNat 64 (4 * vs.length)) m ∗ X)
      = ∃∗ v : BitVec 32, (X86WP.Heap.pointsToWords32 a (vs ++ [v]) ∗
          (memRegion (a + BitVec.ofNat 64 (4 * vs.length) + 4#64) n ∗ X)) := by
  subst hm
  rw [memRegion_split (a + BitVec.ofNat 64 (4 * vs.length)) 4 n hn, memRegion_four,
    sepExists_sepConj_left, sepExists_sepConj_left, sepExists_sepConj_right]
  refine congrArg SepProp.sepExists (funext fun v => ?_)
  rw [words32_snoc]
  ac_rfl

/-! ## The loop head -/

/-! ## The cuts -/

end ConLecheX86.Prove.F11.G4.Part144.MinorTy
