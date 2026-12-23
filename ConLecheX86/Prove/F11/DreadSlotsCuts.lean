import ConLecheX86.Prove.F11.DreadSlotsCall
import ConLecheX86.Prove.F11.Code.IbClassReadSlots
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.KSpine
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.ClassOfMotiveVar
import ConLecheX86.Prove.Store.GenMakers
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.Prove.F11.Dread.SlotsProof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.Dread.SlotsModel

set_option linter.unusedVariables false

/-! ## Small lemmas -/

theorem bytesW_W64_surj (bs : List (BitVec 8)) (hl : bs.length = 8) :
    ∃ v : BitVec 64, bytesW .W64 v = bs := by
  refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 8 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 64 = 256 ^ 8 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- Eight owned bytes are a 64-bit cell. -/
theorem memRegion_eight (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ v : BitVec 64, a ↦₆₄ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨v, hv⟩ := bytesW_W64_surj bs hb.1
  refine ⟨v, ?_⟩
  show (a ↦₆₄ v).holds h
  have e : (a ↦₆₄ v) = (a ↦ₛ bytesW .W64 v) := ptsW_eq .W64 a v
  rw [e, hv]; exact hb.2

/-- `8 (m + 1)` bytes at `b + c`: the first word's bytes and the rest. -/
theorem region_step8 (b : BitVec 64) (c m : Nat) (h : m + 8 ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 c) (8 + m) =
      memRegion (b + BitVec.ofNat 64 c) 8 ∗ memRegion (b + BitVec.ofNat 64 (c + 8)) m := by
  rw [memRegion_split _ 8 m (by omega), BitVec.add_assoc]
  congr 3
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The stack area at the entry**: the frame's seventeen words (the body's `rsp` `b = r - 136`) and the area
below it. -/
theorem frame136 {lo r : BitVec 64} (h : lo.toNat + 136 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 136#64) 8 ∗ memRegion (r - 136#64 + 8#64) 8 ∗ memRegion (r - 136#64 + 16#64) 8 ∗
      memRegion (r - 136#64 + 24#64) 8 ∗ memRegion (r - 136#64 + 32#64) 8 ∗ memRegion (r - 136#64 + 40#64) 8 ∗
      memRegion (r - 136#64 + 48#64) 8 ∗ memRegion (r - 136#64 + 56#64) 8 ∗ memRegion (r - 136#64 + 64#64) 8 ∗
      memRegion (r - 136#64 + 72#64) 8 ∗ memRegion (r - 136#64 + 80#64) 8 ∗ memRegion (r - 136#64 + 88#64) 8 ∗
      memRegion (r - 136#64 + 96#64) 8 ∗ memRegion (r - 136#64 + 104#64) 8 ∗ memRegion (r - 136#64 + 112#64) 8 ∗
      memRegion (r - 136#64 + 120#64) 8 ∗ memRegion (r - 136#64 + 128#64) 8 ∗
      memRegion lo ((r - 136#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e136 : (r - 136#64).toNat = r.toNat - 136 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 136) h, e136]
  show memRegion (r - 136#64) 136 ∗ _ = _
  have z : r - 136#64 = r - 136#64 + BitVec.ofNat 64 0 := by rw [BitVec.add_zero]
  have r0 := region_step8 (r - 136#64) 0 128 (by omega)
  have r1 := region_step8 (r - 136#64) 8 120 (by omega)
  have r2 := region_step8 (r - 136#64) 16 112 (by omega)
  have r3 := region_step8 (r - 136#64) 24 104 (by omega)
  have r4 := region_step8 (r - 136#64) 32 96 (by omega)
  have r5 := region_step8 (r - 136#64) 40 88 (by omega)
  have r6 := region_step8 (r - 136#64) 48 80 (by omega)
  have r7 := region_step8 (r - 136#64) 56 72 (by omega)
  have r8 := region_step8 (r - 136#64) 64 64 (by omega)
  have r9 := region_step8 (r - 136#64) 72 56 (by omega)
  have r10 := region_step8 (r - 136#64) 80 48 (by omega)
  have r11 := region_step8 (r - 136#64) 88 40 (by omega)
  have r12 := region_step8 (r - 136#64) 96 32 (by omega)
  have r13 := region_step8 (r - 136#64) 104 24 (by omega)
  have r14 := region_step8 (r - 136#64) 112 16 (by omega)
  have r15 := region_step8 (r - 136#64) 120 8 (by omega)
  simp only [Nat.reduceAdd] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
  rw [z, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, ← z]
  simp only [sepConj_assoc]

theorem wpS_sepExists [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

theorem wpS_pureL [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem sl_zext32 {v : BitVec 64} {n : Nat} (h : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]
  omega

theorem racc_mono [XHost] {S rt top rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ top.toNat)
    (h2 : top.toNat ≤ rl.toNat) : IbRoomAcc S top rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have : (top - rt).toNat = top.toNat - rt.toNat := by
    simp only [BitVec.toNat_sub]; have := rt.isLt; omega
  omega

theorem sl_end {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem callEntry_regs_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_regs_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-! ## The cut table -/

variable (T : TierI)

/-- The values of the frame's variable words `48..96(%rsp)`. -/
structure VC where
  c48 : BitVec 64
  c56 : BitVec 64
  c64 : BitVec 64
  c72 : BitVec 64
  c80 : BitVec 64
  c88 : BitVec 64
  c96 : BitVec 64

variable [XHost]

/-- The frame's variable words. -/
def Vars (t : MachineData) (g : VC) : SepProp :=
  ((t.regs.rsp.toBitVec - 136#64 + 48#64) ↦₆₄ g.c48) ∗ ((t.regs.rsp.toBitVec - 136#64 + 56#64) ↦₆₄ g.c56) ∗
  ((t.regs.rsp.toBitVec - 136#64 + 64#64) ↦₆₄ g.c64) ∗ ((t.regs.rsp.toBitVec - 136#64 + 72#64) ↦₆₄ g.c72) ∗
  ((t.regs.rsp.toBitVec - 136#64 + 80#64) ↦₆₄ g.c80) ∗ ((t.regs.rsp.toBitVec - 136#64 + 88#64) ↦₆₄ g.c88) ∗
  ((t.regs.rsp.toBitVec - 136#64 + 96#64) ↦₆₄ g.c96)

/-- The weights of the cuts. -/
abbrev wW : Nat := 2 ^ 33
abbrev wK : Nat := 2 ^ 36

end ConLecheX86.Prove.F11.Dread.SlotsProof
