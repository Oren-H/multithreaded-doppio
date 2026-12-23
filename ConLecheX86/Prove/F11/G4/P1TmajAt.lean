-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.G4.P1SlotVar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P1

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4.PiecesCode (code code_eq_text)

/-- Two u32 cells at `a`, `a + 4` are the u64 cell of their little-endian join `y ++ x`. -/
theorem pts32_pair (a : BitVec 64) (x y : BitVec 32) :
    ((a ↦₃₂ x) ∗ ((a + 4#64) ↦₃₂ y)) = (a ↦₆₄ (y ++ x)) := by
  rw [pointsTo32_eq_pointsToBytes, pointsTo32_eq_pointsToBytes, pointsTo64_eq_pointsToBytes]
  have e : unpack64 (y ++ x) = unpack32 x ++ unpack32 y := by
    simp (disch := decide) only [unpack64, unpack32, List.cons_append, List.nil_append,
      BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le]
  rw [e, pointsToBytes_append, unpack32_length]

/-- The join of two u32 values below `2^32`, as one number. -/
theorem append_ofNat32 (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (BitVec.ofNat 32 y ++ BitVec.ofNat 32 x) = BitVec.ofNat 64 (x + y * 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (by omega)]
  omega

theorem decodeN_lt32 {st : Store} {u : Handle} (hwf : st.WF) (h : (st.decodeN u).isSome) : u < 2 ^ 32 := by
  rcases hn : st.node? u with _ | v
  · exfalso
    rw [ConLecheX86.Model.Store.decodeN] at h
    simp [ConLecheX86.Model.Store.viewN?, hn] at h
  · exact (handle_bounds hwf hn).2

theorem decodeLs_lt32 {st : Store} {u : Handle} (hwf : st.WF) (h : (st.decodeLs u).isSome) : u < 2 ^ 32 := by
  rcases hn : st.node? u with _ | v
  · exfalso
    simp [ConLecheX86.Model.Store.decodeLs, ConLecheX86.Model.Store.viewLs?, hn] at h
  · exact (handle_bounds hwf hn).2

/-- `targetMajorDefault`'s answer at the name `an` and the level list `ls`. -/
def tmDefault (an ls : Handle) : TargetMajor :=
  { ind := an, lvls := ls, ds := [], nPc := 0, nIdx := 0, ctors := [], member := none, nfs := [], pfvs := [] }

variable [XHost] (T : TierI)

/-- A pure fact of the memory assertion, taken out. -/
theorem wpS_sat_pure' {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
theorem callEntry_r14'' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem callEntry_rdi'' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem mr_split_at (b : BitVec 64) (o i j n o' : Nat) (hn : i + j = n) (ho : o + i = o') (h : n ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 o) n =
      memRegion (b + BitVec.ofNat 64 o) i ∗ memRegion (b + BitVec.ofNat 64 o') j := by
  subst hn ho
  rw [memRegion_split _ i j h, BitVec.add_assoc, BitVec.ofNat_add]

omit [XHost] in
theorem region64_pieces (b : BitVec 64) : memRegion b 64 =
    memRegion b 4 ∗ memRegion (b + 4#64) 4 ∗ memRegion (b + 8#64) 4 ∗ memRegion (b + 12#64) 4 ∗
      memRegion (b + 16#64) 4 ∗ memRegion (b + 20#64) 4 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗
        memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 4 ∗ memRegion (b + 60#64) 4 := by
  rw [show memRegion b 64 = memRegion b (4 + 60) from rfl, memRegion_split b 4 60 (by decide),
    mr_split_at b 4 4 56 60 8 rfl rfl (by decide), mr_split_at b 8 4 52 56 12 rfl rfl (by decide),
    mr_split_at b 12 4 48 52 16 rfl rfl (by decide), mr_split_at b 16 4 44 48 20 rfl rfl (by decide),
    mr_split_at b 20 4 40 44 24 rfl rfl (by decide), mr_split_at b 24 8 32 40 32 rfl rfl (by decide),
    mr_split_at b 32 8 24 32 40 rfl rfl (by decide), mr_split_at b 40 8 16 24 48 rfl rfl (by decide),
    mr_split_at b 48 8 8 16 56 rfl rfl (by decide), mr_split_at b 56 4 4 8 60 rfl rfl (by decide)]

end ConLecheX86.Prove.F11.G4.P1
