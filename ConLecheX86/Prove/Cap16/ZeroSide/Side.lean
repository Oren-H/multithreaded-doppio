import ConLecheX86.Prove.Cap16.ZeroSide.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.Cap16.ZeroSide.Side

/-! ## The code -/

def b3 : Program := ⸨prog|
cap_zero_side__wrap:
  callq walk_wrap
  jmp cap_zero_side__pins⸩

/-- The cut points: the entry, the join `cap_zero_side__pins` (two predecessors), and the carry path. -/
inductive Cut | entry | pins | wrap

variable [XHost]

/-- What this text promises about the registers at a point where the pad is on the stack. -/
abbrev PinRegs (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ s.df = false ∧
  Kept t s ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9

abbrev PinCells (x : ZsArgs) (S : BitVec 64) (W : SepProp) : SepProp :=
  (x.xmap.zeroed ∗ x.xrec.zeroed ∗ x.pair.zeroed ∗ x.rulet.zeroed ∗ x.leqv.zeroed ∗ x.inst.zeroed) ∗
  W ∗ ((S + oXrecTop) ↦₆₄ 1#64) ∗ ((S + oXmapCount) ↦₆₄ 0#64) ∗
  ((S + oPnN) ↦₆₄ x.pnN) ∗ ((S + oPnNext) ↦₆₄ x.pnNext) ∗
  ((S + oArenaTop) ↦₆₄ x.arenaTop) ∗ ((S + oArenaLimit) ↦₆₄ x.arenaLimit) ∗
  ((S + oFlushN) ↦₆₄ x.flushN) ∗ x.roWords S

/-- The walk words when the generation did NOT carry: bumped by one, the area untouched. -/
abbrev WalkDone (x : ZsArgs) (S : BitVec 64) : SepProp :=
  (x.wbase ↦₆₄* x.warea) ∗ ((S + oWalkGen) ↦₃₂ (x.gen + 1#32))

/-- The walk words on the carry path, BEFORE `walk_wrap` runs: the generation is 0 and the area is still the
entry's. -/
abbrev WalkCarry (x : ZsArgs) (S : BitVec 64) : SepProp :=
  (x.wbase ↦₆₄* x.warea) ∗ ((S + oWalkGen) ↦₃₂ 0#32)

/-- The memory of the post, with the walk words `W` as the path left them. -/
abbrev OutCells (x : ZsArgs) (S : BitVec 64) (W : SepProp) : SepProp :=
  (x.xmap.zeroed ∗ x.xrec.zeroed ∗ x.pair.zeroed ∗ x.rulet.zeroed ∗ x.leqv.zeroed ∗ x.inst.zeroed) ∗
  W ∗ x.wrWords' S ∗ x.roWords S

/-- The `jb` is taken exactly when the generation wrapped: the branch arrives as a statement about `toNat`,
the cut's fact as the machine-word equation. -/
theorem gen_carry {g : BitVec 32} (h : 2 ^ 32 ≤ 1 + g.toNat) : g + 1#32 = 0#32 := by
  have := g.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]
  omega

/-- The fall-through: the generation did not wrap. -/
theorem gen_nocarry {g : BitVec 32} (h : 1 + g.toNat < 2 ^ 32) : ¬ (g + 1#32 = 0#32) := by
  intro hq
  have hh := congrArg BitVec.toNat hq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero] at hh
  omega

/-- The carry path: `walk_wrap` ran, so the area is `clearStamps` of its entry words and the generation 1. -/
theorem walkOut_carry {x : ZsArgs} {S : BitVec 64} (hc : x.gen + 1#32 = 0#32) :
    (x.wbase ↦₆₄* ConLecheX86.Prove.Walk.clearStamps x.warea) ∗ ((S + oWalkGen) ↦₃₂ 1#32) ⊢
      WalkOut x S :=
  fun _ hp => ⟨1#32, ConLecheX86.Prove.Walk.clearStamps x.warea,
    SepProp.pure_intro (Or.inr ⟨hc, rfl, rfl⟩) _ hp⟩

/-- The plain path: the generation did not carry, so `addl $1` alone did the work. -/
theorem walkOut_done {x : ZsArgs} {S : BitVec 64} (hc : x.gen + 1#32 ≠ 0#32) :
    WalkDone x S ⊢ WalkOut x S :=
  fun _ hp => ⟨x.gen + 1#32, x.warea, SepProp.pure_intro (Or.inl ⟨hc, rfl, rfl⟩) _ hp⟩

end ConLecheX86.Prove.Cap16.ZeroSide.Side
