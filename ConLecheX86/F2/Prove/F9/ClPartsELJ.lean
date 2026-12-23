import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F9.ClCheckCap
import ConLecheX86.Prove.F9.ClPartsELJ
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.F9.ClCheck

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk PureAccepts)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK RO3 GrantAcc zbytes zbytes_split ArgCellsOf ArgCells wr_at
  addr_zero)
open ConLecheX86.F2.Prove.F9.ClCheck (Gaps gapOffs)
open ConLecheX86.Prove.F9.Top (TopModel FrontOut)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutT)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.Prove.F0.Layout (nb at' cellsAt cellsAt_append cellsAt_perm)
open ConLecheX86.Prove.F9.ClCheck.ELJ (z_setWidth z_lo z_hi)
open ConLecheX86.F2.Prove.F0.LayoutJoinM (f2Offs offsJoinM readCells u32At b1Cell entryLayoutJoinC
  EntryLayoutJoinMeets)
open ConLecheX86.F2.Prove.F0.LayoutMap (ofL)
open ConLecheX86.F2.Model.Layout (S_OVL_GEN S_HSAT S_LOCAL_BASE S_LOCAL_MASK S_LOCAL_SHIFT S_LBV_BASE S_SIZE
  HEIGHT_FIELD S_STACK_TOP S_ARENA_B S_WBASE S_IN_LEN S_WORK_LEN OFF_B1 W_SMALL_MIN W_END W_ARENA W_ARENA_SM)

namespace ConLecheX86.F2.Prove.F9.ClCheck.ELJ

def zeroOffsJ : List Nat :=
  ((List.range (S_SIZE / 8)).map (8 * ·)).filter fun o =>
    o ∉ offsJoinM ∧ o ∉ ConLecheX86.Prove.F0.Layout.clOffs ∧ o ∉ [S_OVL_GEN, S_HSAT]

theorem gaps_set_gap : (offsJoinM ++ ([S_OVL_GEN, S_HSAT] ++ zeroOffsJ)).Perm gapOffs := by
  decide +kernel

theorem gaps_split2 (S : BitVec 64) :
    Gaps S =
      cellsAt S (offsJoinM.map (·, 0#64)) ∗ cellsAt S ([S_OVL_GEN, S_HSAT].map (·, 0#64)) ∗
        cellsAt S (zeroOffsJ.map (·, 0#64)) := by
  unfold Gaps
  rw [← cellsAt_append, ← cellsAt_append, ← List.map_append, ← List.map_append]
  exact cellsAt_perm S (List.Perm.map _ gaps_set_gap.symm)

/-! ## The arena cell -/

/-- The arena's offset at the map the layout chooses. -/
theorem arena_ofL (L : Nat) : (ofL L).arena = if W_END ≤ L then W_ARENA else W_ARENA_SM := by
  unfold ofL; split <;> rfl

/-- On a return the arena cell lies past `W' + 2 MiB` and its 8 bytes inside the region. -/
theorem arena_room {L : Nat} (h : W_SMALL_MIN ≤ L) : 2097152 ≤ (ofL L).arena ∧ (ofL L).arena + 8 ≤ L := by
  rw [arena_ofL]
  split
  · rename_i hE
    simp only [W_ARENA, W_END] at hE ⊢
    omega
  · simp only [W_ARENA_SM, W_SMALL_MIN] at h ⊢
    omega

theorem zword32 (c : BitVec 64) : zbytes c 4 = (c ↦₃₂ 0#32) := by
  unfold zbytes; rw [pointsTo32_eq_pointsToBytes]; rfl

theorem addr_cell (W : BitVec 64) (A : Nat) (h : 2097152 ≤ A) :
    W + 2097152#64 + BitVec.ofNat 64 (A + OFF_B1 - 2097152) = W + BitVec.ofNat 64 A + BitVec.ofNat 64 OFF_B1 := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact congrArg (fun n : Nat => W + BitVec.ofNat 64 n) (by simp only [OFF_B1]; omega)

theorem addr_after (W : BitVec 64) (A : Nat) (h : 2097152 ≤ A) :
    W + 2097152#64 + BitVec.ofNat 64 (A + OFF_B1 - 2097152) + BitVec.ofNat 64 4 =
      W + BitVec.ofNat 64 (A + OFF_B1 + 4) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact congrArg (fun n : Nat => W + BitVec.ofNat 64 n) (by simp only [OFF_B1]; omega)

/-- The cells the layout call takes from the zero bytes past `W' + 2 MiB`: the u32 at `B + OFF_B1`, on a return. -/
def ArenaZ (a : CallArgs) : SepProp := b1Cell (ConLecheX86.F2.Prove.F9.ClCheck.ELM.elx a) 0#32

theorem arenaZ_eq (a : CallArgs) : ArenaZ a =
    if W_SMALL_MIN ≤ Lof a then (Wof a + BitVec.ofNat 64 (ofL (Lof a)).arena + BitVec.ofNat 64 OFF_B1) ↦₃₂ 0#32
    else emp := rfl

/-- The rest of the zero bytes past `W' + 2 MiB`: on a return, the bytes below the arena cell and the bytes above
it; otherwise all of them. -/
def ZRest (a : CallArgs) : SepProp :=
  if W_SMALL_MIN ≤ Lof a then
    zbytes (Wof a + 2097152#64) ((ofL (Lof a)).arena + OFF_B1 - 2097152) ∗
      zbytes (Wof a + BitVec.ofNat 64 ((ofL (Lof a)).arena + OFF_B1 + 4))
        (Lof a - ((ofL (Lof a)).arena + OFF_B1 + 4))
  else zbytes (Wof a + 2097152#64) (Lof a - 2097152)

/-- **The zero bytes past `W' + 2 MiB` are the arena cell and the rest.** -/
theorem arena_split : ∀ a, BootOK a →
    zbytes (Wof a + 2097152#64) (Lof a - 2097152) = ArenaZ a ∗ ZRest a := by
  intro a _
  rw [arenaZ_eq]
  unfold ZRest
  by_cases hL : W_SMALL_MIN ≤ Lof a
  · rw [if_pos hL, if_pos hL]
    obtain ⟨h1, h2⟩ := arena_room hL
    have e1 : Lof a - 2097152 = ((ofL (Lof a)).arena + OFF_B1 - 2097152) +
        (4 + (Lof a - ((ofL (Lof a)).arena + OFF_B1 + 4))) := by
      simp only [OFF_B1]; omega
    rw [e1, zbytes_split, zbytes_split, addr_after _ _ h1, addr_cell _ _ h1, zword32]
    exact sepConj_left_comm _ _ _
  · rw [if_neg hL, if_neg hL, emp_sepConj]

/-! ## The frame and the handover (NONMECH sections 4-5) -/

def ElF (a : CallArgs) : SepProp :=
  ((Wof a + 64#64) ↦₆₄ 4611686018427387904#64) ∗ ((Wof a + 1408#64) ↦₆₄ a.inp) ∗ ((Wof a + 1416#64) ↦₆₄ 0#64) ∗
    ((Wof a + 1424#64) ↦₆₄ 0#64) ∗ cellsAt (Wof a) (zeroOffsJ.map (·, 0#64)) ∗
    ((Wof a + BitVec.ofNat 64 S_OVL_GEN + 4#64) ↦₃₂ 0#32) ∗ ((Wof a + BitVec.ofNat 64 S_HSAT + 4#64) ↦₃₂ 0#32)

def ElOut (a : CallArgs) : SepProp :=
  readCells (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.elx a).toArgs ∗
    cellsAt (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.writesNoTopB (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a)
      (Wof a) a.b.size (Lof a)) ∗
    u32At (Wof a) S_OVL_GEN (BitVec.ofNat 32 1) ∗ u32At (Wof a) S_HSAT (BitVec.ofNat 32 HEIGHT_FIELD) ∗ ElF a

variable [XHost]

theorem el_pre : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → BootOK a →
    ConLecheX86.F2.Prove.F9.ClCheck.ArgCellsOfW a ∗ Gaps (Wof a) ∗ ArenaZ a ⊢
      entryLayoutJoinC.pre (ConLecheX86.F2.Prove.F9.ClCheck.ELM.elx a) e ∗ ElF a := by
  intro a e h14 _
  simp only [entryLayoutJoinC, h14]
  rw [gaps_split2]
  simp only [List.map_cons, List.map_nil, cellsAt, sepConj_emp]
  rw [pointsTo64_halves (Wof a + BitVec.ofNat 64 S_OVL_GEN) 0#64,
    pointsTo64_halves (Wof a + BitVec.ofNat 64 S_HSAT) 0#64]
  simp only [readCells, ConLecheX86.F2.Prove.F9.ClCheck.ELM.elx, ElF, ArenaZ, ConLecheX86.F2.Prove.F9.ClCheck.ArgCellsOfW, ArgCells, nb, S_WBASE,
    S_IN_LEN, S_WORK_LEN, u32At, z_setWidth, z_lo, z_hi]
  xent

theorem el_args : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → BootOK a → SliceOk a.work a.wlen →
    a.b.size < 2 ^ 64 → a.wlen < 2 ^ 64 →
    entryLayoutJoinC.args (ConLecheX86.F2.Prove.F9.ClCheck.ELM.elx a) e :=
  ConLecheX86.F2.Prove.F9.ClCheck.ELM.el_args

theorem el_acc : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a → BootOK a → WrOK (Wof a) (Lof a) →
    entryLayoutJoinC.acc (ConLecheX86.F2.Prove.F9.ClCheck.ELM.elx a) e := by
  intro a e h14 hb hw
  have hb' : (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat + 2097152 ≤ a.wlen := hb
  refine ⟨?_, fun hL => ?_⟩
  · rw [h14]
    exact wr_at hw 0 4096 (by show 0 + 4096 ≤ a.wlen - _; omega) (addr_zero _)
  · have hL' : W_SMALL_MIN ≤ Lof a := hL
    obtain ⟨-, h2⟩ := arena_room hL'
    show WrOK (Wof a + BitVec.ofNat 64 (ofL (Lof a)).arena + BitVec.ofNat 64 OFF_B1) 4
    exact wr_at hw ((ofL (Lof a)).arena + OFF_B1) 4 (by simp only [OFF_B1]; omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add])

theorem el_ends : ∀ a (e : MachineData) a' s,
    entryLayoutJoinC.ends (ConLecheX86.F2.Prove.F9.ClCheck.ELM.elx a) e a' s → GiveUpAt e a' s :=
  fun _ _ _ _ h => h.1

theorem el_post : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
    entryLayoutJoinC.res (ConLecheX86.F2.Prove.F9.ClCheck.ELM.elx a) e e' →
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a ∧
      (entryLayoutJoinC.post (ConLecheX86.F2.Prove.F9.ClCheck.ELM.elx a) e e' ∗ ElF a ⊢
        ((Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
          ((Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗ ArenaZ a ∗ ElOut a) := by
  intro a e e' h14 hres
  refine ⟨hres, ?_⟩
  simp only [entryLayoutJoinC, h14]
  rw [ConLecheX86.F2.Prove.F9.ClCheck.ELM.cellsAt_writesJoinM_topB]
  simp only [ElOut, ArenaZ, ConLecheX86.F2.Prove.F9.ClCheck.ELM.top, ConLecheX86.F2.Prove.F9.ClCheck.ELM.B,
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf, ConLecheX86.F2.Prove.F9.ClCheck.ELM.elx, S_STACK_TOP, S_ARENA_B, at']
  xent

end ConLecheX86.F2.Prove.F9.ClCheck.ELJ
