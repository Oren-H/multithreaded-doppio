import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.Prove.F7.IotaBModel
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Cuts
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

open_if_ns ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

/-! ## The frame and the state at the two call cuts -/

/-- The frame of `leaf_guard` above the state block, from the block's base `sb = rsp`: the return cell at
`sb + 4152`, the three saved registers, and the 8 bytes of padding at `sb + 4120` (the block itself is the
4120 bytes `[sb, sb + 4120)`). -/
def FrameG (ra : Int64) (t : MachineData) (sb : BitVec 64) : SepProp :=
  ((sb + 4152#64) ↦₆₄ ra.toBitVec) ∗ ((sb + 4144#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((sb + 4136#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sb + 4128#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    memRegion (sb + 4120#64) 8

/-- **Nothing is live at `gen`**: every slot of the walk area is stamped below `gen`. What a generation bump
leaves (`StampsLe` before it, no wrap) and what `walk_wrap` leaves (every stamp `0`, `gen = 1`). -/
def AllDead (gen : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  ∀ j, j < aSlots → (wGen ws j).toNat < gen.toNat

theorem AllDead.stampsLe {gen : BitVec 32} {ws : List (BitVec 64)} (h : AllDead gen ws) :
    StampsLe gen ws := fun j hj => Nat.le_of_lt (h j hj)

theorem AllDead.deadExcept {gen : BitVec 32} {ws : List (BitVec 64)} (h : AllDead gen ws) (k : Nat) :
    DeadExcept k gen ws := fun j hj _ => h j hj

/-- Nothing live at `gen` means no other kind has a live slot either. -/
theorem AllDead.liveFrom {gen gen' : BitVec 32} {ws' ws : List (BitVec 64)} (h : AllDead gen' ws')
    (k : Nat) (hk : k < 16) : LiveFrom k gen ws gen' ws' := by
  intro i hi hg
  refine absurd (congrArg BitVec.toNat hg) (Nat.ne_of_lt (h (kslot k i) ?_))
  show k * kSlots + i < aSlots
  unfold aSlots kSlots at *
  omega

/-- Nothing live at `gen` means the walk's PRE holds at every handle. -/
theorem AllDead.memoLE {gen : BitVec 32} {ws : List (BitVec 64)} (h : AllDead gen ws) (st : Store) (m : Bool)
    (b : Blk) (e : Nat) : MemoLE st m b gen ws e := by
  intro i hi hg _
  refine absurd (congrArg BitVec.toNat hg) (Nat.ne_of_lt (h (kslot leafKind i) ?_))
  show leafKind * kSlots + i < aSlots
  unfold aSlots leafKind kSlots at *
  omega

/-- A kind other than `leafKind` is dead at `gen`, so the walk's "nothing live was lost" holds for it
whatever the caller's area was. -/
theorem deadExcept_liveFromNe {gen gen0 : BitVec 32} {ws ws0 : List (BitVec 64)}
    (h : DeadExcept leafKind gen ws) {k : Nat} (hk : k < 16) (hne : k ≠ leafKind) :
    LiveFrom k gen0 ws0 gen ws := by
  intro i hi hg
  refine absurd (congrArg BitVec.toNat hg) (Nat.ne_of_lt (h (kslot k i) ?_ ?_))
  · show k * kSlots + i < aSlots
    unfold aSlots kSlots at *
    omega
  · have e : kslot k i / kSlots = k := by
      show (k * kSlots + i) / kSlots = k
      rw [Nat.mul_comm, Nat.mul_add_div (by unfold kSlots; omega), Nat.div_eq_of_lt hi, Nat.add_zero]
    rw [e]
    exact hne

/-- What holds at both call cuts: the machine's registers and stack, and the walk area dead at `gen` (`fab` in
`rbp` only in mode 0: run1's call passes the block in `rbp`). -/
def Common (x : GuardArgs) (t : MachineData) (m : Bool) (gen : BitVec 32) (ws : List (BitVec 64)) (b : Blk)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 4152#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    (m = false → s.regs.rbp.toBitVec.toNat = t.regs.rdi.toBitVec.toNat) ∧
    s.regs.rbx.toBitVec.toNat = t.regs.rsi.toBitVec.toNat ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lo.toNat + 4160 ≤ t.regs.rsp.toBitVec.toNat ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ leafGuardNC.args x t.noMem ∧ leafGuardNC.acc x t.noMem ∧
    BlkOK m b ∧ ws.length = aWords ∧ AllDead gen ws ∧
    (∀ k, k < 16 → k ≠ leafKind → LiveFrom k x.gen x.mws gen ws)

/-! ## The cut table -/

inductive Cut
  /-- the entry -/
  | entry
  /-- `leaf_guard__run1`: the block is empty, mode 0 -/
  | run1 (gen : BitVec 32) (ws : List (BitVec 64)) (b : Blk)
  /-- `leaf_guard__run2`: the block holds exactly `Lf fab`, mode 1, nothing marked -/
  | run2 (gen : BitVec 32) (ws : List (BitVec 64)) (b : Blk)

def cuts (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "leaf_guard"
    | .run1 .. => "leaf_guard__run1"
    | .run2 .. => "leaf_guard__run2"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ leafGuardNC.args x s ∧ leafGuardNC.acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .run1 gen ws b => fun s => Common x t false gen ws b s ∧ b.c = 0 ∧ b.found = 0
    | .run2 gen ws b => fun s => Common x t true gen ws b s ∧ b.found = 0 ∧
        (∀ l, l ∈ b.cs ↔ l ∈ Lf x.st t.regs.rdi.toBitVec.toNat)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (leafGuardNC.pre x t.noMem ∗ R))
    | .run1 gen ws b => fun s => SepProp.Satisfies (FrameG ra t s.regs.rsp.toBitVec ∗
        ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ WalkCells t.regs.r14.toBitVec x.lim gen x.wbase ws ∗
          BlkCells s.regs.rsp.toBitVec false b ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
    | .run2 gen ws b => fun s => SepProp.Satisfies (FrameG ra t s.regs.rsp.toBitVec ∗
        ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ WalkCells t.regs.r14.toBitVec x.lim gen x.wbase ws ∗
          BlkCells s.regs.rsp.toBitVec true b ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
  meas
    | .entry => fun _ => 2
    | .run1 .. => fun _ => 1
    | .run2 .. => fun _ => 0

/-! ## The call rule of `leafGoC` -/

omit [XHost] in
/-- The generation as `movl 532(%r14), %r11d` leaves it in the register. -/
theorem gen_reg (gen : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 gen) = gen := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := gen.isLt
  omega

theorem wpS_callGo {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {N : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (leafGoC N).Meets 0 f) (y : GoArgs)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (GoMem y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec
        (s.regs.rsp.toBitVec - 8#64) y.mws y.b ∗ F))
    (hargs : s.regs.rdi.toBitVec.toNat = y.e ∧ y.e < N ∧ StoreImgOK2 y.st y.img ∧
      (y.st.decodeE y.e).isSome ∧ BlkOK y.m y.b ∧ y.mws.length = aWords ∧
      y.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe y.gen y.mws ∧ DeadExcept leafKind y.gen y.mws ∧
      MemoLE y.st y.m y.b y.gen y.mws y.e ∧ y.lo.toNat + 32 ≤ y.lim.toNat ∧
      s.regs.r10.toBitVec = y.wbase ∧ BitVec.setWidth 32 s.regs.r11.toBitVec = y.gen)
    (hacc : RdOK s.regs.r15.toBitVec (4 * y.img.us.length) ∧ RdOK (s.regs.r14.toBitVec + 56#64) 8 ∧
      RdOK (s.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (s.regs.r14.toBitVec + 928#64) 8 ∧
      WrOK y.wbase (8 * aWords) ∧ WrOK s.regs.rbp.toBitVec 4120 ∧
      StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8#64))
    (hret : ∀ (s' : MachineData) (b' : Blk) (ws' : List (BitVec 64)), GoPost y b' ws' →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (GoMem y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec
          (s.regs.rsp.toBitVec - 8#64) ws' b' ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      GiveUpAt (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine X86WP.Mech.wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by omega) ?_ hal hdf ?_ ?_
    ?_ ?_ hstk
  · simp only [leafGoC, callEntry, Reg64s.get64, Reg64s.set64]
    exact hmem
  · simp only [leafGoC, callEntry, Reg64s.get64, Reg64s.set64]
    exact hargs
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [leafGoC, callEntry, Reg64s.get64, Reg64s.set64, sepExists_sepConj_left,
      sepExists_sepConj_right] at hh1
    obtain ⟨r, hh1⟩ := hh1
    simp only [sepConj_assoc] at hh1
    rw [sepConj_left_comm, pure_sepConj] at hh1
    exact hret s' r.1 r.2 hh1.1 mm ⟨hh, hh1.2, hh2⟩
  · intro ra' a' s' hg' hm'
    exact hend ra' a' s' hg' hm'
  · simp only [leafGoC, callEntry, Reg64s.get64, Reg64s.set64]
    exact hacc

/-! ## The first call: `leaf_go` in mode 0 collects the leaves of `fab` -/

set_option maxHeartbeats 2000000 in
theorem r_run1 {k : Nat} (hk : XInfixAt code k)
    (hgo : ∀ N, (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (ws : List (BitVec 64)) (b : Blk) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.run1 gen ws b) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h13, h14, h15, hbp, hbx, hal8, hroom, harea, hargs, hacc, hblk, hwlen, hdead,
    hlive⟩, hc0, hf0⟩ := hpre
  have hrl := t.regs.rsp.toBitVec.isLt
  have hsbn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 4152 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub8]
  have hargsC := hargs
  have haccC := hacc
  obtain ⟨hwf0, hvfab, hvbase, hmwslen, hmwstamps, hwb, holim⟩ := hargs
  have hwlo := harea.2.2
  have hlole := harea.1
  obtain ⟨haccB, haccLim, haccGen, haccBase, haccArea, -⟩ := hacc
  rw [← h14] at haccLim haccGen haccBase
  rw [← h15] at haccB
  obtain ⟨-, -, -, -, hfab32⟩ := live_facts2 hwf0 (Option.isSome_iff_exists.1 hvfab).choose_spec
  simp only [WalkCells]
  rw [← h14]
  xrun hk
  refine wpS_callGo (F := FrameG ra t s.regs.rsp.toBitVec ∗ R) (by xtgt)
    (hgo (t.regs.rdi.toBitVec.toNat + 1))
    (⟨x.st, x.img, x.lim, gen, x.wbase, ws, x.lo, false, b, t.regs.rdi.toBitVec.toNat⟩ : GoArgs)
    ?hmem ?hargs ?hacc (by omega) hdf ?hstk ?hret ?hend
  case hmem =>
    simp only [leafGoC, GoMem, WalkCells, X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    rw [h14, h15, hsplit]
    xent
  case hargs =>
    refine ⟨Whnf.zext32 (hbp rfl) hfab32, Nat.lt_succ_self _, hwf0, ?_, hblk, hwlen, hwb,
      hdead.stampsLe, hdead.deadExcept _, hdead.memoLE _ _ _ _, holim, rfl, gen_reg gen⟩
    exact Mdl.decodeE_isSome_of_live hwf0.wf hvfab
  case hacc =>
    simp only [leafGoC, X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    refine ⟨by xacc, by xacc, by xacc, by xacc, by xacc, by xacc, ?_⟩
    show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
    rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 4160 by
      rw [hsp]; bv_omega]
    exact harea.below (by omega)
  case hstk =>
    simp only [X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    exact ⟨by xacc, by xacc⟩
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (Or.inr ⟨?_, Whnf.end_any hm' (by xent)⟩))
    refine hg'.trans ?_ ?_ ?_
    · simp only [X86WP.Mech.callEntry, Reg64s.set64, MachineData.noMem]; exact h14
    · simp only [X86WP.Mech.callEntry, Reg64s.set64, MachineData.noMem]; exact h15
    · simp only [X86WP.Mech.callEntry, MachineData.noMem]
      exact hkept
  case hret =>
    intro s1 b1 ws1 hgp1
    obtain ⟨hok1, hgrow1, hdone1, hlen1, hst1, hde1, hml1, hka1⟩ := hgp1
    dsimp only at hok1 hgrow1 hdone1 hlen1 hst1 hde1 hml1 hka1
    have hcsb : b.cs = [] := by simp [Blk.cs, hc0]
    have hcs1 : ∀ l, l ∈ b1.cs ↔ l ∈ Lf x.st t.regs.rdi.toBitVec.toNat := by
      intro l
      constructor
      · intro hl
        rcases hgrow1.2.1 l hl with h | h
        · rw [hcsb] at h; exact absurd h (List.not_mem_nil)
        · exact h
      · intro hl
        exact hdone1 l hl
    have hb1ok : BlkOK true b1 :=
      ⟨hok1.1, hok1.2.1, hok1.2.2.1, hok1.2.2.2.1, by simp⟩
    have hfound1 : b1.found = 0 := by rw [hgrow1.2.2, hf0]
    simp only [GoMem, BlkCells, WalkCells]
    xrun hk
    ·
      have hnc : gen.toNat + 1 < 2 ^ 32 := by
        have := (by assumption : decide (4294967296 ≤ 1 + gen.toNat) = false)
        simp only [decide_eq_false_iff_not, Nat.not_le] at this
        omega
      have hgen1 : (gen + 1#32).toNat = gen.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hdead1 : AllDead (gen + 1#32) ws1 := by
        intro j hj
        rw [hgen1]
        have := hst1 j hj
        omega
      xcut (.run2 (gen + 1#32) ws1 b1)
      · exact ⟨⟨hsp, by rfl, hkept, h13, h14, h15, fun h => absurd h (by decide), hbx, hal8, hroom, harea,
          hargsC, haccC, hb1ok, hlen1, hdead1, fun kk hkk _ => hdead1.liveFrom kk hkk⟩, hfound1, hcs1⟩
      · simp only [BlkCells, WalkCells, Bool.toNat_true]
        rw [hsplit]
        rw [h14, h15] at hm
        xsep hm
    ·
      refine X86WP.Mech.wpS_callR' (D := 8) (F := ?F)
        (x := (⟨ws1, x.wbase, gen + 1#32⟩ : ConLecheX86.Prove.Walk.Wrap.WrapArgs))
        (by xtgt) hw (by omega) (by omega) ?hmem (by omega) (by rfl) ⟨hlen1, hwb⟩ ?hret
        (fun _ _ _ hg _ => absurd hg (by simp [ConLecheX86.Prove.Walk.Wrap.wrapC]))
        ⟨by xacc, by xacc, by xacc⟩ ⟨by xacc, by xacc⟩
      case hmem =>
        simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
        xent
      case hret =>
        intro s2 hres2
        simp only [ConLecheX86.Prove.Walk.Wrap.wrapC, X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        have hwlen2 : (clearStamps ws1).length = aWords := by
          rw [length_clearStamps]; exact hlen1
        have hdead2 : AllDead 1#32 (clearStamps ws1) := by
          intro j hj
          have hjl : 2 * j + 1 < ws1.length := by
            rw [hlen1]
            unfold aSlots kSlots at hj
            unfold aWords kWords
            omega
          rw [wGen_clearStamps ws1 hjl]
          simp
        xcut (.run2 1#32 (clearStamps ws1) b1)
        · exact ⟨⟨hsp, by rfl, hkept, h13, h14, h15, fun h => absurd h (by decide), hbx, hal8, hroom, harea,
            hargsC, haccC, hb1ok, hwlen2, hdead2, fun kk hkk _ => hdead2.liveFrom kk hkk⟩, hfound1, hcs1⟩
        · simp only [BlkCells, WalkCells, Bool.toNat_true]
          rw [hsplit]
          rw [h14, h15] at hm
          xsep hm

/-! ## The return: the frame given back, the answer bit, the model's answer -/

omit [XHost] in
/-- `(a ↦₃₂* vs)` as owned memory of its length. ORIGIN: a byte copy of `words32_region`, not edited. -/
theorem words32_region (A : BitVec 64) (hs : List (BitVec 32)) (hb : 4 * hs.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 A hs ⊢ memRegion A (4 * hs.length) := by
  induction hs generalizing A with
  | nil =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero,
      X86WP.Heap.memRegion_zero]
    exact entails_refl _
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      X86WP.Heap.memRegion_split _ _ _ (by simp only [List.length_cons] at hb; omega)]
    refine sepConj_mono ?_ (ih _ (by simp only [List.length_cons] at hb; omega))
    have := X86WP.Heap.pointsToBytes_memRegion A
      [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]
    rw [← X86WP.Heap.pointsTo32_eq] at this
    exact this

omit [XHost] in
/-- `xorl %eax, %eax; ...; sete %al`: the answer bit in `rax`. ORIGIN: a byte copy of `setb_val`, not edited. -/
theorem setb_val (b : Bool) : ((0#64).replaceLow (BitVec.ofNat 8 b.toNat)).toNat = b.toNat := by
  cases b <;> decide

set_option maxHeartbeats 1000000 in
omit [XHost] in
/-- **The frame given back**: the guarded area up to the return cell is the area below the frame beside the
nine pieces the frame holds (the alignment word, the 1024 cells, the three counters, the padding word and the
three saved registers). -/
theorem frame_back {lo sb : BitVec 64} (hlo : lo.toNat + 4160 ≤ sb.toNat + 4152)
    (hhi : sb.toNat + 4160 ≤ 2 ^ 64) :
    memRegion lo ((sb + 4152#64).toNat - lo.toNat) =
      memRegion (sb + 4144#64) 8 ∗ memRegion (sb + 4136#64) 8 ∗ memRegion (sb + 4128#64) 8 ∗
        memRegion (sb + 4120#64) 8 ∗ memRegion (sb + 4112#64) 8 ∗ memRegion (sb + 4104#64) 8 ∗
          memRegion (sb + 4096#64) 8 ∗ memRegion sb 4096 ∗ memRegion (sb - 8#64) 8 ∗
            memRegion lo ((sb - 8#64).toNat - lo.toNat) := by
  have hs := sb.isLt
  have e4152 : (sb + 4152#64).toNat = sb.toNat + 4152 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e4144 : (sb + 4144#64).toNat = sb.toNat + 4144 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e4136 : (sb + 4136#64).toNat = sb.toNat + 4136 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e4128 : (sb + 4128#64).toNat = sb.toNat + 4128 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e4120 : (sb + 4120#64).toNat = sb.toNat + 4120 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e4112 : (sb + 4112#64).toNat = sb.toNat + 4112 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e4104 : (sb + 4104#64).toNat = sb.toNat + 4104 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e4096 : (sb + 4096#64).toNat = sb.toNat + 4096 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : (sb - 8#64).toNat = sb.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (r := sb + 4152#64) (n := 8) (by omega),
    show sb + 4152#64 - BitVec.ofNat 64 8 = sb + 4144#64 by bv_omega,
    show (sb + 4152#64).toNat - 8 - lo.toNat = (sb + 4144#64).toNat - lo.toNat by omega,
    memRegion_split_below (r := sb + 4144#64) (n := 8) (by omega),
    show sb + 4144#64 - BitVec.ofNat 64 8 = sb + 4136#64 by bv_omega,
    show (sb + 4144#64).toNat - 8 - lo.toNat = (sb + 4136#64).toNat - lo.toNat by omega,
    memRegion_split_below (r := sb + 4136#64) (n := 8) (by omega),
    show sb + 4136#64 - BitVec.ofNat 64 8 = sb + 4128#64 by bv_omega,
    show (sb + 4136#64).toNat - 8 - lo.toNat = (sb + 4128#64).toNat - lo.toNat by omega,
    memRegion_split_below (r := sb + 4128#64) (n := 8) (by omega),
    show sb + 4128#64 - BitVec.ofNat 64 8 = sb + 4120#64 by bv_omega,
    show (sb + 4128#64).toNat - 8 - lo.toNat = (sb + 4120#64).toNat - lo.toNat by omega,
    memRegion_split_below (r := sb + 4120#64) (n := 8) (by omega),
    show sb + 4120#64 - BitVec.ofNat 64 8 = sb + 4112#64 by bv_omega,
    show (sb + 4120#64).toNat - 8 - lo.toNat = (sb + 4112#64).toNat - lo.toNat by omega,
    memRegion_split_below (r := sb + 4112#64) (n := 8) (by omega),
    show sb + 4112#64 - BitVec.ofNat 64 8 = sb + 4104#64 by bv_omega,
    show (sb + 4112#64).toNat - 8 - lo.toNat = (sb + 4104#64).toNat - lo.toNat by omega,
    memRegion_split_below (r := sb + 4104#64) (n := 8) (by omega),
    show sb + 4104#64 - BitVec.ofNat 64 8 = sb + 4096#64 by bv_omega,
    show (sb + 4104#64).toNat - 8 - lo.toNat = (sb + 4096#64).toNat - lo.toNat by omega,
    memRegion_split_below (r := sb + 4096#64) (n := 4096) (by omega),
    show sb + 4096#64 - BitVec.ofNat 64 4096 = sb by bv_omega,
    show (sb + 4096#64).toNat - 4096 - lo.toNat = sb.toNat - lo.toNat by omega,
    memRegion_split_below (r := sb) (n := 8) (by omega),
    show sb - BitVec.ofNat 64 8 = sb - 8#64 by bv_omega,
    show sb.toNat - 8 - lo.toNat = (sb - 8#64).toNat - lo.toNat by omega]

/-! ## The second call and the answer: `leaf_go` in mode 1 marks, `found = c` is the answer -/

set_option maxHeartbeats 2000000 in
theorem r_run2 {k : Nat} (hk : XInfixAt code k)
    (hgo : ∀ N, (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go"))
    (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (ws : List (BitVec 64)) (b : Blk) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.run2 gen ws b) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h13, h14, h15, hbp, hbx, hal8, hroom, harea, hargs, hacc, hblk, hwlen, hdead,
    hlive⟩, hf0, hcs0⟩ := hpre
  have hargsC := hargs
  have haccC := hacc
  have hwlo := harea.2.2
  have hlole := harea.1
  obtain ⟨hwf0, hvfab, hvbase, hmwslen, hmwstamps, hwb, holim⟩ := hargs
  obtain ⟨haccB, haccLim, haccGen, haccBase, haccArea, -⟩ := hacc
  rw [← h14] at haccLim haccGen haccBase
  rw [← h15] at haccB
  obtain ⟨-, -, -, -, hbase32⟩ := live_facts2 hwf0 (Option.isSome_iff_exists.1 hvbase).choose_spec
  have hrl := t.regs.rsp.toBitVec.isLt
  have hsbn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 4152 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub8]
  simp only [WalkCells]
  rw [← h14]
  xrun hk
  refine wpS_callGo (F := FrameG ra t s.regs.rsp.toBitVec ∗ R) (by xtgt)
    (hgo (t.regs.rsi.toBitVec.toNat + 1))
    (⟨x.st, x.img, x.lim, gen, x.wbase, ws, x.lo, true, b, t.regs.rsi.toBitVec.toNat⟩ : GoArgs)
    ?hmem ?hargs ?hacc (by omega) hdf ?hstk ?hret ?hend
  case hmem =>
    simp only [GoMem, WalkCells, X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    rw [h14, h15, hsplit]
    xent
  case hargs =>
    refine ⟨Whnf.zext32 hbx hbase32, Nat.lt_succ_self _, hwf0, ?_, hblk, hwlen, hwb,
      hdead.stampsLe, hdead.deadExcept _, hdead.memoLE _ _ _ _, holim, rfl, gen_reg gen⟩
    exact Mdl.decodeE_isSome_of_live hwf0.wf hvbase
  case hacc =>
    simp only [X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    refine ⟨by xacc, by xacc, by xacc, by xacc, by xacc, by xacc, ?_⟩
    show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
    rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 4160 by
      rw [hsp]; bv_omega]
    exact harea.below (by omega)
  case hstk =>
    simp only [X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    exact ⟨by xacc, by xacc⟩
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (Or.inr ⟨?_, Whnf.end_any hm' (by xent)⟩))
    refine hg'.trans ?_ ?_ ?_
    · simp only [X86WP.Mech.callEntry, Reg64s.set64, MachineData.noMem]; exact h14
    · simp only [X86WP.Mech.callEntry, Reg64s.set64, MachineData.noMem]; exact h15
    · simp only [X86WP.Mech.callEntry, MachineData.noMem]
      exact hkept
  case hret =>
    intro s1 b2 ws2 hgp2
    obtain ⟨hok2, hgrow2, hdone2, hlen2, hst2, hde2, hml2, hka2⟩ := hgp2
    dsimp only at hok2 hgrow2 hdone2 hlen2 hst2 hde2 hml2 hka2
    simp only [GoMem, BlkCells, WalkCells]
    xrun hk
    simp only [FrameG]
    xrun hk
    xend
    have hdecF := Mdl.decodeE_isSome_of_live hwf0.wf hvfab
    have hdecB := Mdl.decodeE_isSome_of_live hwf0.wf hvbase
    have hfs2 : ∀ l ∈ b2.fs, l ∈ Lf x.st t.regs.rsi.toBitVec.toNat := by
      intro l hl
      rcases hgrow2.2.2.2 l hl with h | h
      · exact absurd h (by simp only [Blk.fs, hf0, List.take_zero, List.map_nil,
          List.not_mem_nil, not_false_eq_true])
      · exact h
    have hans := answer_iff hcs0 hok2 hdone2 hgrow2.2.1 hfs2
    obtain ⟨hF1024, hc1024, hfc1, -, -⟩ := hok2
    have hbeq : (BitVec.ofNat 64 b2.found == BitVec.ofNat 64 b2.c) =
        decide (∀ l ∈ Lf x.st t.regs.rdi.toBitVec.toNat, l ∈ Lf x.st t.regs.rsi.toBitVec.toNat) := by
      rw [show (BitVec.ofNat 64 b2.found == BitVec.ofNat 64 b2.c) = decide (b2.found = b2.c) by
        by_cases h : b2.found = b2.c
        · simp only [h, beq_self_eq_true, decide_true]
        · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
          intro hb
          exact h (by
            have hb' := congrArg BitVec.toNat hb
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hb'
            exact hb')]
      exact decide_eq_decide.mpr hans
    have hwlo' := harea.2.1
    refine Or.inl ⟨rfl, ⟨?_, ?_, ⟨rfl, rfl, rfl, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · show s.regs.rsp.toBitVec + 4160#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]; bv_omega
    · rfl
    ·
      have hm2 := SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
          (words32_region s.regs.rsp.toBitVec b2.F (by rw [hF1024]; decide)))))))) hm
      have hgp : GuardPost x t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
          ((0#64).replaceLow (BitVec.ofNat 8
            (BitVec.ofNat 64 b2.found == BitVec.ofNat 64 b2.c).toNat))
          (decide (∀ l ∈ Lf x.st t.regs.rdi.toBitVec.toNat,
            l ∈ Lf x.st t.regs.rsi.toBitVec.toNat)) gen ws2 := by
        refine ⟨leafGuardS_eq hwf0.wf hdecF hdecB, ?_, hlen2, hst2,
          fun kk hkk hne => deadExcept_liveFromNe hde2 hkk hne, Or.inr hde2⟩
        rw [hbeq, setb_val]
      refine X86WP.Heap.sysv_ret_mem (by decide) (SepProp.Satisfies.mono ?_ hm2)
      simp only [leafGuardNC, MachineData.noMem, sepExists_sepConj_left, sepExists_sepConj_right]
      refine Entails.sepExists_right
        (⟨decide (∀ l ∈ Lf x.st t.regs.rdi.toBitVec.toNat,
            l ∈ Lf x.st t.regs.rsi.toBitVec.toNat), gen, ws2⟩ :
          Bool × BitVec 32 × List (BitVec 64)) ?_
      rw [pure_sepConj_of_true hgp, hF1024]
      simp only [GuardMem, WalkCells, memRegion_zero, SepProp.emp_sepConj, SepProp.sepConj_emp]
      rw [← h14, ← h15,
        show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 4152#64 by rw [hsp]; bv_omega,
        frame_back (lo := x.lo) (sb := s.regs.rsp.toBitVec) (by omega) (by omega)]
      xent

end ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
