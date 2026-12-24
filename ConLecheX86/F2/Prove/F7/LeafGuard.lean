import ConLecheX86.F2.Prove.F7.LeafGuardCuts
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

/-! ## The call rule of `leafGoC` -/

omit [XHost] in
/-- The generation as `movl 532(%r14), %r11d` leaves it in the register. -/
theorem gen_reg (gen : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 gen) = gen := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := gen.isLt
  lia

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
      MemoLE y.st y.A y.m y.b y.gen y.mws y.e ∧ y.lo.toNat + 32 ≤ y.lim.toNat ∧
      s.regs.r10.toBitVec = y.wbase ∧ BitVec.setWidth 32 s.regs.r11.toBitVec = y.gen ∧ y.m = false)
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
  refine X86WP.Mech.wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by lia) (by lia) ?_ hal hdf ?_ ?_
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

theorem wpS_callMark {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {N : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (leafMarkC N).Meets 0 f) (y : GoArgs)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (GoMem y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec
        (s.regs.rsp.toBitVec - 8#64) y.mws y.b ∗ F))
    (hargs : s.regs.rdi.toBitVec.toNat = y.e ∧ y.e < N ∧ StoreImgOK2 y.st y.img ∧
      (y.st.decodeE y.e).isSome ∧ BlkOK y.m y.b ∧ y.mws.length = aWords ∧
      y.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe y.gen y.mws ∧ DeadExcept leafKind y.gen y.mws ∧
      MemoLE y.st y.A y.m y.b y.gen y.mws y.e ∧ y.lo.toNat + 32 ≤ y.lim.toNat ∧
      s.regs.r10.toBitVec = y.wbase ∧ BitVec.setWidth 32 s.regs.r11.toBitVec = y.gen ∧ y.m = true ∧
      s.regs.r8.toBitVec.toNat = y.b.c ∧ 0 < y.b.c)
    (hacc : RdOK s.regs.r15.toBitVec (4 * y.img.us.length) ∧ RdOK (s.regs.r14.toBitVec + 56#64) 8 ∧
      RdOK (s.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (s.regs.r14.toBitVec + 928#64) 8 ∧
      WrOK y.wbase (8 * aWords) ∧ WrOK s.regs.rbp.toBitVec 4120 ∧
      StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8#64))
    (hret : ∀ (s' : MachineData) (b' : Blk) (ws' : List (BitVec 64)), GoPost y b' ws' → s'.regs.r8.toBitVec.toNat = b'.c →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (GoMem y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec
          (s.regs.rsp.toBitVec - 8#64) ws' b' ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      GiveUpAt (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine X86WP.Mech.wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by lia) (by lia) ?_ hal hdf ?_ ?_
    ?_ ?_ hstk
  · simp only [leafMarkC, leafGoC, callEntry, Reg64s.get64, Reg64s.set64]
    exact hmem
  · simp only [leafMarkC, leafGoC, callEntry, Reg64s.get64, Reg64s.set64]
    exact hargs
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [leafMarkC, leafGoC, callEntry, Reg64s.get64, Reg64s.set64, sepExists_sepConj_left,
      sepExists_sepConj_right] at hh1
    obtain ⟨r, hh1⟩ := hh1
    simp only [sepConj_assoc] at hh1
    rw [sepConj_left_comm, pure_sepConj] at hh1
    exact hret s' r.1 r.2 hh1.1.1 hh1.1.2 mm ⟨hh, hh1.2, hh2⟩
  · intro ra' a' s' hg' hm'
    exact hend ra' a' s' hg' hm'
  · simp only [leafMarkC, leafGoC, callEntry, Reg64s.get64, Reg64s.set64]
    exact hacc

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
      show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      X86WP.Heap.memRegion_split _ _ _ (by simp only [List.length_cons] at hb; lia)]
    refine sepConj_mono ?_ (ih _ (by simp only [List.length_cons] at hb; lia))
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
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e4144 : (sb + 4144#64).toNat = sb.toNat + 4144 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e4136 : (sb + 4136#64).toNat = sb.toNat + 4136 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e4128 : (sb + 4128#64).toNat = sb.toNat + 4128 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e4120 : (sb + 4120#64).toNat = sb.toNat + 4120 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e4112 : (sb + 4112#64).toNat = sb.toNat + 4112 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e4104 : (sb + 4104#64).toNat = sb.toNat + 4104 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e4096 : (sb + 4096#64).toNat = sb.toNat + 4096 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e8 : (sb - 8#64).toNat = sb.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (r := sb + 4152#64) (n := 8) (by lia),
    show sb + 4152#64 - BitVec.ofNat 64 8 = sb + 4144#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (sb + 4152#64).toNat - 8 - lo.toNat = (sb + 4144#64).toNat - lo.toNat by lia,
    memRegion_split_below (r := sb + 4144#64) (n := 8) (by lia),
    show sb + 4144#64 - BitVec.ofNat 64 8 = sb + 4136#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (sb + 4144#64).toNat - 8 - lo.toNat = (sb + 4136#64).toNat - lo.toNat by lia,
    memRegion_split_below (r := sb + 4136#64) (n := 8) (by lia),
    show sb + 4136#64 - BitVec.ofNat 64 8 = sb + 4128#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (sb + 4136#64).toNat - 8 - lo.toNat = (sb + 4128#64).toNat - lo.toNat by lia,
    memRegion_split_below (r := sb + 4128#64) (n := 8) (by lia),
    show sb + 4128#64 - BitVec.ofNat 64 8 = sb + 4120#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (sb + 4128#64).toNat - 8 - lo.toNat = (sb + 4120#64).toNat - lo.toNat by lia,
    memRegion_split_below (r := sb + 4120#64) (n := 8) (by lia),
    show sb + 4120#64 - BitVec.ofNat 64 8 = sb + 4112#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (sb + 4120#64).toNat - 8 - lo.toNat = (sb + 4112#64).toNat - lo.toNat by lia,
    memRegion_split_below (r := sb + 4112#64) (n := 8) (by lia),
    show sb + 4112#64 - BitVec.ofNat 64 8 = sb + 4104#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (sb + 4112#64).toNat - 8 - lo.toNat = (sb + 4104#64).toNat - lo.toNat by lia,
    memRegion_split_below (r := sb + 4104#64) (n := 8) (by lia),
    show sb + 4104#64 - BitVec.ofNat 64 8 = sb + 4096#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (sb + 4104#64).toNat - 8 - lo.toNat = (sb + 4096#64).toNat - lo.toNat by lia,
    memRegion_split_below (r := sb + 4096#64) (n := 4096) (by lia),
    show sb + 4096#64 - BitVec.ofNat 64 4096 = sb by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (sb + 4096#64).toNat - 4096 - lo.toNat = sb.toNat - lo.toNat by lia,
    memRegion_split_below (r := sb) (n := 8) (by lia),
    show sb - BitVec.ofNat 64 8 = sb - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show sb.toNat - 8 - lo.toNat = (sb - 8#64).toNat - lo.toNat by lia]

/-! ## The first call: `leaf_go` collects what is not known to be `base`'s -/

set_option maxHeartbeats 2000000 in
theorem r_walk1 {k : Nat} (hk : XInfixAt code k)
    (hgo : ∀ N, (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32)) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.walk1 gen ws F) := by
  xenter hk
  obtain ⟨hcom, hbp, hF, ⟨hwlen, hstw, hdew⟩, hmarks, hr10, hr11⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩ := id hcom
  have hrl := t.regs.rsp.toBitVec.isLt
  have hsbn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 4152 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub8]
  have hcom0 := hcom
  have hwlo := harea.2.2
  have hlole := harea.1
  obtain ⟨hwf0, hvfab, hvbase, hmwslen, hmwstamps, hwb, holim⟩ := id hargs
  obtain ⟨haccB, haccLim, haccGen, haccBase, haccArea, -⟩ := id hacc
  rw [← h14] at haccLim haccGen haccBase
  rw [← h15] at haccB
  obtain ⟨-, -, -, -, hfab32⟩ := live_facts2 hwf0 (Option.isSome_iff_exists.1 hvfab).choose_spec
  have hdecF := Mdl.decodeE_isSome_of_live hwf0.wf hvfab
  have hdecB := Mdl.decodeE_isSome_of_live hwf0.wf hvbase
  simp only [GMem, WalkCells]
  rw [← h14]
  xrun hk
  refine wpS_callGo (F := FrameG ra t s.regs.rsp.toBitVec ∗ R) (by xtgt)
    (hgo (t.regs.rdi.toBitVec.toNat + 1))
    (⟨x.st, x.img, x.lim, gen, x.wbase, ws, x.lo, Lf x.st t.regs.rsi.toBitVec.toNat, false, ⟨F, 0⟩, t.regs.rdi.toBitVec.toNat⟩ : GoArgs)
    ?hmem ?hargs ?hacc (by lia) hdf ?hstk ?hret ?hend
  case hmem =>
    simp only [GoMem, WalkCells, X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    rw [h14, h15, hsplit]
    xent
  case hargs =>
    refine ⟨Whnf.zext32 hbp hfab32, Nat.lt_succ_self _, hwf0, hdecF, ⟨hF, Nat.zero_le _, by simp [Blk.cs]⟩, hwlen, hwb,
      hstw, hdew, hmarks.memoLE _ _, holim, hr10, hr11, rfl⟩
  case hacc =>
    simp only [X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    refine ⟨by xacc, by xacc, by xacc, by xacc, by xacc, by xacc, ?_⟩
    show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
    rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 4160 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact harea.below (by lia)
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
    obtain ⟨hF1, hc1, hnd1⟩ := id hok1
    have hcs1 : ∀ l ∈ b1.cs, l ∈ Lf x.st t.regs.rdi.toBitVec.toNat := by
      intro l hl
      rcases hgrow1.2 l hl with h | h
      · exact absurd h (by simp [Blk.cs])
      · exact h
    simp only [GoMem, BlkCells, WalkCells]
    xrun hk
    ·
      rename_i hz
      have h0 : b1.c = 0 := by
        have h := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at h
        simpa using h
      have hall := answer_none hdone1 (fun _ h => h) h0
      xcut (.out gen ws1 b1.F true)
      · refine ⟨⟨hsp, by rfl, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩, hF1, ⟨hlen1, hst1, hde1⟩, by rfl, ?_⟩
        rw [leafGuardS_eq hwf0.wf hdecF hdecB, decide_eq_true hall]
      · simp only [GMem, BlkCells, WalkCells]
        rw [hsplit, blk_free]
        rw [h14, h15] at hm
        xsep hm
    ·
      rename_i hz _
      have hpos : 0 < b1.c := by
        rcases Nat.eq_zero_or_pos b1.c with h | h
        · exact absurd hz (by rw [h]; decide)
        · exact h
      have hnc : gen.toNat + 1 < 2 ^ 32 := by
        have := (by assumption : decide (4294967296 ≤ 1 + gen.toNat) = false)
        simp only [decide_eq_false_iff_not, Nat.not_le] at this
        lia
      have hgen1 : (gen + 1#32).toNat = gen.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have hdead1 : AllDead (gen + 1#32) ws1 := by
        intro j hj
        rw [hgen1]
        have := hst1 j hj
        lia
      xcut (.run2 (gen + 1#32) ws1 b1)
      · exact ⟨⟨hsp, by rfl, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩, hok1, hlen1, hdead1, hpos, hcs1, hdone1⟩
      · simp only [GMem, BlkCells, WalkCells]
        rw [hsplit]
        rw [h14, h15] at hm
        xsep hm
    ·
      rename_i hz _
      have hpos : 0 < b1.c := by
        rcases Nat.eq_zero_or_pos b1.c with h | h
        · exact absurd hz (by rw [h]; decide)
        · exact h
      refine X86WP.Mech.wpS_callR' (D := 8) (F := ?F)
        (x := (⟨ws1, x.wbase, gen + 1#32⟩ : ConLecheX86.Prove.Walk.Wrap.WrapArgs))
        (by xtgt) hw (by lia) (by lia) ?hmem (by lia) (by rfl) ⟨hlen1, hwb⟩ ?hret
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
            lia
          rw [wGen_clearStamps ws1 hjl]
          simp
        xcut (.run2 1#32 (clearStamps ws1) b1)
        · exact ⟨⟨hsp, by rfl, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩, hok1, hwlen2, hdead2, hpos, hcs1, hdone1⟩
        · simp only [GMem, BlkCells, WalkCells]
          rw [hsplit]
          rw [h14, h15] at hm
          xsep hm

/-! ## The second call: `leaf_mark` crosses off what `base` has -/

set_option maxHeartbeats 2000000 in
theorem r_run2 {k : Nat} (hk : XInfixAt code k)
    (hmk : ∀ N, (leafMarkC N).Meets 0 (Kraken.Labels.label! "leaf_mark"))
    (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (ws : List (BitVec 64)) (b : Blk) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.run2 gen ws b) := by
  xenter hk
  obtain ⟨hcom, hblk, hwlen, hdead, hpos, hcs0, hdn0⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩ := id hcom
  have hrl := t.regs.rsp.toBitVec.isLt
  have hsbn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 4152 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub8]
  have hcom0 := hcom
  have hwlo := harea.2.2
  have hlole := harea.1
  obtain ⟨hwf0, hvfab, hvbase, hmwslen, hmwstamps, hwb, holim⟩ := id hargs
  obtain ⟨haccB, haccLim, haccGen, haccBase, haccArea, -⟩ := id hacc
  rw [← h14] at haccLim haccGen haccBase
  rw [← h15] at haccB
  obtain ⟨-, -, -, -, hbase32⟩ := live_facts2 hwf0 (Option.isSome_iff_exists.1 hvbase).choose_spec
  have hdecF := Mdl.decodeE_isSome_of_live hwf0.wf hvfab
  have hdecB := Mdl.decodeE_isSome_of_live hwf0.wf hvbase
  have hc1024 := hblk.2.1
  simp only [GMem, WalkCells, BlkCells]
  rw [← h14]
  xrun hk
  refine wpS_callMark (F := FrameG ra t s.regs.rsp.toBitVec ∗ R) (by xtgt)
    (hmk (t.regs.rsi.toBitVec.toNat + 1))
    (⟨x.st, x.img, x.lim, gen, x.wbase, ws, x.lo, [], true, b, t.regs.rsi.toBitVec.toNat⟩ : GoArgs)
    ?hmem ?hargs ?hacc (by lia) hdf ?hstk ?hret ?hend
  case hmem =>
    simp only [GoMem, WalkCells, BlkCells, X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    rw [h14, h15, hsplit, blk_free]
    xent
  case hargs =>
    refine ⟨Whnf.zext32 hbx hbase32, Nat.lt_succ_self _, hwf0, hdecB, hblk, hwlen, hwb,
      hdead.stampsLe, hdead.deadExcept _, hdead.memoLE _ _ _ _ _, holim, rfl, gen_reg gen, rfl, ?_, hpos⟩
    show (BitVec.ofNat 64 b.c).toNat = b.c
    rw [BitVec.toNat_ofNat]; lia
  case hacc =>
    simp only [X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    refine ⟨by xacc, by xacc, by xacc, by xacc, by xacc, by xacc, ?_⟩
    show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
    rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 4160 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact harea.below (by lia)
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
    intro s1 b2 ws2 hgp2 hr8
    obtain ⟨hok2, hgrow2, hdone2, hlen2, hst2, hde2, hml2, hka2⟩ := hgp2
    dsimp only at hok2 hgrow2 hdone2 hlen2 hst2 hde2 hml2 hka2
    simp only [GoMem, BlkCells, WalkCells]
    xrun hk
    have hans := answer_iff hcs0 hdn0 (fun _ h => h) hok2 hdone2 hgrow2
    have hbeq : (s1.regs.r8.toBitVec == 0#64) =
        decide (∀ l ∈ Lf x.st t.regs.rdi.toBitVec.toNat, l ∈ Lf x.st t.regs.rsi.toBitVec.toNat) := by
      rw [← decide_eq_decide.mpr hans]
      by_cases h : s1.regs.r8.toBitVec = 0#64
      · rw [beq_iff_eq.mpr h]
        exact (decide_eq_true (by rw [← hr8, h]; rfl)).symm
      · rw [beq_eq_false_iff_ne.mpr h]
        exact (decide_eq_false (fun h0 => h (BitVec.eq_of_toNat_eq (hr8.trans (h0.trans rfl))))).symm
    xcut (.out gen ws2 b2.F (decide (∀ l ∈ Lf x.st t.regs.rdi.toBitVec.toNat, l ∈ Lf x.st t.regs.rsi.toBitVec.toNat)))
    · refine ⟨⟨hsp, by rfl, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩, hok2.1, ⟨hlen2, hst2, hde2⟩, ?_,
        leafGuardS_eq hwf0.wf hdecF hdecB⟩
      rw [← hbeq]
      exact setb_val _
    · simp only [GMem, BlkCells, WalkCells]
      rw [hsplit]
      rw [h14, h15] at hm
      xsep hm

/-! ## The epilogue -/

set_option maxHeartbeats 2000000 in
theorem r_out {k : Nat} (hk : XInfixAt code k) (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32)) (v : Bool) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.out gen ws F v) := by
  xenter hk
  obtain ⟨hcom, hF, ⟨hwlen, hstw, hdew⟩, hrax, hans⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩ := id hcom
  have hrl := t.regs.rsp.toBitVec.isLt
  have hsbn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 4152 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hwlo := harea.2.2
  have hlole := harea.1
  have hwlo' := harea.2.1
  simp only [GMem, BlkCells, WalkCells, FrameG]
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨?_, ?_, ⟨rfl, rfl, rfl, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
  · show s.regs.rsp.toBitVec + 4160#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact hdf
  ·
    refine X86WP.Heap.sysv_ret_mem (by decide) (SepProp.Satisfies.mono ?_ hm)
    simp only [leafGuardNC, MachineData.noMem, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Entails.sepExists_right (⟨v, gen, ws⟩ : Bool × BitVec 32 × List (BitVec 64)) ?_
    have hgp : GuardPost x t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat s.regs.rax.toBitVec v gen ws :=
      ⟨hans, hrax, hwlen, hstw, fun kk hkk hne => deadExcept_liveFromNe hdew hkk hne, Or.inr hdew⟩
    rw [pure_sepConj_of_true hgp]
    simp only [GuardMem, WalkCells, memRegion_zero, SepProp.emp_sepConj, SepProp.sepConj_emp]
    rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 4152#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      frame_back (lo := x.lo) (sb := s.regs.rsp.toBitVec) (by lia) (by lia)]
    refine Entails.trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (sepConj_mono_left (words32_region s.regs.rsp.toBitVec F (by rw [hF]; decide)))))))) ?_
    rw [hF, blk_free, show memRegion (s.regs.rsp.toBitVec + 4104#64) 16 =
      memRegion (s.regs.rsp.toBitVec + 4104#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 4112#64) 8 by
        rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide),
          show s.regs.rsp.toBitVec + 4104#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec + 4112#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)],
      show 4 * 1024 = 4096 from rfl, show memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) =
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) by
          rw [memRegion_split_below (n := 8) (by lia)]
          congr 2
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia]
    xent

end ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
