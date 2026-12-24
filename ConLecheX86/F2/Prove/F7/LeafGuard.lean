import ConLecheX86.F2.Prove.F7.LeafGuardCuts
import ConLecheX86.F2.Prove.F7.LeafGuardPut
import ConLecheX86.F2.Prove.F7.LeafGuardBC
import ConLecheX86.F2.Prove.F7.LeafGo
import ConLecheX86.F2.Prove.Walk.CallHeW
import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.F2.Prove.Walk.JmpTail
import ConLecheX86.F2.Prove.Walk.WkMarkDown
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.Hand.Memo.WkLookBase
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
open ConLecheX86.F2.Prove.F11 (KWalkCells KDoorAfter)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc NumGeom numW)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Memo Says SeenLE has_of bwClearC raise_lt raise_ge)

variable [XHost]

omit [XHost] in
/-- The stack area split below the top `n` bytes, top-relative. -/
theorem area_split {lo r : BitVec 64} (n : Nat) (h : lo.toNat + n ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 n) n ∗ memRegion lo ((r - BitVec.ofNat 64 n).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := n) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := r.isLt
  lia

omit [XHost] in
theorem numW_next (N : Nat) : numW N + 65536#32 = numW (N + 1) := by
  unfold numW
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem fresh_next {c : NumSt} (h : NumOK c) (hN : c.num + 1 < 2 ^ 16) : Fresh { c with num := c.num + 1 } := fun _ =>
  Memo.start h hN fun k r hk => Says.oldP (Nat.le_add_left _ _) hN (Nat.lt_succ_self _) k r hk

omit [XHost] in
theorem fresh_cleared {c : NumSt} (h : NumOK c) (ht : c.wk.turn.toNat + 1 < 2 ^ 32) : Fresh c.cleared := fun _ =>
  Memo.cleared h.wk ht fun k r hk => Says.oldP (Nat.le_refl _) (by decide) (by decide) k r hk

omit [XHost] in
theorem Marks.seen {c : NumSt} {st : Store} {base : Handle} (h : Marks st base c) (b : Blk) (e : Nat) : SeenLE (DoneAt st (Lf st base) false b) c.num c e :=
  fun _ _ hh he _ l hl => Or.inr (Says.get (has_of h.first h.second hh) he (by decide) l hl)

omit [XHost] in
theorem Fresh.seen {c : NumSt} (h : Fresh c) (D : Nat → Prop) (e : Nat) : SeenLE D c.num c e :=
  fun _ _ hh he _ => Says.get (has_of (h fun n _ _ => D n).first (h fun n _ _ => D n).second hh) he (by decide)

section
variable {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {kl : Nat}
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW wpS_callDoor leafCode)

theorem wpS_doorLeaf (hleaf : XInfixAt leafCode kl) (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    {c : Contract GoArgs} {X : GoArgs → SepProp → Int64 → MachineData → MachineState → Prop} (hc : MeetsW c X 0 f) (y : GoArgs) (Q0 : SepProp)
    (hX : ∀ (R : SepProp) (ra : Int64) (u : MachineData) (st : MachineState), u.regs.r14 = s.regs.r14 → X y R ra u st → LeafWay y (Q0 ∗ R) ra u st)
    (hcell : WrOK (s.regs.r14.toBitVec + 3920#64) 8)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (c.pre y (callEntry s 0).noMem ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F)))
    (hargs : c.args y (callEntry s 0).noMem) (hacc : c.acc y (callEntry s 0).noMem) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8#64))
    (hret : ∀ s' : MachineData, wpS rest Q E (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (c.post y (callEntry s 0).noMem (afterCall s s').noMem ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F)))))
    (hback : ∀ (s' : MachineData) (b' : Blk) (c' : NumSt), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → LeafLeft y (b', c') →
      wpS rest Q E s' (Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (GoMem y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec (s.regs.rsp.toBitVec - 8#64) c' b' ∗ (Q0 ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ F))))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends y (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_callDoor (D := 8) (d := 0) (x := y) (F := F) (kl := kl)
    (W := (∃∗ r : Blk × NumSt, ⌜LeafLeft y r⌝ ∗ GoMem y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec (s.regs.rsp.toBitVec - 8#64) r.2 r.1) ∗ Q0) htgt
    (hc.know fun _ u => u.regs.r14 = s.regs.r14 ∧ u.regs.r15 = s.regs.r15 ∧ u.regs.rbp = s.regs.rbp) (Nat.le_refl _) (by decide) hleaf ?_ hcell hmem hal hdf ⟨hargs, rfl, rfl, rfl⟩ (fun s' _ => hret s') ?_
    (fun ra a' s' h hm => hend ra a' s' h ?_) hacc hstk
  · rintro R ra u st hu ⟨h, k14, k15, kbp⟩
    change u.regs.r14 = s.regs.r14 at k14
    change u.regs.r15 = s.regs.r15 at k15
    change u.regs.rbp = s.regs.rbp at kbp
    have hsp : u.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by
      obtain ⟨m, ra', rfl⟩ := hu
      exact X86WP.Mech.callEntry_rsp _ _
    obtain ⟨h1, h2, h3, h4, -, hm⟩ := hX R ra u st k14 h
    refine ⟨h1, h2, h3, h4, Satisfies.mono (Entails.of_eq ?_) hm⟩
    unfold LeftMem
    rw [k14, k15, kbp, hsp, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc]
  · intro s' h1 h2 h3 h4 m hm
    obtain ⟨h, ⟨g1, g2, hd, rfl, ha, g3, g4, hd', rfl, ⟨g5, g6, hd2, rfl, ⟨r, hp⟩, hq⟩, hf⟩, hk⟩ := hm
    dsimp only at hp
    rw [pure_sepConj] at hp
    refine hback s' r.1 r.2 h1 h2 h3 h4 hp.1 m ?_
    have h0 : m ⊨ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((GoMem y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec (s.regs.rsp.toBitVec - 8#64) r.2 r.1 ∗ Q0) ∗
        (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ F)) := ⟨_, ⟨g1, _, hd, rfl, ha, _, g4, hd', rfl, ⟨g5, g6, hd2, rfl, hp.2, hq⟩, hf⟩, hk⟩
    rw [sepConj_assoc] at h0
    exact h0
  · rw [← sepConj_assoc] at hm
    exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem wpS_doorGo (hleaf : XInfixAt leafCode kl) {N : Nat} (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : MeetsW (leafGoC N) GoWay 0 f) (y : GoArgs)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (GoMemQ y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec (s.regs.rsp.toBitVec - 8#64) y.c y.b ∗
      (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F)))
    (hargs : s.regs.rdi.toBitVec.toNat = y.e ∧ y.e < N ∧ GoPre y ∧ Queued y ∧ y.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 8#64).toNat ∧ y.m = false)
    (hacc : RdOK s.regs.r15.toBitVec (4 * y.img.us.length) ∧ WrOK s.regs.r14.toBitVec 4096 ∧ NumAcc s.regs.r14.toBitVec ∧
      WrOK s.regs.rbp.toBitVec 4120 ∧ WrOK y.wb (8 * aWords) ∧ StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hcell : WrOK (s.regs.r14.toBitVec + 3920#64) 8) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8#64))
    (hret : ∀ (s' : MachineData) (b' : Blk) (c' : NumSt), GoPost y b' c' → wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (GoMemQ y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec (s.regs.rsp.toBitVec - 8#64) c' b' ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F)))))
    (hback : ∀ (s' : MachineData) (b' : Blk) (c' : NumSt), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → LeafLeft y (b', c') →
      wpS rest Q E s' (Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (GoMem y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec (s.regs.rsp.toBitVec - 8#64) c' b' ∗
        (QArea s.regs.r14.toBitVec y.wb y.ws ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ F))))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_doorLeaf hleaf htgt hc y (QArea s.regs.r14.toBitVec y.wb y.ws) (fun R ra u st h14 h => ?_) hcell hmem hargs hacc hal hdf hstk (fun s' mm hmm => ?_) hback hend
  · have h' : LeafWay y (QArea u.regs.r14.toBitVec y.wb y.ws ∗ R) ra u st := h
    rwa [h14] at h'
  · obtain ⟨h, ⟨g1, g2, hd, rfl, ha, g3, g4, hd', rfl, ⟨r, hp⟩, hf⟩, hk⟩ := hmm
    dsimp only at hp
    rw [pure_sepConj] at hp
    exact hret s' r.1 r.2 hp.1 mm ⟨_, ⟨g1, _, hd, rfl, ha, _, g4, hd', rfl, hp.2, hf⟩, hk⟩

theorem wpS_doorMark (hleaf : XInfixAt leafCode kl) {N : Nat} (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : MeetsW (leafMarkC N) LeafWay 0 f) (y : GoArgs)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (GoMem y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec (s.regs.rsp.toBitVec - 8#64) y.c y.b ∗
      (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F)))
    (hargs : s.regs.rdi.toBitVec.toNat = y.e ∧ y.e < N ∧ GoPre y ∧ y.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 8#64).toNat ∧ y.m = true ∧ s.regs.r8.toBitVec.toNat = y.b.c ∧ 0 < y.b.c)
    (hacc : RdOK s.regs.r15.toBitVec (4 * y.img.us.length) ∧ WrOK s.regs.r14.toBitVec 4096 ∧ NumAcc s.regs.r14.toBitVec ∧
      WrOK s.regs.rbp.toBitVec 4120 ∧ StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hcell : WrOK (s.regs.r14.toBitVec + 3920#64) 8) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8#64))
    (hret : ∀ (s' : MachineData) (b' : Blk) (c' : NumSt), GoPost y b' c' → s'.regs.r8.toBitVec.toNat = b'.c → wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (GoMem y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec (s.regs.rsp.toBitVec - 8#64) c' b' ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F)))))
    (hback : ∀ (s' : MachineData) (b' : Blk) (c' : NumSt), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → LeafLeft y (b', c') →
      wpS rest Q E s' (Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (GoMem y s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbp.toBitVec (s.regs.rsp.toBitVec - 8#64) c' b' ∗
        (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ F)))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_doorLeaf hleaf htgt hc y emp (fun R ra u st _ h => by rw [emp_sepConj]; exact h) hcell hmem hargs hacc hal hdf hstk (fun s' mm hmm => ?_)
    (fun s' b' c' e1 e2 e3 e4 hl => by rw [emp_sepConj]; exact hback s' b' c' e1 e2 e3 e4 hl) hend
  obtain ⟨h, ⟨g1, g2, hd, rfl, ha, g3, g4, hd', rfl, ⟨r, hp⟩, hf⟩, hk⟩ := hmm
  dsimp only at hp
  rw [pure_sepConj] at hp
  exact hret s' r.1 r.2 hp.1.1 hp.1.2 mm ⟨_, ⟨g1, _, hd, rfl, ha, _, g4, hd', rfl, hp.2, hf⟩, hk⟩

end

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

omit [XHost] in
theorem gmem_give {x : GuardArgs} {R : SepProp} {ra : Int64} {t : MachineData} {c : NumSt} {ws : List (BitVec 64)} {F : List (BitVec 32)} {sb : BitVec 64} (hF : F.length = 1024)
    (ht : t.regs.rsp.toBitVec = sb + 4152#64) (hlo : x.lo.toNat + 4160 ≤ sb.toNat + 4152) (hhi : sb.toNat + 4160 ≤ 2 ^ 64) :
    GMem x R ra t true c ws ⟨F, 0⟩ sb ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GuardMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec c x.gen ws ∗ R) := by
  have e1 : memRegion (sb + 4104#64) 8 = memRegion (sb + 4104#64) 4 ∗ memRegion (sb + 4108#64) 4 := by
    rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split _ 4 4 (by decide), show sb + 4104#64 + BitVec.ofNat 64 4 = sb + 4108#64 by bv_omega]
  have e2 : memRegion (sb + 4112#64) 8 = memRegion (sb + 4112#64) 4 ∗ memRegion (sb + 4116#64) 4 := by
    rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split _ 4 4 (by decide), show sb + 4112#64 + BitVec.ofNat 64 4 = sb + 4116#64 by bv_omega]
  have e3 : memRegion x.lo (sb.toNat - x.lo.toNat) = memRegion (sb - 8#64) 8 ∗ memRegion x.lo ((sb - 8#64).toNat - x.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia)]
    congr 2
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  unfold GMem GuardMem FrameG BlkCore
  rw [ht, frame_back hlo hhi, e1, e2, e3]
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
    (words32_region sb F (by rw [hF]; decide)))))))))) ?_
  rw [hF, show 4 * 1024 = 4096 from rfl]
  xent

/-! ## The first call: `leaf_go` collects what is not known to be `base`'s -/

set_option maxHeartbeats 2000000 in
theorem r_walk1 {k : Nat} (hk : XInfixAt code k)
    {kl : Nat} (hleaf : XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode kl) (hgo : ∀ N, GoMet N)
    (hbw : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.walk1 c ws F) := by
  xenter hk
  obtain ⟨hcom, hbp, hF, hdoor, hmarks, hkq, hr10, n, hn, hdx, hq⟩ := hpre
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
  obtain ⟨hwf0, hvfab, hvbase, -, holim, hml, hwb, hstamp⟩ := id hargs
  obtain ⟨haccB, haccS, haccN, -⟩ := id hacc
  rw [← h14] at haccS haccN
  rw [← h15] at haccB
  obtain ⟨-, -, -, -, hfab32⟩ := live_facts2 hwf0 (Option.isSome_iff_exists.1 hvfab).choose_spec
  have hdecF := Mdl.decodeE_isSome_of_live hwf0.wf hvfab
  have hdecB := Mdl.decodeE_isSome_of_live hwf0.wf hvbase
  have hwa : WrOK x.wbase (8 * aWords) := hacc.2.2.2.1
  have hwl : ws.length = aWords := hkq.len.trans hml
  have hsh : s.regs.rdx.toBitVec <<< 4 = BitVec.ofNat 64 (16 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hdx, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; lia
  have hqw : WrOK (x.wbase + BitVec.ofNat 64 (16 * n) + 12582912#64) 8 := q_ok hwa (by lia)
  have hqe : Queue (qPut ws n 0#64) (Known x.st (Lf x.st t.regs.rsi.toBitVec.toNat)) := (hq.close hwl hn).mono fun _ h => h.1.2
  have hkq' : QKept x.mws (qPut ws n 0#64) := hkq.trans (QKept.put ws (by lia) _)
  have hwl' : (qPut ws n 0#64).length = aWords := (length_qPut _ _ _).trans hwl
  have hw3920 : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := haccS.sub 3920 8 (by decide)
  have hr3920 : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr hw3920
  have hnz : s.regs.rsp.toBitVec - 8#64 ≠ 0#64 := by
    intro h; have h1 := congrArg BitVec.toNat h
    rw [hsub8] at h1; simp only [BitVec.toNat_ofNat] at h1; lia
  simp only [GMem, KWalkCells, QArea, Aside]
  rw [← h14]
  xstep 2
  rw [hsh]
  refine X86WP.wpS_mov X86WP.OpRdM.imm (X86WP.WrM.mem ConLecheX86.F2.Prove.Walk.Wn.Look.addr_one (by
      show MemWr _ (s.regs.r10.toBitVec + BitVec.ofNat 64 (16 * n) + 12582912#64) _ _ _
      rw [hr10]; exact qwr (by xent) hwl (by lia : n < 17) 0#64)
    (by show WrOK (s.regs.r10.toBitVec + BitVec.ofNat 64 (16 * n) + 12582912#64) 8; rw [hr10]; exact hqw)) ?_
  xnorm
  xrun hk
  refine wpS_doorGo hleaf (F := FrameG ra t s.regs.rsp.toBitVec ∗ (((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ R)) (by xtgt)
    (hgo (t.regs.rdi.toBitVec.toNat + 1))
    (⟨x.st, x.img, x.lim, c, x.lo, Lf x.st t.regs.rsi.toBitVec.toNat, false, ⟨F, 0⟩, t.regs.rdi.toBitVec.toNat, x.wbase, qPut ws n 0#64⟩ : GoArgs)
    ?hmem ?hargs ?hacc ?hcell (by lia) hdf ?hstk ?hret ?hback ?hend
  case hmem =>
    simp only [GoMemQ, GoMem, KWalkCells, QArea, X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    rw [h14, h15, hsplit]
    xent
  case hargs =>
    refine ⟨Whnf.zext32 hbp hfab32, Nat.lt_succ_self _, ⟨hwf0, hdecF, ⟨hF, Nat.zero_le _, by simp [Blk.cs]⟩, hmarks.ok, hmarks.pos, hmarks.seen _ _,
      (by show x.lo.toNat + 48 ≤ x.lim.toNat; lia)⟩, ⟨hwl', hwb, hqe⟩, (by show x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia), rfl⟩
  case hacc =>
    simp only [X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    refine ⟨by xacc, haccS, haccN, by xacc, hwa, ?_⟩
    show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
    rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 4160 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact harea.below (by lia)
  case hcell => exact hw3920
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
    intro s1 b1 c1 hgp1
    obtain ⟨hok1, hgrow1, hdone1, hnok1, hsame1, -, -⟩ := hgp1
    dsimp only at hok1 hgrow1 hdone1 hnok1 hsame1
    have hng : NumGeom s.regs.r14.toBitVec := haccN.2.1
    have hwT := haccN.1
    have h3640 : WrOK (s.regs.r14.toBitVec + 3640#64) 4 := haccS.sub 3640 4 (by decide)
    obtain ⟨hF1, hc1, hnd1⟩ := id hok1
    have hcs1 : ∀ l ∈ b1.cs, l ∈ Lf x.st t.regs.rdi.toBitVec.toNat := by
      intro l hl
      rcases hgrow1.2 l hl with h | h
      · exact absurd h (by simp [Blk.cs])
      · exact h
    simp only [GoMemQ, GoMem, BlkCore, KWalkCells, NumCells, QArea]
    xstep 2
    ·
      exact absurd (by assumption) hnz
    xrun hk
    ·
      rename_i hz
      have h0 : b1.c = 0 := by
        have h := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at h
        simpa using h
      have hall := answer_none hdone1 (fun _ h => h) h0
      xcut (.out c1 (qPut ws n 0#64) b1.F true)
      · refine ⟨⟨hsp, by rfl, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩, hF1, hnok1, hkq', by rfl, ?_⟩
        rw [leafGuardS_eq hwf0.wf hdecF hdecB, decide_eq_true hall]
      · simp only [GMem, BlkCore, KWalkCells, NumCells, QArea, Aside]
        rw [hsplit]
        rw [h14, h15] at hm
        xsep hm
    ·
      rename_i hz hc
      have hpos : 0 < b1.c := by
        rcases Nat.eq_zero_or_pos b1.c with h | h
        · exact absurd hz (by rw [h]; decide)
        · exact h
      have hN := raise_lt hnok1.num hc
      xcut (.run2 { c1 with num := c1.num + 1 } (qPut ws n 0#64) b1)
      · exact ⟨⟨hsp, by rfl, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩, hok1, hnok1.next hN, fresh_next hnok1 hN, hkq', hpos, hcs1, hdone1⟩
      · simp only [GMem, BlkCore, KWalkCells, NumCells, QArea, Aside]
        rw [hsplit, ← numW_next]
        rw [h14, h15] at hm
        xsep hm
    ·
      rename_i hz _
      have hpos : 0 < b1.c := by
        rcases Nat.eq_zero_or_pos b1.c with h | h
        · exact absurd hz (by rw [h]; decide)
        · exact h
      have hsp8 : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have hbelow : memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) =
          memRegion (s.regs.rsp.toBitVec - 72#64) 64 ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat) := by
        rw [area_split (r := s.regs.rsp.toBitVec - 8#64) 64 (by rw [hsub8]; lia), hsp8]
      rw [hbelow]
      xcallHe hbw with ({ c1 with num := c1.num + 1 } : NumSt) (frame := Fw)
      case hd => decide
      case hmem =>
        simp only [bwClearC, NumCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 from rfl, hsp8, ← numW_next]
        xent
      case hal => xnormt; exact hal0
      case hdf => rfl
      case hargs => exact ⟨hnok1.len, hng⟩
      case hacc => exact ⟨haccS, hwT⟩
      case hstk =>
        simp only [Reg64s.get64]
        show StackAt 64 (s.regs.rsp.toBitVec - 8#64)
        rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 4160 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact (harea.below (n := 4160) (by lia)).guard (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨ha, h14', h15', hdf', -⟩ := hends
        exact Runs.done (Or.inl (Or.inr ⟨⟨ha ▸ GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', Kept.intro⟩, Whnf.end_any hm' (by xent)⟩))
      case hret =>
        intro s2 _
        simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
        obtain ⟨-, -, -, -, -, -, -, htn⟩ := hφ
        xrun hk
        xcut (.run2 c1.cleared (qPut ws n 0#64) b1)
        · exact ⟨⟨hsp, by rfl, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩, hok1, NumOK.cleared hnok1.wk htn, fresh_cleared hnok1 htn, hkq', hpos, hcs1, hdone1⟩
        · simp only [GMem, BlkCore, KWalkCells, QArea, Aside]
          rw [hsplit, hbelow]
          rw [h14, h15, show ({ c1 with num := c1.num + 1 } : NumSt).cleared = c1.cleared from rfl] at hm
          xsep hm

  case hback =>
    intro s2 b2 c2 g1 g14 g15 gdf hl
    obtain ⟨hF2, hn2, -⟩ := hl
    change s2.regs.r14 = s.regs.r14 at g14
    have hsp2 : s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [g1]
    have hr' : RdOK (s2.regs.r14.toBitVec + 3920#64) 8 := by rw [g14]; exact hr3920
    simp only [GoMem, BlkCore, KWalkCells, NumCells, QArea]
    rw [← g14]
    xstep 2
    ·
      xcut (.full c2 (qPut ws n 0#64) b2.F)
      · exact ⟨hsp2.trans hsp, gdf, g14.trans h14, g15.trans h15, hal8, hroom, harea, hargs, hacc, hF2.1, hn2, hkq'⟩
      · simp only [GMem, BlkCore, KWalkCells, NumCells, QArea, Aside]
        rw [hsp2, hsplit, ← h14, ← h15, ← g14]
        xsep hm

/-! ## The second call: `leaf_mark` crosses off what `base` has -/

set_option maxHeartbeats 2000000 in
theorem r_run2 {k : Nat} (hk : XInfixAt code k)
    {kl : Nat} (hleaf : XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode kl) (hmk : ∀ N, ConLecheX86.F2.Prove.Walk.Whole.MeetsW (leafMarkC N) LeafWay 0 (Kraken.Labels.label! "leaf_mark"))
    (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (c : NumSt) (ws : List (BitVec 64)) (b : Blk) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.run2 c ws b) := by
  xenter hk
  obtain ⟨hcom, hblk, hdoor, hfresh, hkq, hpos, hcs0, hdn0⟩ := hpre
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
  obtain ⟨hwf0, hvfab, hvbase, -, holim, hml, hwb, hstamp⟩ := id hargs
  obtain ⟨haccB, haccS, haccN, -⟩ := id hacc
  rw [← h14] at haccS haccN
  rw [← h15] at haccB
  obtain ⟨-, -, -, -, hbase32⟩ := live_facts2 hwf0 (Option.isSome_iff_exists.1 hvbase).choose_spec
  have hdecF := Mdl.decodeE_isSome_of_live hwf0.wf hvfab
  have hdecB := Mdl.decodeE_isSome_of_live hwf0.wf hvbase
  have hc1024 := hblk.2.1
  have hw3920 : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := haccS.sub 3920 8 (by decide)
  have hr3920 : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr hw3920
  have hnz : s.regs.rsp.toBitVec - 8#64 ≠ 0#64 := by
    intro h; have h1 := congrArg BitVec.toNat h
    rw [hsub8] at h1; simp only [BitVec.toNat_ofNat] at h1; lia
  simp only [GMem, KWalkCells, BlkCore, Aside]
  rw [← h14]
  xrun hk
  refine wpS_doorMark hleaf (F := FrameG ra t s.regs.rsp.toBitVec ∗ QArea s.regs.r14.toBitVec x.wbase ws ∗ (((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ R)) (by xtgt)
    (hmk (t.regs.rsi.toBitVec.toNat + 1))
    (⟨x.st, x.img, x.lim, c, x.lo, [], true, b, t.regs.rsi.toBitVec.toNat, 0#64, []⟩ : GoArgs)
    ?hmem ?hargs ?hacc ?hcell (by lia) hdf ?hstk ?hret ?hback ?hend
  case hmem =>
    simp only [GoMem, KWalkCells, BlkCore, X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    rw [h14, h15, hsplit]
    xent
  case hargs =>
    refine ⟨Whnf.zext32 hbx hbase32, Nat.lt_succ_self _, ⟨hwf0, hdecB, hblk, hdoor, (hfresh fun _ _ _ => True).pos, hfresh.seen _ _,
      (by show x.lo.toNat + 48 ≤ x.lim.toNat; lia)⟩, (by show x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia), rfl, ?_, hpos⟩
    show (BitVec.ofNat 64 b.c).toNat = b.c
    rw [BitVec.toNat_ofNat]; lia
  case hacc =>
    simp only [X86WP.Mech.callEntry, Reg64s.get64, Reg64s.set64]
    refine ⟨by xacc, haccS, haccN, by xacc, ?_⟩
    show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
    rw [show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 4160 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact harea.below (by lia)
  case hcell => exact hw3920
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
    intro s1 b2 c2 hgp2 hr8
    obtain ⟨hok2, hgrow2, hdone2, hnok2, hsame2, -, -⟩ := hgp2
    dsimp only at hok2 hgrow2 hdone2 hnok2 hsame2
    simp only [GoMem, BlkCore, KWalkCells]
    xstep 2
    ·
      exact absurd (by assumption) hnz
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
    xcut (.out c2 ws b2.F (decide (∀ l ∈ Lf x.st t.regs.rdi.toBitVec.toNat, l ∈ Lf x.st t.regs.rsi.toBitVec.toNat)))
    · refine ⟨⟨hsp, by rfl, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩, hok2.1, hnok2, hkq, ?_,
        leafGuardS_eq hwf0.wf hdecF hdecB⟩
      rw [← hbeq]
      exact setb_val _
    · simp only [GMem, BlkCore, KWalkCells, Aside]
      rw [hsplit]
      rw [h14, h15] at hm
      xsep hm

  case hback =>
    intro s2 b2 c2 g1 g14 g15 gdf hl
    obtain ⟨hF2, hn2, -⟩ := hl
    change s2.regs.r14 = s.regs.r14 at g14
    have hsp2 : s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [g1]
    have hr' : RdOK (s2.regs.r14.toBitVec + 3920#64) 8 := by rw [g14]; exact hr3920
    simp only [GoMem, BlkCore, KWalkCells, NumCells, QArea]
    rw [← g14]
    xstep 2
    ·
      xcut (.full c2 ws b2.F)
      · exact ⟨hsp2.trans hsp, gdf, g14.trans h14, g15.trans h15, hal8, hroom, harea, hargs, hacc, hF2.1, hn2, hkq⟩
      · simp only [GMem, BlkCore, KWalkCells, NumCells, QArea, Aside]
        rw [hsp2, hsplit, ← h14, ← h15, ← g14]
        xsep hm

/-! ## The epilogue -/

set_option maxHeartbeats 2000000 in
theorem r_out {k : Nat} (hk : XInfixAt code k) (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (v : Bool) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.out c ws F v) := by
  xenter hk
  obtain ⟨hcom, hF, hdoor, hkq, hrax, hans⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h13, h14, h15, hbx, hal8, hroom, harea, hargs, hacc⟩ := id hcom
  obtain ⟨-, -, -, -, -, hml, -, hstamp⟩ := id hargs
  have hrl := t.regs.rsp.toBitVec.isLt
  have hsbn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 4152 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hwlo := harea.2.2
  have hlole := harea.1
  have hwlo' := harea.2.1
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.2.1
  have hr4 : RdOK (s.regs.rsp.toBitVec + 4104#64) 4 := by
    have g := (harea.guard (slack := 4152) (by lia)).1.sub 4104 4 (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 4152 = s.regs.rsp.toBitVec from hsp.symm] at g
  simp only [GMem, BlkCore, KWalkCells, FrameG]
  xstep 1
  refine wpS_slotRd (Fr := ?Fs) hr4 ?hFs (fun w => ?_)
  case hFs => xent
  refine ConLecheX86.F2.Prove.Walk.Wn.wpS_entsBack (c := c) (F := ?Fb) (S := s.regs.r14.toBitVec) rfl hS4 ?hFb ?_
  case hFb => rw [h14]; xent
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨?_, ?_, ⟨rfl, rfl, rfl, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
  · show s.regs.rsp.toBitVec + 4160#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact hdf
  ·
    replace hm : m ⊨ GMem x R ra t true (ConLecheX86.F2.Prove.Walk.Wn.setEnts c w) ws ⟨F, 0⟩ s.regs.rsp.toBitVec := by
      simp only [GMem, BlkCore, KWalkCells, FrameG]
      rw [h14] at hm
      xsep hm
    replace hm := Satisfies.mono (gmem_give hF (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by lia)) hm
    refine X86WP.Heap.sysv_ret_mem (by decide) (SepProp.Satisfies.mono ?_ hm)
    rw [memRegion_zero, emp_sepConj]
    refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)
    have hgp : GuardPost x t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat s.regs.rax.toBitVec v (ConLecheX86.F2.Prove.Walk.Wn.setEnts c w) x.gen ws :=
      ⟨hans, hrax, ConLecheX86.F2.Prove.Walk.Wn.setEnts_ok hdoor w, hkq.len.trans hml, hkq.stamps hstamp⟩
    exact Entails.sepExists_right (⟨v, ConLecheX86.F2.Prove.Walk.Wn.setEnts c w, x.gen, ws⟩ : Bool × NumSt × BitVec 32 × List (BitVec 64)) (SepProp.pure_intro hgp)

set_option maxHeartbeats 4000000 in
theorem r_full {k : Nat} (hk : XInfixAt code k) (older : ConLecheX86.F2.Prove.F7.IotaB.LeafB.leafGuardNC.Meets 0 (Kraken.Labels.label! "leaf_guard_b")) (x : GuardArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) :
    (cuts x R ra t).Region (leafGuardNC.Outcome 0 x R ra t) (.full c ws F) := by
  xenter hk
  obtain ⟨hsp, hdf, h14, h15, hal8, hroom, harea, hargs, hacc, hF, hn, hkq⟩ := hpre
  obtain ⟨hwf0, hvfab, hvbase, -, holim, hml, hwb, hstamp⟩ := id hargs
  obtain ⟨haccB, haccS, haccN, haccW, haccA⟩ := id hacc
  obtain ⟨-, -, -, -, hfab32⟩ := live_facts2 hwf0 (Option.isSome_iff_exists.1 hvfab).choose_spec
  obtain ⟨-, -, -, -, hbase32⟩ := live_facts2 hwf0 (Option.isSome_iff_exists.1 hvbase).choose_spec
  change t.regs.rdi.toBitVec.toNat < 2 ^ 32 at hfab32
  change t.regs.rsi.toBitVec.toNat < 2 ^ 32 at hbase32
  have hrl := t.regs.rsp.toBitVec.isLt
  have hsbn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 4152 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hwlo := harea.2.2
  have hlole := harea.1
  have hwlo' := harea.2.1
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 4152#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact haccS
  have hgr := (harea.guard (slack := 4152) (by lia)).1
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 4152 = s.regs.rsp.toBitVec from hsp.symm] at hgr
  have hr4 : RdOK (s.regs.rsp.toBitVec + 4104#64) 4 := hgr.sub 4104 4 (by decide)
  have hdi : (⟨BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)⟩ : UInt64) = t.regs.rdi :=
    UInt64.toBitVec_inj.mp (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia)
  have hsi : (⟨BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rsi.toBitVec)⟩ : UInt64) = t.regs.rsi :=
    UInt64.toBitVec_inj.mp (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; lia)
  have hspt : (⟨s.regs.rsp.toBitVec + 4152#64⟩ : UInt64) = t.regs.rsp := UInt64.toBitVec_inj.mp ht.symm
  simp only [GMem, BlkCore, KWalkCells, FrameG]
  xstep 1
  refine wpS_slotRd (Fr := ?Fs) hr4 ?hFs (fun w => ?_)
  case hFs => xent
  refine ConLecheX86.F2.Prove.Walk.Wn.wpS_entsBack (c := c) (F := ?Fb) (S := s.regs.r14.toBitVec) rfl hS4 ?hFb ?_
  case hFb => rw [h14]; xent
  dsimp only
  refine ConLecheX86.F2.Prove.Walk.Wn.wpS_markDown (c := ConLecheX86.F2.Prove.Walk.Wn.setEnts c (BitVec.setWidth 32 (BitVec.setWidth 64 w))) (F := ?Fm) (S := s.regs.r14.toBitVec) rfl hS4 ?hFm (fun f => ?_)
  case hFm => xent
  xrun hk
  refine exit_runs (fun m hm => ?_)
  generalize hc' : ConLecheX86.F2.Prove.Walk.Wn.setMark (ConLecheX86.F2.Prove.Walk.Wn.setEnts c _) _ = c' at hm
  have hn' : NumOK c' := by rw [← hc']; exact ConLecheX86.F2.Prove.Walk.Wn.setMark_ok (ConLecheX86.F2.Prove.Walk.Wn.setEnts_ok hn _) _
  replace hm : m ⊨ GMem x R ra t true c' ws ⟨F, 0⟩ s.regs.rsp.toBitVec := by
    simp only [GMem, BlkCore, KWalkCells, FrameG]
    rw [h14] at hm
    xsep hm
  replace hm := Satisfies.mono (gmem_give hF ht (by lia) (by lia)) hm
  refine ConLecheX86.F2.Prove.Walk.jmp_tail older (C := leafGuardNC) (x := x) (R := R) (ra := ra) (t := t)
    (y := (⟨x.st, x.img, x.lim, x.gen, x.wbase, ws, x.lo⟩ : ConLecheX86.F2.Prove.F7.IotaB.LeafB.GuardArgs))
    (F := NumCells t.regs.r14.toBitVec c' ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8)
    ?hsp ?hsv ?hkp ?hdf ?hal (by decide) ?hm ?hargs ?hacc ?hstk ?hpost (fun _ _ => trivial) ?hends (fun _ hst => Or.inl hst)
  case hsp => exact hspt
  case hsv => exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
  case hkp => exact Kept.intro
  case hdf => exact hdf
  case hal => show (s.regs.rsp.toBitVec + 4152#64).toNat % 16 = 8; rw [← ht]; exact hal8
  case hm =>
    show m ⊨ ((s.regs.rsp.toBitVec + 4152#64) ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 4152#64 - BitVec.ofNat 64 0) 0 ∗
      (ConLecheX86.F2.Prove.F7.IotaB.LeafB.GuardMem ⟨x.st, x.img, x.lim, x.gen, x.wbase, ws, x.lo⟩ s.regs.r15.toBitVec s.regs.r14.toBitVec (s.regs.rsp.toBitVec + 4152#64) x.gen ws ∗ _)
    rw [← ht, h14, h15, memRegion_zero, emp_sepConj]
    refine Satisfies.mono (sepConj_mono_right (Entails.of_eq ?_)) hm
    unfold GuardMem ConLecheX86.F2.Prove.F7.IotaB.LeafB.GuardMem Aside KWalkCells QArea ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells
    dsimp only
    ac_rfl
  case hargs =>
    show StoreImgOK2 x.st x.img ∧ (x.st.viewE? (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)).toNat).isSome ∧
      (x.st.viewE? (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rsi.toBitVec)).toNat).isSome ∧ ws.length = aWords ∧ StampsLe x.gen ws ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ x.lo.toNat + 32 ≤ x.lim.toNat
    rw [show BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec) = t.regs.rdi.toBitVec from congrArg UInt64.toBitVec hdi,
      show BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rsi.toBitVec) = t.regs.rsi.toBitVec from congrArg UInt64.toBitVec hsi]
    exact ⟨hwf0, hvfab, hvbase, hkq.len.trans hml, hkq.stamps hstamp, hwb, by lia⟩
  case hacc =>
    show RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (s.regs.r14.toBitVec + 56#64) 8 ∧ WrOK (s.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (s.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords) ∧
      StackArea x.lo (s.regs.rsp.toBitVec + 4152#64)
    rw [← ht, h15]
    exact ⟨haccB, RdOK.of_wr (hS4.sub 56 8 (by decide)), hS4.sub 532 4 (by decide), RdOK.of_wr (hS4.sub 928 8 (by decide)), haccW, harea⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec + 4152#64)
    rw [← ht]
    exact harea.guard (by lia)
  case hends => exact fun a u h => h.trans h14 h15 Kept.intro
  case hpost =>
    intro u
    show (∃∗ r : Bool × BitVec 32 × List (BitVec 64), ⌜ConLecheX86.F2.Prove.F7.IotaB.LeafB.GuardPost ⟨x.st, x.img, x.lim, x.gen, x.wbase, ws, x.lo⟩
        (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)).toNat (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rsi.toBitVec)).toNat u.regs.rax.toBitVec r.1 r.2.1 r.2.2⌝ ∗
      ConLecheX86.F2.Prove.F7.IotaB.LeafB.GuardMem ⟨x.st, x.img, x.lim, x.gen, x.wbase, ws, x.lo⟩ s.regs.r15.toBitVec s.regs.r14.toBitVec (s.regs.rsp.toBitVec + 4152#64) r.2.1 r.2.2) ∗ _ ⊢ _
    rw [show BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec) = t.regs.rdi.toBitVec from congrArg UInt64.toBitVec hdi,
      show BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rsi.toBitVec) = t.regs.rsi.toBitVec from congrArg UInt64.toBitVec hsi, ← ht, h14, h15, sepExists_sepConj]
    refine Entails.sepExists_elim fun r => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun hg => ?_
    obtain ⟨p1, p2, p3, p4, -, -⟩ := hg
    refine Entails.sepExists_right (⟨r.1, c', r.2.1, r.2.2⟩ : Bool × NumSt × BitVec 32 × List (BitVec 64)) (entails_trans ?_ (SepProp.pure_intro ⟨p1, p2, hn', p3, p4⟩))
    show _ ⊢ GuardMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec c' r.2.1 r.2.2
    unfold GuardMem ConLecheX86.F2.Prove.F7.IotaB.LeafB.GuardMem Aside KWalkCells QArea ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells
    dsimp only
    exact Entails.of_eq (by ac_rfl)

end ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
