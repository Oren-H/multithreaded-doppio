import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.Lvl.LCall
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import X86WP.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC (cSlack callEntry_rsp' callEntry_r14' callEntry_r15' rsp_split8)

namespace ConLecheX86.F2.Prove.Lvl.LvlC

variable [XHost]

/-- The caller's assertion at a call: the level cells at `B`, `S`, the stack area from `lo` up to `r`, a frame. -/
def LAt (V : Tables2) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img) (lim lo r : BitVec 64) (F : SepProp) :
    SepProp :=
  LCells V B S img vi lim ∗ memRegion lo (r.toNat - lo.toNat) ∗ F

/-- **THE CALL RULE OF THE LEVEL FORM**. -/
theorem wpS_callL {V : Tables2} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {need : Nat} {ok : LArgs V → MachineData → Prop} {α : Type} {run : MachineData → RM α}
    {res : MachineData → RState → RState → α → MachineData → Prop}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (lvC V need ok run res).Meets 0 f) (y : LArgs V)
    (hmem : P ⊢ LAt V s.regs.r15.toBitVec s.regs.r14.toBitVec y.img y.vi y.lim y.lo s.regs.rsp.toBitVec F)
    (hok : StoreImgOK2 y.σ.store y.img) (hv : V.ok y.σ.store y.img y.vi) (hl : LsRel y.σ y.img.us)
    (hlo : y.lo.toNat + cSlack ≤ y.lim.toNat) (hneed : y.lo.toNat + need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hargs : ok y (callEntry s 0).noMem)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec y.img) (hvacc : V.acc s.regs.r14.toBitVec y.vi)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (σ' : RState) (img' : StoreImg2) (vi' : V.Img) (v : α),
      run (callEntry s 0).noMem y.σ = .ok (v, σ') → res (callEntry s 0).noMem y.σ σ' v (afterCall s s').noMem →
      LPost V s.regs.r14.toBitVec y.σ σ' y.img img' vi' →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (LAt V s.regs.r15.toBitVec s.regs.r14.toBitVec img' vi' y.lim y.lo s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := callEntry_rsp' s 0
  have h14 := callEntry_r14' s 0
  have h15 := callEntry_r15' s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit := rsp_split8 (lo := y.lo) (r := s.regs.rsp.toBitVec) (by omega)
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((LCells V (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec y.img y.vi y.lim ∗
        memRegion y.lo ((callEntry s 0).noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ F)
    simp only [LAt]
    rw [hsplit, hsp, h14, h15]
    xent
  · refine ⟨hok, hv, hl, hlo, ?_, hargs⟩
    rw [hsp, hsub]; omega
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [lvC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨σ', img', vi', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨v, hm, hres, hpost⟩, hh1⟩ := hh1
    rw [h14] at hpost
    refine hret s' σ' img' vi' v hm hres hpost mm ⟨hh, ?_, hh2⟩
    rw [hsp, h14, h15] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [LAt, Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · show StoreAcc2 (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec y.img ∧
      V.acc (callEntry s 0).noMem.regs.r14.toBitVec y.vi ∧ StackArea y.lo (callEntry s 0).noMem.regs.rsp.toBitVec
    rw [h14, h15, hsp]; exact ⟨hacc, hvacc, harea⟩
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

theorem wpS_callMk {V : Tables2} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {need : Store → StoreImg2 → MachineData → Prop} {model : Store → MachineData → Option (Handle × Store)}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (mkVC2 V need model [2]).Meets 0 f) (y : MkArgs2 V) (lim lo : BitVec 64)
    (hmem : P ⊢ LAt V s.regs.r15.toBitVec s.regs.r14.toBitVec y.img y.vi lim lo s.regs.rsp.toBitVec F)
    (hok : StoreImgOK2 y.st y.img) (hv : V.ok y.st y.img y.vi) (hneed : need y.st y.img (callEntry s 0).noMem)
    (hlo8 : lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec y.img) (hvacc : V.acc s.regs.r14.toBitVec y.vi)
    (harea : StackArea lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img),
      model y.st (callEntry s 0).noMem = some ((afterCall s s').regs.rax.toBitVec.toNat, st') →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 y.img img' →
      Fresh02 y.img img' (afterCall s s').regs.rax.toBitVec.toNat 2 →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (LAt V s.regs.r15.toBitVec s.regs.r14.toBitVec img' vi' lim lo s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗
        memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) ∗ F)) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := callEntry_rsp' s 0
  have h14 := callEntry_r14' s 0
  have h15 := callEntry_r15' s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsplit := rsp_split8 (lo := lo) (r := s.regs.rsp.toBitVec) hlo8
  refine wpS_callR' htgt hc (x := y)
    (F := ((s.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗ memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) ∗ F)
    (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((StoreCells2 (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec y.img ∗
        V.cells (callEntry s 0).noMem.regs.r14.toBitVec y.vi ∗ emp) ∗ _)
    simp only [LAt, LCells]
    rw [hsplit, h14, h15]
    xent
  · exact ⟨hok, hv, hneed⟩
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [mkVC2, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨st', img', vi', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hok', hv', ha', hg', hf', -⟩, hh1⟩ := hh1
    rw [h14] at ha'
    refine hret s' st' img' vi' hm hok' hv' ha' hg' (hf' 2 (by simp)) mm ⟨hh, ?_, hh2⟩
    rw [h14, h15] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [LAt, LCells, Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    obtain ⟨ha, -, h14', h15', hdf', hk'⟩ := hg
    exact hend ra a' s' ⟨by rw [ha]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14', h15', hdf', hk'⟩ hm'
  · show StoreAcc2 (callEntry s 0).noMem.regs.r15.toBitVec (callEntry s 0).noMem.regs.r14.toBitVec y.img ∧
      V.acc (callEntry s 0).noMem.regs.r14.toBitVec y.vi ∧ True
    rw [h14, h15]; exact ⟨hacc, hvacc, trivial⟩
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end ConLecheX86.F2.Prove.Lvl.LvlC
