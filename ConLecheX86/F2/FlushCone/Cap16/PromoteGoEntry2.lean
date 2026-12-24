import ConLecheX86.F2.FlushCone.Cap16.MovedArm
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.F2.Store.Core2
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Tag2

open Kraken.X64

set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.F2.Prove.Cap16.GoEntry
open_if_ns ConLecheX86.Prove.Cap16.GoEntry ConLecheX86.Prove.Cap16 ConLecheX86.Prove

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable

variable [XHost]

omit [XHost] in
theorem len_limit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) : img.us.length = img.limit :=
  hok.arena.len.trans hok.limit.symm

omit [XHost] in
theorem arena_join {B : BitVec 64} {us sus : List (BitVec 32)} {lim : Nat} (h : us.length = lim) :
    ((X86WP.Heap.pointsToWords32 B us) ∗ ConLecheX86.F2.Flush.Promote.ScratchCells2 B lim sus) = (X86WP.Heap.pointsToWords32 B (us ++ sus)) := by
  rw [X86WP.Heap.WordList.words32_append, h]; rfl

theorem rdOK_join {B : BitVec 64} {a b : Nat} (h1 : RdOK B (4 * a))
    (h2 : RdOK (B + BitVec.ofNat 64 (4 * a)) (4 * b)) : RdOK B (4 * (a + b)) := by
  intro j hj
  by_cases hja : j < 4 * a
  · exact h1 j hja
  · have h := h2 (j - 4 * a) (by lia)
    have e : ((B + BitVec.ofNat 64 (4 * a)).toNat + (j - 4 * a)) % 2 ^ 64 = (B.toNat + j) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    rwa [e] at h

theorem joinAcc {B S : BitVec 64} {st : Store} {img : StoreImg2} {sus : List (BitVec 32)}
    (hok : StoreImgOK2 st img) (hsa : StoreAcc2 B S img) (hsc : ScratchAcc B img.limit sus) :
    RdOK B (4 * (img.us ++ sus).length) := by
  rw [List.length_append]
  refine rdOK_join hsa.2.1 ?_
  unfold ScratchAcc at hsc
  rw [len_limit hok]
  exact RdOK.of_wr hsc

/-- `StoreCells2` but its arena units. -/
def StoreRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

omit [XHost] in
theorem storeCells_rest (B S : BitVec 64) (img : StoreImg2) :
    StoreCells2 B S img = ((X86WP.Heap.pointsToWords32 B img.us) ∗ StoreRest S img) := rfl

omit [XHost] in
theorem cells_join {V : Tables2} (x : GoArgs V) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img)
    (r : BitVec 64) (h : img.us.length = x.img.limit) :
    x.cells B S img vi r = ((X86WP.Heap.pointsToWords32 B (img.us ++ x.sus)) ∗ (StoreRest S img ∗ (V.cells S vi ∗
      ((S + BitVec.ofNat 64 O_SCR_BASE) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
      LitCell S x.lr ∗ ConLecheX86.Prove.F7.LimitCell S x.lim ∗ memRegion x.lo (r.toNat - x.lo.toNat)))) := by
  unfold GoArgs.cells
  rw [← arena_join h, storeCells_rest]
  ac_rfl

/-- **The guard taken is an outcome**: `jb cl_exhausted` leaves the function at `GiveUpAt`, which is `goC`'s
`ends`. -/
theorem go_exh {V : Tables2} {n : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {m : DataMem} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false)
    (hkept : Kept t s) (hm : m ⊨ anyHeap ∗ R) :
    (goBelow V n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

omit [XHost] in
theorem tag_eq32 {u : BitVec 32} {c d : Nat} (ht : u.toNat % 256 = c) (hd : d < 2 ^ 32)
    (h : u &&& 255#32 = BitVec.ofNat 32 d) : c = d := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
    show (255#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h1
  lia

omit [XHost] in
theorem tag_bv32 {u : BitVec 32} {c : Nat} (ht : u.toNat % 256 = c) :
    u &&& 255#32 = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
    show (255#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  lia

omit [XHost] in
theorem tag_ne32 {u : BitVec 32} {c d : Nat} (ht : u.toNat % 256 = c)
    (h : (u &&& 255#32 == BitVec.ofNat 32 d) = false) : c ≠ d := by
  intro e
  rw [beq_eq_false_iff_ne, ne_eq] at h
  exact h (by rw [tag_bv32 ht, e])

omit [XHost] in
/-- **Every node has one of the 21 tags the chain names**, so its last `jmp cl_exhausted` is unreachable. -/
theorem tag_cases (v : Node) : tagOf v = 1 ∨ tagOf v = 2 ∨ tagOf v = 3 ∨ tagOf v = 4 ∨ tagOf v = 5 ∨
    tagOf v = 6 ∨ tagOf v = 7 ∨ tagOf v = 8 ∨ tagOf v = 9 ∨ tagOf v = 10 ∨ tagOf v = 11 ∨
    tagOf v = 16 ∨ tagOf v = 17 ∨ tagOf v = 18 ∨ tagOf v = 19 ∨ tagOf v = 20 ∨ tagOf v = 21 ∨
    tagOf v = 24 ∨ tagOf v = 25 ∨ tagOf v = 26 ∨ tagOf v = 28 := by
  cases v with
  | e w => cases w <;> simp [tagOf]
  | l w => cases w <;> simp [tagOf]
  | ls us => simp [tagOf]
  | n w => cases w <;> simp [tagOf]
  | s x => simp [tagOf]
  | bs x => simp [tagOf]

/-- **The registers in the body from the registers at the entry**, for a state `s'` that the stepping tactic
built from `s` by the one `pushq %rbx` (the `e` equations are `rfl` at every arm head). -/
theorem bodyRegs_of {V : Tables2} {n : Nat} {x : GoArgs V} {t s s' : MachineData}
    (hsp : s.regs.rsp = t.regs.rsp) (hbp : s.regs.rbp = t.regs.rbp) (h12 : s.regs.r12 = t.regs.r12)
    (h13 : s.regs.r13 = t.regs.r13) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hdf : s.df = false) (hkept : Kept t s) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hargs : (goBelow V n).args x t) (hacc : (goBelow V n).acc x t) (hrR : RdOK s.regs.rsp.toBitVec 8)
    (hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat)
    (e1 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64) (e2 : s'.regs.rbp = s.regs.rbp)
    (e3 : s'.regs.r12 = s.regs.r12) (e4 : s'.regs.r13 = s.regs.r13) (e5 : s'.regs.r14 = s.regs.r14)
    (e6 : s'.regs.r15 = s.regs.r15) (e7 : s'.df = s.df) (e8 : Kept s s') :
    BodyRegs V n x t s' :=
  ⟨by rw [e1, hsp], by rw [e2, hbp], by rw [e3, h12], by rw [e4, h13], by rw [e5, h14], by rw [e6, h15],
    by rw [e7, hdf], kept_trans hkept e8, by rw [← hsp]; exact hal, hargs, hacc,
    by rw [← hsp]; exact hrR, by rw [← hsp]; exact hg⟩

/-- **The region of `miss`**: behind the guard and a probe that found nothing, `pushq %rbx`, the node's tag byte and
the 21-way chain reach the arm of the tag. The node is read in the joined arena (the makers' units and the scratch
tier's), with `StoreAcc2`'s span joined to `ScratchAcc`'s (`joinAcc`). -/
theorem r_miss (V : Tables2) (n nw : Nat) (L : LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V n nw L x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hpre, hlimT, hnmv⟩ := hpre
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, harea, hsca⟩ := id hacc
  obtain ⟨⟨hio, hvok, hwf, hsb, hlit, hsok, hsag, hlimsb, hdi32, hsbdi, hditop, hnode, hfit, hpads, hma0⟩, hdin⟩ :=
    id hargs
  have hslack : x.lo.toNat + 331776 ≤ x.lim.toNat := hfit.1
  rw [← hrdi] at hdi32 hsbdi hditop hnode hdin hnmv
  rw [← hsp] at harea
  rw [← h14, ← h15] at hsa
  rw [← h15] at hsca
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hRS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hsa.1
  have hll : x.img.us.length = x.img.limit := len_limit hio
  have hRB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := joinAcc hio hsa hsca
  have hcap : (x.img.us ++ x.sus).length = x.src.cap := Moved.joined_len hsok hma0
  have hix : s.regs.rdi.toBitVec.toNat < (x.img.us ++ x.sus).length := by
    rw [hcap]; exact Nat.lt_of_lt_of_le hditop hsok.1.top_le
  obtain ⟨v, hv⟩ : ∃ v, x.src.node? s.regs.rdi.toBitVec.toNat = some v :=
    Option.isSome_iff_exists.mp hnode
  have hwh : Moved.Whole x.img.limit x.old x.sus s.regs.rdi.toBitVec.toNat v := hma0.whole hv hsbdi hnmv
  have htag : ((x.img.us ++ x.sus).getD s.regs.rdi.toBitVec.toNat 0).toNat % 256 = tagOf v :=
    (hwh.fields hll hsok hv (Nat.le_trans hlimsb hsbdi)).1
  simp only [EntMem, goBelow, goC]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
  rw [← h14, ← h15, ← hsp]
  ·
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hlimT
    have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
    have hat : StackAt 8 s.regs.rsp.toBitVec := harea.guard h8
    have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    rw [memRegion_split_below (n := 8) h8]
    xrun hk
    ·
      rename_i hT
      xcut (GoCut.arm 5)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 6)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 7)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 4)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 3)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 1)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 2)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 8)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 11)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 9)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 3 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 10)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 16)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 17)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 18)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 19)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 20)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 21)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 24)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 25)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 26)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      rename_i hT
      xcut (GoCut.arm 28)
      · exact ⟨bodyRegs_of hsp hbp h12 h13 h14 h15 hdf hkept hal hargs hacc hrR hg rfl rfl rfl rfl rfl
          rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by rw [hrdi], v, by rw [← hrdi]; exact hv,
          tag_eq32 htag (by decide) hT, by rw [← hrdi]; exact hwh⟩
      · simp only [BodyMem]
        rw [cells_join x _ _ _ _ _ hll]
        simp only [StoreRest, ConLecheX86.Prove.F7.LimitCell, LitCell, O_SCR_BASE]
        xnormt
        rw [← h14, ← h15, ← hsp, ← hbx, hs8]
        exact Satisfies.mono (by xentU) hm
      · show nw + 2 < nw + 4
        lia
    ·
      exfalso
      have e1 : tagOf v ≠ 1 := tag_ne32 htag (by assumption)
      have e2 : tagOf v ≠ 2 := tag_ne32 htag (by assumption)
      have e3 : tagOf v ≠ 3 := tag_ne32 htag (by assumption)
      have e4 : tagOf v ≠ 4 := tag_ne32 htag (by assumption)
      have e5 : tagOf v ≠ 5 := tag_ne32 htag (by assumption)
      have e6 : tagOf v ≠ 6 := tag_ne32 htag (by assumption)
      have e7 : tagOf v ≠ 7 := tag_ne32 htag (by assumption)
      have e8 : tagOf v ≠ 8 := tag_ne32 htag (by assumption)
      have e9 : tagOf v ≠ 9 := tag_ne32 htag (by assumption)
      have e10 : tagOf v ≠ 10 := tag_ne32 htag (by assumption)
      have e11 : tagOf v ≠ 11 := tag_ne32 htag (by assumption)
      have e16 : tagOf v ≠ 16 := tag_ne32 htag (by assumption)
      have e17 : tagOf v ≠ 17 := tag_ne32 htag (by assumption)
      have e18 : tagOf v ≠ 18 := tag_ne32 htag (by assumption)
      have e19 : tagOf v ≠ 19 := tag_ne32 htag (by assumption)
      have e20 : tagOf v ≠ 20 := tag_ne32 htag (by assumption)
      have e21 : tagOf v ≠ 21 := tag_ne32 htag (by assumption)
      have e24 : tagOf v ≠ 24 := tag_ne32 htag (by assumption)
      have e25 : tagOf v ≠ 25 := tag_ne32 htag (by assumption)
      have e26 : tagOf v ≠ 26 := tag_ne32 htag (by assumption)
      have e28 : tagOf v ≠ 28 := tag_ne32 htag (by assumption)
      rcases tag_cases v with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> lia
    ·
      refine hat.2.within ?_
      show ((s.regs.rsp.toBitVec - 8#64) - (s.regs.rsp.toBitVec - 8#64)).toNat + 8 ≤ 8 + 8
      rw [BitVec.sub_self]
      decide

end ConLecheX86.F2.Prove.Cap16.GoEntry
