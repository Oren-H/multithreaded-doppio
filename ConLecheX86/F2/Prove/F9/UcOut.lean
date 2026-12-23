import ConLecheX86.F2.Prove.F9.UcCuts
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Uc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

/-- The entry's area keeps what the post asks. -/
theorem aok_init {ans : Handle → Option Bool} {x : UArgs} (hl : x.aws.length = aWords)
    (hm : MemoOK (UcP ans) ucKind x.gen x.aws) (hs : StampsLe x.gen x.aws) : AOK ans x x.aws :=
  ⟨hl, hm, hs, fun k _ _ => LiveFrom.refl k x.gen x.aws⟩

variable [XHost]

omit [XHost] in
theorem post_intro {ans : Handle → Option Bool} {x : UArgs} {aws : List (BitVec 64)} {r : BitVec 64}
    (hok : AOK ans x aws) : UcCells x aws r ⊢ ∃∗ aws' : List (BitVec 64),
      ⌜aws'.length = aWords ∧ MemoOK (UcP ans) ucKind x.gen aws' ∧ StampsLe x.gen aws' ∧
        ∀ k, k < 16 → k ≠ ucKind → LiveFrom k x.gen x.aws x.gen aws'⌝ ∗ UcCells x aws' r :=
  X86WP.Heap.Entails.sepExists_right aws (SepProp.pure_intro hok)

/-- **A return with nothing pushed** (the leaves and the memo hit). -/
theorem uc_ret0 {ans : Handle → Option Bool} {x : UArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {aws : List (BitVec 64)} {b : Bool}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : AOK ans x aws)
    (hans : ans x.h = some b) (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      (UcCells x aws t.regs.rsp.toBitVec ∗ R)) :
    (ucGoC ans).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hans, hres⟩⟩
  apply sysv_ret_mem (by omega)
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left (post_intro hok)))

omit [XHost] in
/-- The one word pushed below `r` and the area below it are the area up to `r`. -/
theorem frame1_merge {lo r : BitVec 64} (hlo : lo.toNat + 8 ≤ r.toNat) (a : BitVec 64) :
    ((r - 8#64) ↦₆₄ a) ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 8) hlo, e8]
  have e0 : r - BitVec.ofNat 64 8 = r - 8#64 := rfl
  rw [e0]
  exact SepProp.sepConj_mono_left (pointsTo64_memRegion (r - 8#64) a)

/-- **A return after the pop** (`uc_go__pop`): the pushed word goes back into the stack area. -/
theorem uc_ret1 {ans : Handle → Option Bool} {x : UArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {aws : List (BitVec 64)} {b : Bool} (hlo : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : AOK ans x aws)
    (hans : ans x.h = some b) (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ Mem1 x R ra t aws) :
    (ucGoC ans).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine uc_ret0 (aws := aws) hrsp hdf hsaved hkept hok hans hres (SepProp.Satisfies.mono ?_ hm)
  simp only [Mem1, UcCells]
  have hm1 := frame1_merge hlo t.regs.rbp.toBitVec
  rw [memRegion_zero]
  refine SepProp.entails_trans (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ emp ∗
        (((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* aws)) ∗
          (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
            memRegion x.lo ((t.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R)) (by xent) ?_
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
    (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _)
      (SepProp.sepConj_mono_left hm1)))) ?_
  xent

/-- **A give-up** (`cl_exhausted`), with `r14`, `r15` as at the call. -/
theorem uc_exh {ans : Handle → Option Bool} {x : UArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {P : SepProp} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ P ∗ R) :
    (ucGoC ans).Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, rfl⟩,
    SepProp.Satisfies.mono (SepProp.sepConj_mono_left (X86WP.Heap.SepProp.entails_anyHeap _)) hm⟩

/-- `uc_exh` with the memory as the region's assertion has it (`A ∗ (B ∗ R)`). -/
theorem uc_exh2 {ans : Handle → Option Bool} {x : UArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {A B : SepProp} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (B ∗ R)) :
    (ucGoC ans).Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  uc_exh (P := A ∗ B) h14 h15 hdf hkept (by rw [SepProp.sepConj_assoc]; exact hm)

end ConLecheX86.F2.Prove.F9.Uc
