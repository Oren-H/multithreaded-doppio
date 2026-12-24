import ConLecheX86.F2.Prove.F9.CrOut
import ConLecheX86.F2.Prove.F9.CrBCuts
import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.Prove.F9.LpOut
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.F9.Cr.B
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

/-- The entry's area and fuel keep what the post asks. -/
theorem aokf_init {ans : Handle → Option Bool} {x : CArgs} (hl : x.aws.length = aWords)
    (hm : MemoOK (CrP ans) crKind x.gen x.aws) (hs : StampsLe x.gen x.aws) : AOKf ans x x.aws x.f :=
  ⟨⟨hl, hm, hs, fun k _ _ => LiveFrom.refl k x.gen x.aws⟩, Nat.le_refl _⟩

variable [XHost]

omit [XHost] in
theorem post_intro {ans : Handle → Option Bool} {x : CArgs} {aws : List (BitVec 64)} {f : Nat} {r : BitVec 64}
    (hok : AOKf ans x aws f) : CrCells x aws f r ⊢ ∃∗ aws' : List (BitVec 64), ∃∗ f' : Nat,
      ⌜AOK ans x aws' ∧ f' ≤ x.f⌝ ∗ CrCells x aws' f' r :=
  X86WP.Heap.Entails.sepExists_right aws (X86WP.Heap.Entails.sepExists_right f (SepProp.pure_intro hok))

/-- **A return with nothing pushed.** -/
theorem cr_ret0 {ans : Handle → Option Bool} {x : CArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {aws : List (BitVec 64)} {f : Nat} {b : Bool}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : AOKf ans x aws f)
    (hans : ans x.h = some b) (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      (CrCells x aws f t.regs.rsp.toBitVec ∗ R)) :
    (crGoX ans).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hans, hres⟩⟩
  apply sysv_ret_mem (by lia)
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left (post_intro hok)))

theorem cr_ret1 {ans : Handle → Option Bool} {x : CArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {aws : List (BitVec 64)} {f : Nat} {b : Bool} (hlo : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : AOKf ans x aws f)
    (hans : ans x.h = some b) (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ Mem1 x R ra t aws f) :
    (crGoX ans).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine cr_ret0 (aws := aws) (f := f) hrsp hdf hsaved hkept hok hans hres (SepProp.Satisfies.mono ?_ hm)
  simp only [Mem1, CrCells]
  have hm1 := frame1_merge hlo t.regs.rbp.toBitVec
  rw [memRegion_zero]
  refine SepProp.entails_trans (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ emp ∗
        ((StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗
          ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
          ((x.S + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* aws)) ∗
          (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
            memRegion x.lo ((t.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R)) (by xent) ?_
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
    (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left hm1)))) ?_
  xent

/-- **A give-up** (`cl_exhausted`), with `r14`, `r15` as at the call. -/
theorem cr_exh {ans : Handle → Option Bool} {x : CArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {P : SepProp} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ P ∗ R) :
    (crGoX ans).Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, rfl⟩,
    SepProp.Satisfies.mono (SepProp.sepConj_mono_left (X86WP.Heap.SepProp.entails_anyHeap _)) hm⟩

/-- `cr_exh` with the memory as the region's assertion has it (`A ∗ (B ∗ R)`). -/
theorem cr_exh2 {ans : Handle → Option Bool} {x : CArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    {A B : SepProp} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (B ∗ R)) :
    (crGoX ans).Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  cr_exh (P := A ∗ B) h14 h15 hdf hkept (by rw [SepProp.sepConj_assoc]; exact hm)

/-! ## The tag tests and the base test -/

end ConLecheX86.F2.Prove.F9.Cr.B
