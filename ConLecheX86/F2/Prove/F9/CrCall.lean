import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.Prove.F9.LpCall
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.Prove.F9.Lp (callEntry_rsp')

theorem AOK.trans {ans : Handle → Option Bool} {x : CArgs} {aws aws' : List (BitVec 64)} (hok : AOK ans x aws)
    (hl : aws'.length = aWords) (hm : MemoOK (CrP ans) crKind x.gen aws') (hs : StampsLe x.gen aws')
    (hlive : ∀ k, k < 16 → k ≠ crKind → LiveFrom k x.gen aws x.gen aws') : AOK ans x aws' :=
  ⟨hl, hm, hs, fun k hk hne => (hok.2.2.2 k hk hne).trans (hlive k hk hne)⟩

theorem AOKf.trans {ans : Handle → Option Bool} {x : CArgs} {aws aws' : List (BitVec 64)} {f f' : Nat}
    (hok : AOKf ans x aws f) (hl : aws'.length = aWords) (hm : MemoOK (CrP ans) crKind x.gen aws')
    (hs : StampsLe x.gen aws') (hlive : ∀ k, k < 16 → k ≠ crKind → LiveFrom k x.gen aws x.gen aws')
    (hf : f' ≤ f) : AOKf ans x aws' f' :=
  ⟨AOK.trans hok.1 hl hm hs hlive, Nat.le_trans hf hok.2⟩

/-- The stack area up to `r` is the return slot below `r` and the area below it. -/
theorem split_ret {lo r : BitVec 64} (hlo : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hrl := r.isLt
  have hsub : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 8) hlo, hsub]

variable [XHost]

/-- **The call rule of `cr_go`'s recursive calls.** -/
theorem wpS_callCr {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {fa : Int64}
    {ans : Handle → Option Bool} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr fa.toBitVec)
    (hc : (crGoBelowX ans n).Meets 0 fa) (y : CArgs) (aws : List (BitVec 64)) (fu : Nat)
    (hmem : P ⊢ CrCells y aws fu s.regs.rsp.toBitVec ∗ F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hbx : s.regs.rbx.toBitVec = y.A + 5242880#64) (h12 : s.regs.r12.toBitVec = baseW y.e)
    (hdi : s.regs.rdi.toBitVec.toNat = y.h)
    (hok : StoreImgOK2 y.st y.img) (hrep : ConLecheX86.F2.Prove.Env.EnvRep y.st y.V y.img y.e) (hv : ∃ v, y.st.node? y.h = some (.e v))
    (hhs : HNames y.st y.V y.lr y.hs) (hspec : CrSpec y.st y.V (litN y.st y.V y.hs) (litS y.st y.V y.hs) ans)
    (hal : aws.length = aWords) (hmo : MemoOK (CrP ans) crKind y.gen aws)
    (hst : StampsLe y.gen aws) (hlo : y.lo.toNat + 64 ≤ y.lim.toNat) (hA : y.A.toNat + 8 * aWords ≤ 2 ^ 64)
    (hf : fu < 2 ^ 64) (hn : y.h < n)
    (hsa : StoreAcc2 y.B y.S y.img) (hea : EnvAcc y.e) (hrH : RdOK (y.S + 8192#64) (4 * y.hs.length))
    (hrL : RdOK (y.S + 56#64) 8) (hwG : WrOK (y.S + 532#64) 4) (hwA : WrOK y.A (8 * aWords))
    (hneed : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (b : Bool) (aws' : List (BitVec 64)) (f' : Nat),
      ans y.h = some b → (afterCall s s').regs.rax.toBitVec = (if b then 1#64 else 0#64) →
      aws'.length = aWords → MemoOK (CrP ans) crKind y.gen aws' → StampsLe y.gen aws' →
      (∀ k, k < 16 → k ≠ crKind → LiveFrom k y.gen aws y.gen aws') → f' ≤ fu →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (CrCells y aws' f' s.regs.rsp.toBitVec ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      (ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem ∧ a' = Kraken.Labels.label! "cl_exhausted") →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := callEntry_rsp' s 0
  have hsplit := split_ret (lo := y.lo) (r := s.regs.rsp.toBitVec) hneed
  let y' : CArgs := { y with aws := aws, f := fu }
  refine wpS_callR' htgt hc (x := y') (F := F) (D := 8) (by omega) (by decide) ?_ hal16 hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (CrCells y' aws fu (callEntry s 0).noMem.regs.rsp.toBitVec ∗ F)
    rw [hsp]
    simp only [CrCells, y']
    rw [hsplit]
    xent
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, hok, hrep, hv, hhs, hspec, hal, hmo, hst, hlo, hA, hf⟩, hn⟩
    · show (callEntry s 0).regs.r14.toBitVec = y.S
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14
    · show (callEntry s 0).regs.r15.toBitVec = y.B
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15
    · show (callEntry s 0).regs.rbx.toBitVec = y.A + 5242880#64
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbx
    · show (callEntry s 0).regs.r12.toBitVec = baseW y.e
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h12
    · show (callEntry s 0).regs.rdi.toBitVec.toNat = y.h
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hdi
  · intro s' hres mm hmm
    obtain ⟨b, hb, hrax⟩ := hres
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [crGoBelowX, crGoX, crGoC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨aws', hh1⟩ := hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨f', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hl', hm', hs', hlive'⟩, hf'⟩, hh1⟩ := hh1
    refine hret s' b aws' f' hb (by simpa [afterCall] using hrax) hl' hm' hs' hlive' hf' mm ⟨hh, ?_, hh2⟩
    rw [hsp] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [CrCells, y', Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hsa, hea, hrH, hrL, hwG, hwA, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    exact StackArea.guard (slack := 0) harea (by omega)

/-- **The call rule of `cr_go_set`** (from `cr_go__m3` and `cr_go__k1`): `cr_go`'s, with the callee's node not
answered by the base test (`hnb`). -/
theorem wpS_callCrSet {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {fa : Int64}
    {ans : Handle → Option Bool} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr fa.toBitVec)
    (hc : (crGoSetBelowX ans n).Meets 0 fa) (y : CArgs) (aws : List (BitVec 64)) (fu : Nat)
    (hmem : P ⊢ CrCells y aws fu s.regs.rsp.toBitVec ∗ F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hbx : s.regs.rbx.toBitVec = y.A + 5242880#64) (h12 : s.regs.r12.toBitVec = baseW y.e)
    (hdi : s.regs.rdi.toBitVec.toNat = y.h)
    (hok : StoreImgOK2 y.st y.img) (hrep : ConLecheX86.F2.Prove.Env.EnvRep y.st y.V y.img y.e) (hv : ∃ v, y.st.node? y.h = some (.e v))
    (hhs : HNames y.st y.V y.lr y.hs) (hspec : CrSpec y.st y.V (litN y.st y.V y.hs) (litS y.st y.V y.hs) ans)
    (hal : aws.length = aWords) (hmo : MemoOK (CrP ans) crKind y.gen aws)
    (hst : StampsLe y.gen aws) (hlo : y.lo.toNat + 64 ≤ y.lim.toNat) (hA : y.A.toNat + 8 * aWords ≤ 2 ^ 64)
    (hf : fu < 2 ^ 64) (hnb : NotBase y) (hn : y.h < n)
    (hsa : StoreAcc2 y.B y.S y.img) (hea : EnvAcc y.e) (hrH : RdOK (y.S + 8192#64) (4 * y.hs.length))
    (hrL : RdOK (y.S + 56#64) 8) (hwG : WrOK (y.S + 532#64) 4) (hwA : WrOK y.A (8 * aWords))
    (hneed : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (b : Bool) (aws' : List (BitVec 64)) (f' : Nat),
      ans y.h = some b → (afterCall s s').regs.rax.toBitVec = (if b then 1#64 else 0#64) →
      aws'.length = aWords → MemoOK (CrP ans) crKind y.gen aws' → StampsLe y.gen aws' →
      (∀ k, k < 16 → k ≠ crKind → LiveFrom k y.gen aws y.gen aws') → f' ≤ fu →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (CrCells y aws' f' s.regs.rsp.toBitVec ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      (ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem ∧ a' = Kraken.Labels.label! "cl_exhausted") →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := callEntry_rsp' s 0
  have hsplit := split_ret (lo := y.lo) (r := s.regs.rsp.toBitVec) hneed
  let y' : CArgs := { y with aws := aws, f := fu }
  refine wpS_callR' htgt hc (x := y') (F := F) (D := 8) (by omega) (by decide) ?_ hal16 hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (CrCells y' aws fu (callEntry s 0).noMem.regs.rsp.toBitVec ∗ F)
    rw [hsp]
    simp only [CrCells, y']
    rw [hsplit]
    xent
  · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, hok, hrep, hv, hhs, hspec, hal, hmo, hst, hlo, hA, hf⟩, hnb⟩, hn⟩
    · show (callEntry s 0).regs.r14.toBitVec = y.S
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14
    · show (callEntry s 0).regs.r15.toBitVec = y.B
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15
    · show (callEntry s 0).regs.rbx.toBitVec = y.A + 5242880#64
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbx
    · show (callEntry s 0).regs.r12.toBitVec = baseW y.e
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h12
    · show (callEntry s 0).regs.rdi.toBitVec.toNat = y.h
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hdi
  · intro s' hres mm hmm
    obtain ⟨b, hb, hrax⟩ := hres
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [crGoSetBelowX, crGoX, crGoC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨aws', hh1⟩ := hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨f', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hl', hm', hs', hlive'⟩, hf'⟩, hh1⟩ := hh1
    refine hret s' b aws' f' hb (by simpa [afterCall] using hrax) hl' hm' hs' hlive' hf' mm ⟨hh, ?_, hh2⟩
    rw [hsp] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [CrCells, y', Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hsa, hea, hrH, hrL, hwG, hwA, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    exact StackArea.guard (slack := 0) harea (by omega)

/-- **The call rule of `cr_find`** (from `cr_go`'s `proj` arm): the caller's memory holds `cr_find`'s cells
(`FindCells y fu rsp`, the ghost `y` with the name handle) and a frame `F`. -/
theorem wpS_callFind {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {fa : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr fa.toBitVec)
    (hc : crFindX.Meets 0 fa) (y : CArgs) (fu : Nat)
    (hmem : P ⊢ FindCells y fu s.regs.rsp.toBitVec ∗ F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B) (h12 : s.regs.r12.toBitVec = baseW y.e)
    (hdi : s.regs.rdi.toBitVec.toNat = y.h)
    (hok : StoreImgOK2 y.st y.img) (hrep : ConLecheX86.F2.Prove.Env.EnvRep y.st y.V y.img y.e) (hv : ∃ v, y.st.node? y.h = some (.n v))
    (hf : fu < 2 ^ 64) (hsa : StoreAcc2 y.B y.S y.img) (hea : EnvAcc y.e)
    (hneed : y.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (f' : Nat),
      (afterCall s s').regs.rax.toBitVec = (if findB y.st y.V y.h then 1#64 else 0#64) → f' ≤ fu →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (FindCells y f' s.regs.rsp.toBitVec ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      (ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem ∧ a' = Kraken.Labels.label! "cl_exhausted") →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := callEntry_rsp' s 0
  have hsplit := split_ret (lo := y.lo) (r := s.regs.rsp.toBitVec) (by omega)
  have hrl := s.regs.rsp.toBitVec.isLt
  let y' : CArgs := { y with f := fu }
  refine wpS_callR' htgt hc (x := y') (F := F) (D := 8) (by omega) (by decide) ?_ hal16 hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (FindCells y' fu (callEntry s 0).noMem.regs.rsp.toBitVec ∗ F)
    rw [hsp]
    simp only [FindCells, y']
    rw [hsplit]
    xent
  · refine ⟨?_, ?_, ?_, ?_, hok, hrep, hv, hf, ?_⟩
    · show (callEntry s 0).regs.r14.toBitVec = y.S
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14
    · show (callEntry s 0).regs.r15.toBitVec = y.B
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15
    · show (callEntry s 0).regs.r12.toBitVec = baseW y.e
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h12
    · show (callEntry s 0).regs.rdi.toBitVec.toNat = y.h
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hdi
    · show y.lo.toNat + 16 ≤ (callEntry s 0).noMem.regs.rsp.toBitVec.toNat
      rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [crFindX, crFindC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨f', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hf', hh1⟩ := hh1
    refine hret s' f' (by simpa [crFindX, crFindC, afterCall] using hres) hf' mm ⟨hh, ?_, hh2⟩
    rw [hsp] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [FindCells, y', Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hsa, hea, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    exact StackArea.guard (slack := 0) harea (by omega)

end ConLecheX86.F2.Prove.F9.Cr
