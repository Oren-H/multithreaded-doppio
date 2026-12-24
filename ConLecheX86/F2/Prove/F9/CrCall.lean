import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.Prove.F9.LpCall
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW wpS_callW wpS_callDoor leafCode)

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.Prove.F9.Lp (callEntry_rsp')

theorem AOK.trans {ans : Handle → Option Bool} {x : GArgs} {nst nst' : NumSt} (hok : AOK ans x nst) (hm : MOK ans nst')
    (hn : SameNum nst nst') : AOK ans x nst' :=
  ⟨hm, hok.2.trans hn⟩

theorem AOKf.trans {ans : Handle → Option Bool} {x : GArgs} {nst nst' : NumSt} {f f' : Nat}
    (hok : AOKf ans x nst f) (hm : MOK ans nst') (hn : SameNum nst nst') (hf : f' ≤ f) : AOKf ans x nst' f' :=
  ⟨AOK.trans hok.1 hm hn, Nat.le_trans hf hok.2⟩

variable [XHost]

def WholeAt (ans : Handle → Option Bool) (s : MachineData) (y : GArgs) (F : SepProp) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "wk_own_full" ∧ st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧ st.data.df = false ∧
    (st.data.dmem ⊨ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (WholeC ans y (s.regs.rsp.toBitVec - 8#64) ∗ F))

/-- **The call rule of `cr_go`'s recursive calls.** -/
theorem wpS_callCr {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {fa : Int64}
    {ans : Handle → Option Bool} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr fa.toBitVec)
    (hc : MeetsW (crGoBelowX ans n) (FullC ans) 0 fa) (y : GArgs) (nst : NumSt) (fu : Nat)
    (hmem : P ⊢ CrCells y nst fu s.regs.rsp.toBitVec ∗ F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (h12 : s.regs.r12.toBitVec = baseW y.e)
    (hdi : s.regs.rdi.toBitVec.toNat = y.h)
    (hok : StoreImgOK2 y.st y.img) (hrep : ConLecheX86.F2.Prove.Env.EnvRep y.st y.V y.img y.e) (hv : ∃ v, y.st.node? y.h = some (.e v))
    (hhs : HNames y.st y.V y.lr y.hs) (hspec : CrSpec y.st y.V (litN y.st y.V y.hs) (litS y.st y.V y.hs) ans)
    (hmo : MOK ans nst) (hlo : y.lo.toNat + 64 ≤ y.lim.toNat)
    (hf : fu < 2 ^ 64) (hn : y.h < n)
    (hsa : StoreAcc2 y.B y.S y.img) (hea : EnvAcc y.e) (hrH : RdOK (y.S + 8192#64) (4 * y.hs.length))
    (hrL : RdOK (y.S + 56#64) 8) (hwN : NumAcc y.S)
    (hneed : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (b : Bool) (nst' : NumSt) (f' : Nat),
      ans y.h = some b → (afterCall s s').regs.rax.toBitVec = (if b then 1#64 else 0#64) →
      MOK ans nst' → SameNum nst nst' → f' ≤ fu →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (CrCells y nst' f' s.regs.rsp.toBitVec ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      (ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem ∧ a' = Kraken.Labels.label! "cl_exhausted") →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s')
    (hway : ∀ st : MachineState, WholeAt ans s { y with nst := nst, f := fu } F st → E st.pc st.data) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := callEntry_rsp' s 0
  have hsplit := split_ret (lo := y.lo) (r := s.regs.rsp.toBitVec) hneed
  let y' : GArgs := { y with nst := nst, f := fu }
  refine wpS_callW htgt hc (x := y') (F := F) (D := 8) (by lia) (by decide) ?_ hal16 hdf ?_ ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (CrCells y' nst fu (callEntry s 0).noMem.regs.rsp.toBitVec ∗ F)
    rw [hsp]
    simp only [CrCells, y']
    rw [hsplit]
    xent
  · refine ⟨⟨?_, ?_, ?_, ?_, hok, hrep, hv, hhs, hspec, hmo, hlo, hf⟩, hn⟩
    · show (callEntry s 0).regs.r14.toBitVec = y.S
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14
    · show (callEntry s 0).regs.r15.toBitVec = y.B
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15
    · show (callEntry s 0).regs.r12.toBitVec = baseW y.e
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h12
    · show (callEntry s 0).regs.rdi.toBitVec.toNat = y.h
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hdi
  · intro s' hres mm hmm
    obtain ⟨b, hb, hrax⟩ := hres
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [crGoBelowX, crGoX, crGoC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨nst', hh1⟩ := hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨f', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hm', hn'⟩, hf'⟩, hh1⟩ := hh1
    refine hret s' b nst' f' hb (by simpa [afterCall] using hrax) hm' hn' hf' mm ⟨hh, ?_, hh2⟩
    rw [hsp] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [CrCells, y', Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · intro m ra st h
    refine hway st ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    have hm := h.2.2.2.2.2
    rw [callEntry_rsp' { s with dmem := m } ra] at hm
    have e : memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 8) (8 - 8 - 0) = emp := memRegion_zero _
    rw [e, emp_sepConj] at hm
    exact Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
  · refine ⟨hsa, hea, hrH, hrL, hwN, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    exact StackArea.guard (slack := 0) harea (by lia)

theorem wpS_callCrDoor {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {fa : Int64}
    {ans : Handle → Option Bool} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr fa.toBitVec)
    (hc : MeetsW (crGoBelowX ans n) (FullC ans) 0 fa) (y : GArgs) (nst : NumSt) (fu : Nat)
    {kl : Nat} (hleaf : X86WP.XInfixAt leafCode kl) (hcell : WrOK (s.regs.r14.toBitVec + 3920#64) 8)
    (hmem : P ⊢ CrCells y nst fu s.regs.rsp.toBitVec ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F))
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (h12 : s.regs.r12.toBitVec = baseW y.e)
    (hdi : s.regs.rdi.toBitVec.toNat = y.h)
    (hok : StoreImgOK2 y.st y.img) (hrep : ConLecheX86.F2.Prove.Env.EnvRep y.st y.V y.img y.e) (hv : ∃ v, y.st.node? y.h = some (.e v))
    (hhs : HNames y.st y.V y.lr y.hs) (hspec : CrSpec y.st y.V (litN y.st y.V y.hs) (litS y.st y.V y.hs) ans)
    (hmo : MOK ans nst) (hlo : y.lo.toNat + 64 ≤ y.lim.toNat)
    (hf : fu < 2 ^ 64) (hn : y.h < n)
    (hsa : StoreAcc2 y.B y.S y.img) (hea : EnvAcc y.e) (hrH : RdOK (y.S + 8192#64) (4 * y.hs.length))
    (hrL : RdOK (y.S + 56#64) 8) (hwN : NumAcc y.S)
    (hneed : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (b : Bool) (nst' : NumSt) (f' : Nat),
      ans y.h = some b → (afterCall s s').regs.rax.toBitVec = (if b then 1#64 else 0#64) →
      MOK ans nst' → SameNum nst nst' → f' ≤ fu →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (CrCells y nst' f' s.regs.rsp.toBitVec ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F))))
    (hback : ∀ (s' : MachineData) (nst' : NumSt) (f' : Nat), s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false →
      MOK ans nst' → SameNum nst nst' → f' ≤ fu → wpS rest Q E s' (SepProp.Satisfies (CrCells y nst' f' s.regs.rsp.toBitVec ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      (ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem ∧ a' = Kraken.Labels.label! "cl_exhausted") →
      (s'.dmem ⊨ SepProp.anyHeap ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F)) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := callEntry_rsp' s 0
  have hsplit := split_ret (lo := y.lo) (r := s.regs.rsp.toBitVec) hneed
  let y' : GArgs := { y with nst := nst, f := fu }
  refine wpS_callDoor htgt hc (x := y') (W := WholeC ans y' (s.regs.rsp.toBitVec - 8#64)) (F := F) (D := 8) (by lia) (by decide) hleaf ?_ hcell ?_ hal16 hdf ?_ ?_ ?_ ?_ ?_ ?_
  · intro R' ra t st ht h
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    have hm := h.2.2.2.2.2
    replace ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by obtain ⟨m, ra2, rfl⟩ := ht; exact callEntry_rsp _ _
    rw [ht] at hm ⊢
    rw [memRegion_zero, emp_sepConj]
    exact hm
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (CrCells y' nst fu (callEntry s 0).noMem.regs.rsp.toBitVec ∗ _)
    rw [hsp]
    simp only [CrCells, y']
    rw [hsplit]
    xent
  · refine ⟨⟨?_, ?_, ?_, ?_, hok, hrep, hv, hhs, hspec, hmo, hlo, hf⟩, hn⟩
    · show (callEntry s 0).regs.r14.toBitVec = y.S
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14
    · show (callEntry s 0).regs.r15.toBitVec = y.B
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15
    · show (callEntry s 0).regs.r12.toBitVec = baseW y.e
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h12
    · show (callEntry s 0).regs.rdi.toBitVec.toNat = y.h
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hdi
  · intro s' hres mm hmm
    obtain ⟨b, hb, hrax⟩ := hres
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [crGoBelowX, crGoX, crGoC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨nst', hh1⟩ := hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨f', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hm', hn'⟩, hf'⟩, hh1⟩ := hh1
    refine hret s' b nst' f' hb (by simpa [afterCall] using hrax) hm' hn' hf' mm ⟨hh, ?_, hh2⟩
    rw [hsp] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [CrCells, y', Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro s' h1 h2 h3 h4 mm hmm
    have ho := SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left (wholeC_open ans y' (s.regs.rsp.toBitVec - 8#64)))) hmm
    obtain ⟨hh, ⟨g1, g2, gd, rfl, gA, g3, g4, gd', rfl, ⟨z, gZ⟩, gF⟩, hma⟩ := ho
    dsimp only at gZ
    rw [pure_sepConj] at gZ
    refine hback s' z.1 z.2 h1 h2 h3 h4 gZ.1.1.1 gZ.1.1.2 gZ.1.2 mm ⟨_, ?_, hma⟩
    refine (show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (CrCells y' z.1 z.2 (s.regs.rsp.toBitVec - 8#64) ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ F)) ⊢ _ from ?_) _
      ⟨g1, _, gd, rfl, gA, g3, g4, gd', rfl, gZ.2, gF⟩
    simp only [CrCells, y']
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hsa, hea, hrH, hrL, hwN, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    exact StackArea.guard (slack := 0) harea (by lia)

/-- **The call rule of `cr_go_set`** (from `cr_go__m3` and `cr_go__k1`): `cr_go`'s, with the callee's node not
answered by the base test (`hnb`). -/
theorem wpS_callCrSet {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {fa : Int64}
    {ans : Handle → Option Bool} {n : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr fa.toBitVec)
    (hc : MeetsW (crGoSetBelowX ans n) (FullC ans) 0 fa) (y : GArgs) (nst : NumSt) (fu : Nat)
    (hmem : P ⊢ CrCells y nst fu s.regs.rsp.toBitVec ∗ F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (h12 : s.regs.r12.toBitVec = baseW y.e)
    (hdi : s.regs.rdi.toBitVec.toNat = y.h)
    (hok : StoreImgOK2 y.st y.img) (hrep : ConLecheX86.F2.Prove.Env.EnvRep y.st y.V y.img y.e) (hv : ∃ v, y.st.node? y.h = some (.e v))
    (hhs : HNames y.st y.V y.lr y.hs) (hspec : CrSpec y.st y.V (litN y.st y.V y.hs) (litS y.st y.V y.hs) ans)
    (hmo : MOK ans nst) (hlo : y.lo.toNat + 64 ≤ y.lim.toNat)
    (hf : fu < 2 ^ 64) (hnb : NotBase y) (hn : y.h < n)
    (hsa : StoreAcc2 y.B y.S y.img) (hea : EnvAcc y.e) (hrH : RdOK (y.S + 8192#64) (4 * y.hs.length))
    (hrL : RdOK (y.S + 56#64) 8) (hwN : NumAcc y.S)
    (hneed : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (b : Bool) (nst' : NumSt) (f' : Nat),
      ans y.h = some b → (afterCall s s').regs.rax.toBitVec = (if b then 1#64 else 0#64) →
      MOK ans nst' → SameNum nst nst' → f' ≤ fu →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (CrCells y nst' f' s.regs.rsp.toBitVec ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      (ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem ∧ a' = Kraken.Labels.label! "cl_exhausted") →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s')
    (hway : ∀ st : MachineState, WholeAt ans s { y with nst := nst, f := fu } F st → E st.pc st.data) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := callEntry_rsp' s 0
  have hsplit := split_ret (lo := y.lo) (r := s.regs.rsp.toBitVec) hneed
  let y' : GArgs := { y with nst := nst, f := fu }
  refine wpS_callW htgt hc (x := y') (F := F) (D := 8) (by lia) (by decide) ?_ hal16 hdf ?_ ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (CrCells y' nst fu (callEntry s 0).noMem.regs.rsp.toBitVec ∗ F)
    rw [hsp]
    simp only [CrCells, y']
    rw [hsplit]
    xent
  · refine ⟨⟨⟨?_, ?_, ?_, ?_, hok, hrep, hv, hhs, hspec, hmo, hlo, hf⟩, hnb⟩, hn⟩
    · show (callEntry s 0).regs.r14.toBitVec = y.S
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14
    · show (callEntry s 0).regs.r15.toBitVec = y.B
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15
    · show (callEntry s 0).regs.r12.toBitVec = baseW y.e
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h12
    · show (callEntry s 0).regs.rdi.toBitVec.toNat = y.h
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hdi
  · intro s' hres mm hmm
    obtain ⟨b, hb, hrax⟩ := hres
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [crGoSetBelowX, crGoX, crGoC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨nst', hh1⟩ := hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨f', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hm', hn'⟩, hf'⟩, hh1⟩ := hh1
    refine hret s' b nst' f' hb (by simpa [afterCall] using hrax) hm' hn' hf' mm ⟨hh, ?_, hh2⟩
    rw [hsp] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [CrCells, y', Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · intro m ra st h
    refine hway st ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    have hm := h.2.2.2.2.2
    rw [callEntry_rsp' { s with dmem := m } ra] at hm
    have e : memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 8) (8 - 8 - 0) = emp := memRegion_zero _
    rw [e, emp_sepConj] at hm
    exact Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
  · refine ⟨hsa, hea, hrH, hrL, hwN, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    exact StackArea.guard (slack := 0) harea (by lia)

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
  have hsplit := split_ret (lo := y.lo) (r := s.regs.rsp.toBitVec) (by lia)
  have hrl := s.regs.rsp.toBitVec.isLt
  let y' : CArgs := { y with f := fu }
  refine wpS_callR' htgt hc (x := y') (F := F) (D := 8) (by lia) (by decide) ?_ hal16 hdf ?_ ?_ ?_ ?_ ?_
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
      rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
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
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    exact StackArea.guard (slack := 0) harea (by lia)

end ConLecheX86.F2.Prove.F9.Cr
