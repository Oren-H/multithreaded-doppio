import ConLecheX86.F2.Prove.F9.Sg.Iface
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclAcc DeclCells DeclImg)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] (A : ArmsIR)

/-! ## The call -/

omit [XHost] in
theorem callEntry_rsp (s : MachineData) (ra : Int64) :
    (callEntry s ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by
  simp [callEntry, Reg64s.set64, Reg64s.get64]

omit [XHost] in
/-- The stack area at a call: its return cell taken off the top. -/
theorem area_call {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - 8#64).toNat - lo.toNat) ∗ memRegion (r - 8#64) 8 :=
  ConLecheX86.Prove.F9.Decl.stack_split (n := 8) h

/-- **A call of a routine in the form `amCR`.** -/
theorem wpS_callA {α β : Type} {sig : ASigR A α β} {m : AArgsR A α → Except Exit (β × DS A.C)} {e : Int64}
    (hc : (amCR A sig m).Meets 0 e) {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (x : AArgsR A α) (Fr : SepProp)
    (hmem : P ⊢ ACellsR A x.S x.B x.d x.σ x.g ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ Fr)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B) (hregs : sig.regs x (callEntry s 0).noMem)
    (hlo : A.LoOK x.g x.lo) (hneed : x.lo.toNat + (sig.need + 8) ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : A.Acc x.S x.B ∧ DeclAcc x.S x.d) (hsa : StackArea x.lo s.regs.rsp.toBitVec)
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ anyHeap ∗ Fr) → E a' s')
    (hret : ∀ (s' : MachineData) (v : β) (σ' : DS A.C) (g' : A.G), m x = .ok (v, σ') →
      sig.res v σ' (afterCall s s').noMem → A.Grows x.σ x.g σ' g' → A.LoOK g' x.lo →
      wpS rest Q E (afterCall s s') (Satisfies (ACellsR A x.S x.B x.d σ' g' ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ Fr))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hr8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsa8 := hsa.below (n := 8) hr8
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at hsa8
  refine wpS_callHe (x := x) (F := Fr) htgt hc (by omega) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · simp only [amCR, MachineData.noMem, callEntry_rsp, Reg64s.get64, BitVec.sub_zero, memRegion_zero]
    refine Entails.trans hmem ?_
    rw [area_call hr8]
    exact Entails.of_eq (by ac_rfl)
  · refine ⟨?_, ?_, hregs, hlo, ?_⟩
    · simp only [MachineData.noMem, callEntry, Reg64s.set64, Reg64s.get64]; exact h14
    · simp only [MachineData.noMem, callEntry, Reg64s.set64, Reg64s.get64]; exact h15
    · show x.lo.toNat + sig.need ≤ (callEntry s 0).regs.rsp.toBitVec.toNat
      rw [callEntry_rsp, hsub]; omega
  · intro s' _
    simp only [amCR, MachineData.noMem, callEntry_rsp, Reg64s.get64, BitVec.sub_zero, memRegion_zero]
    intro mm hm
    have hm' := Satisfies.mono (Entails.of_eq (show _ = (∃∗ v : β, ∃∗ p : DS A.C × A.G,
        ⌜m x = .ok (v, p.1) ∧ sig.res v p.1 (afterCall s s').noMem ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
          (ACellsR A x.S x.B x.d p.1 p.2 ∗
            memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat))) ∗
        (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ Fr) by
      simp only [emp_sepConj]
      exact sepConj_left_comm _ _ _)) hm
    obtain ⟨h, hh, hk⟩ := hm'
    simp only [sepExists_sepConj] at hh
    obtain ⟨v, p, hh⟩ := hh
    dsimp only at hh
    rw [sepConj_assoc, pure_sepConj] at hh
    obtain ⟨⟨h1, h2, h3⟩, hh⟩ := hh
    refine hret s' v p.1 p.2 h1 h2 h3 (A.lo_grows _ _ _ _ _ h3 hlo) mm ⟨h, ?_, hk⟩
    rw [area_call hr8]
    refine (Entails.of_eq ?_) h hh
    ac_rfl
  · intro ra a' s' he hm'
    exact hend ra a' s' he hm'
  · refine ⟨hacc, ?_⟩
    show StackArea x.lo (callEntry s 0).regs.rsp.toBitVec
    rw [callEntry_rsp]; exact hsa8
  · simp only [Reg64s.get64]
    exact hsa8.guard (slack := 0) (by rw [hsub]; omega)

/-- **A call of a routine in the form `amXCR`** (extra cells handed over and back). -/
theorem wpS_callX {α β : Type} {sig : ASigR A α β} {X : α → SepProp} {XAcc : α → Prop}
    {m : AArgsR A α → Except Exit (β × DS A.C)} {e : Int64}
    (hc : (amXCR A sig X XAcc m).Meets 0 e) {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (x : AArgsR A α) (Fr : SepProp)
    (hmem : P ⊢ ACellsR A x.S x.B x.d x.σ x.g ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
      X x.a ∗ Fr)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B) (hregs : sig.regs x (callEntry s 0).noMem)
    (hlo : A.LoOK x.g x.lo) (hneed : x.lo.toNat + (sig.need + 8) ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : A.Acc x.S x.B ∧ DeclAcc x.S x.d) (hx : XAcc x.a) (hsa : StackArea x.lo s.regs.rsp.toBitVec)
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ anyHeap ∗ Fr) → E a' s')
    (hret : ∀ (s' : MachineData) (v : β) (σ' : DS A.C) (g' : A.G), m x = .ok (v, σ') →
      sig.res v σ' (afterCall s s').noMem → A.Grows x.σ x.g σ' g' → A.LoOK g' x.lo →
      wpS rest Q E (afterCall s s') (Satisfies (ACellsR A x.S x.B x.d σ' g' ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ X x.a ∗ Fr))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hr8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsa8 := hsa.below (n := 8) hr8
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at hsa8
  refine wpS_callHe (x := x) (F := Fr) htgt hc (by omega) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · simp only [amXCR, MachineData.noMem, callEntry_rsp, Reg64s.get64, BitVec.sub_zero, memRegion_zero]
    refine Entails.trans hmem ?_
    rw [area_call hr8]
    exact Entails.of_eq (by ac_rfl)
  · refine ⟨?_, ?_, hregs, hlo, ?_⟩
    · simp only [MachineData.noMem, callEntry, Reg64s.set64, Reg64s.get64]; exact h14
    · simp only [MachineData.noMem, callEntry, Reg64s.set64, Reg64s.get64]; exact h15
    · show x.lo.toNat + sig.need ≤ (callEntry s 0).regs.rsp.toBitVec.toNat
      rw [callEntry_rsp, hsub]; omega
  · intro s' _
    simp only [amXCR, MachineData.noMem, callEntry_rsp, Reg64s.get64, BitVec.sub_zero, memRegion_zero]
    intro mm hm
    have hm' := Satisfies.mono (Entails.of_eq (show _ = (∃∗ v : β, ∃∗ p : DS A.C × A.G,
        ⌜m x = .ok (v, p.1) ∧ sig.res v p.1 (afterCall s s').noMem ∧ A.Grows x.σ x.g p.1 p.2⌝ ∗
          ((ACellsR A x.S x.B x.d p.1 p.2 ∗ X x.a) ∗
            memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat))) ∗
        (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ Fr) by
      simp only [emp_sepConj]
      exact sepConj_left_comm _ _ _)) hm
    obtain ⟨h, hh, hk⟩ := hm'
    simp only [sepExists_sepConj] at hh
    obtain ⟨v, p, hh⟩ := hh
    dsimp only at hh
    rw [sepConj_assoc, pure_sepConj] at hh
    obtain ⟨⟨h1, h2, h3⟩, hh⟩ := hh
    refine hret s' v p.1 p.2 h1 h2 h3 (A.lo_grows _ _ _ _ _ h3 hlo) mm ⟨h, ?_, hk⟩
    rw [area_call hr8]
    refine (Entails.of_eq ?_) h hh
    ac_rfl
  · intro ra a' s' he hm'
    exact hend ra a' s' he hm'
  · refine ⟨hacc, hx, ?_⟩
    show StackArea x.lo (callEntry s 0).regs.rsp.toBitVec
    rw [callEntry_rsp]; exact hsa8
  · simp only [Reg64s.get64]
    exact hsa8.guard (slack := 0) (by rw [hsub]; omega)

/-! ## The core's functions on the arms' state -/

omit [XHost] in
/-- An accepted run of a core function: the function's own run, only the core changed. -/
theorem liftC_ok {C : CoreI} {α : Type} {m : WM C.CS α} {σ σ' : DS C} {v : α} (h : liftC C m σ = .ok (v, σ')) :
    m σ.core = .ok (v, σ'.core) ∧ σ' = { σ with core := σ'.core } := by
  unfold liftC at h
  cases hm : m σ.core with
  | error e => rw [hm] at h; cases h
  | ok p =>
    obtain ⟨a, c⟩ := p
    rw [hm] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

omit [XHost] in
/-- A run of a core function, lifted. -/
theorem liftC_of {C : CoreI} {α : Type} {m : WM C.CS α} {σ : DS C} {v : α} {c : C.CS}
    (h : m σ.core = .ok (v, c)) : liftC C m σ = .ok (v, { σ with core := c }) := by
  unfold liftC; rw [h]

variable {A}

/-- After a call that changed only the core the layout presents the same view. -/
theorem core_fv (hFL : DmCertCheck.FvLiftR A) {σ σ' : DS A.C} {g g' : A.G} (hs : σ' = { σ with core := σ'.core })
    (hg : A.Grows σ g σ' g') : A.fv σ' g' = A.fv σ g := by
  have h := hFL σ g σ'.core g' (hs ▸ hg)
  rw [← hs] at h; exact h

/-! ## The gates' data in a grown layout -/

/-- The literal flags are the same in a grown layout with the same view. -/
theorem FlOK.grows (hGE : DivModPin.GrowsExt A) {σ σ' : DS A.C} {g g' : A.G} {V : EnvV} {fl : LitFl}
    (hg : A.Grows σ g σ' g') (h : FlOK (stOR A σ) V fl) : FlOK (stOR A σ') V fl := by
  obtain ⟨env, he, hf⟩ := h
  exact ⟨env, EnvV.decode_ext (hGE _ _ _ _ hg) he, hf⟩

theorem SbRegs.grows {σ σ' : DS A.C} {g g' : A.G} (hg : A.Grows σ g σ' g') {s : Sb} {r1 r2 : BitVec 64}
    (h : SbRegs A σ s r1 r2) : SbRegs A σ' s r1 r2 := by
  cases s with
  | none => exact h
  | some cv => exact ⟨h.1, h.2.1, h.2.2.1, LiveNR.grows A hg h.2.2.2.1, LiveER.grows A hg h.2.2.2.2⟩

theorem TaskOK.grows {σ σ' : DS A.C} {g g' : A.G} (hg : A.Grows σ g σ' g') {k : Task} (h : TaskOK A σ k) :
    TaskOK A σ' k := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, fun u hu => ⟨(h2 u hu).1, LiveER.grows A hg (h2 u hu).2⟩, h3, h4, h5⟩
  cases hs : k.s with
  | none => trivial
  | some cv =>
    rw [hs] at h1
    exact ⟨h1.1, LiveNR.grows A hg h1.2.1, LiveER.grows A hg h1.2.2⟩

end

end ConLecheX86.F2.Prove.F9.Sg
