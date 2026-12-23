import ConLecheX86.Prove.F9.ArmsIface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F9.Arms

/-! ## The model side -/

theorem liftC_ok {C : CoreI} {α : Type} {m : WM C.CS α} {σ σ' : DS C} {a : α}
    (h : liftC C m σ = .ok (a, σ')) : m σ.core = .ok (a, σ'.core) ∧ σ' = { σ with core := σ'.core } := by
  unfold liftC at h
  split at h
  · rename_i a' c' he
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨he, rfl⟩
  · exact absurd h (by simp)

theorem pureChk_ok {σ : Type} {o : Option Bool} {s s' : σ} {b : Bool} (h : pureChk o s = .ok (b, s')) :
    o = some b ∧ s' = s := by
  unfold pureChk at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · exact absurd h (by simp)

/-! ## The stack area -/

/-- The stack area `[lo, r)` split at `r - n`: the part below, and the `n` bytes below `r`. -/
theorem stack_split (lo r : BitVec 64) (n : Nat) (h : lo.toNat + n ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - BitVec.ofNat 64 n).toNat - lo.toNat) ∗ memRegion (r - BitVec.ofNat 64 n) n := by
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : lo + BitVec.ofNat 64 ((r - BitVec.ofNat 64 n).toNat - lo.toNat) = r - BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [e1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hk : r.toNat - lo.toNat = ((r - BitVec.ofNat 64 n).toNat - lo.toNat) + n := by rw [e1]; omega
  rw [hk, memRegion_split _ _ _ (by omega), e2]

/-- Two 8-byte cells below `r` as one 16-byte region. -/
theorem region16 (r : BitVec 64) :
    memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  congr 2; bv_omega

/-! ## Opening a callee's post -/

theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

/-- `sat_open2` under a WP judgement: the stepping goes on with the two ghost values and their fact. -/
theorem wpS_open2 [XHost] {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

/-! ## The ends of an `amC` contract -/

variable [XHost] (A : ArmsI)

/-- **A return** of a function in `amC` form: the model's answer, the cells of the new state and the stack area as at
the entry, the frame `R`. -/
theorem amC_ret {α β : Type} {sig : ASig A α β} {m : AArgs A α → Except Exit (β × DS A.C)} {x : AArgs A α}
    {R : SepProp} {ra : Int64} {t st : MachineData} {v : β} {σ' : DS A.C} {g' : A.G}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : m x = .ok (v, σ')) (hres : sig.res v σ' st.noMem) (hg : A.Grows x.σ x.g σ' g')
    (hmem : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((ACells A x.S x.B x.d σ' g' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (amC A sig m).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono ?_ hmem
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj]
  refine sepConj_mono_left ?_
  simp only [amC]
  refine entails_trans ?_ (sepExists_intro v)
  refine entails_trans ?_ (sepExists_intro (σ', g'))
  exact pure_intro ⟨hm, hres, hg⟩

/-- **A give-up** of a function in `amC` form, at one of the three exits, reached with `r14 r15`, DF and `Kept` of
the entry. -/
theorem amC_giveup {α β : Type} {sig : ASig A α β} {m : AArgs A α → Except Exit (β × DS A.C)} {x : AArgs A α}
    {R : SepProp} {ra a : Int64} {t st : MachineData} {P : SepProp} (ha : GiveUp a)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hk : Kept t st)
    (hmem : st.dmem ⊨ P ∗ R) :
    (amC A sig m).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hk⟩, Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hmem⟩

end ConLecheX86.Prove.F9.Arms
