import ConLecheX86.Prove.F11.TierKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11

variable (T : TierI)

section Forms

variable [XHost]

/-- **`ibWC` whose post keeps the environment's image.** -/
def ibKWC {α β : Type} (sig : ISig α β) (wpre : α → SepProp) (m : α → EnvV → RM β)
    (wargs : IArgs T α → Prop) : Contract (IArgs T α) :=
  { ibWC T sig wpre m wargs with
    post := fun a t s => ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64,
      ⌜(m a.a a.fe a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep T.V (sig.view a.a a.fe v) x' σ' ∧ IGeom T a.x x' ∧
        KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ a.rt.toNat ≤ rt'.toNat ∧
        IbRoomOK a.rb rt' a.rl) ∧ x'.env = a.x.env⌝ ∗
      (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ sig.xcells a.a ∗
        sig.out a.a v s a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) }

/-- A give-up of an `ibKWC` function. -/
theorem ibKWC.out_end {α β : Type} {sig : ISig α β} {wpre : α → SepProp} {m : α → EnvV → RM β}
    {w : IArgs T α → Prop} {a : IArgs T α} {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibKWC T sig wpre m w).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-- A callee's give-up is the `ibKWC` function's. -/
theorem ibKWC.out_end_of {α β : Type} {sig : ISig α β} {wpre : α → SepProp} {m : α → EnvV → RM β}
    {w : IArgs T α → Prop} {a : IArgs T α} {F : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibKWC T sig wpre m w).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hk, hm⟩

/-- The return of an `ibKWC` function, reservation 0 (`ibC.out_ret` with the kept image). -/
theorem ibKWC.out_ret {α β : Type} {sig : ISig α β} {wpre : α → SepProp} {m : α → EnvV → RM β}
    {w : IArgs T α → Prop} {a : IArgs T α} {F : SepProp} {ra : Int64} {t st : MachineData}
    (v : β) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : m a.a a.fe a.σ = .ok (v, σ') ∧ sig.res v σ' st.noMem ∧ KRep T.V (sig.view a.a a.fe v) x' σ' ∧
      IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ a.rt.toNat ≤ rt'.toNat ∧
      IbRoomOK a.rb rt' a.rl)
    (henv : x'.env = a.x.env)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ sig.xcells a.a ∗
        sig.out a.a v st.noMem a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) :
    (ibKWC T sig wpre m w).Outcome 0 a F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
    (Entails.sepExists_right φ' (Entails.sepExists_right rt' (SepProp.pure_intro ⟨hres, henv⟩)))))

/-- **A function that meets `ibKWC` meets `ibWC`** with the same written cells: the same pre, arguments and access
facts; the post drops `x'.env = a.x.env`. -/
theorem ibKWC.toWC {α β : Type} {sig : ISig α β} {wpre : α → SepProp} {m : α → EnvV → RM β}
    {wargs : IArgs T α → Prop} {d : Nat} {f : Int64} (h : (ibKWC T sig wpre m wargs).Meets d f) :
    (ibWC T sig wpre m wargs).Meets d f := by
  refine Contract.Meets.refine h ?_
  intro y t _ R hargs hacc _
  refine ⟨y, emp, ?_, hargs, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact fun _ h => h
  · intro s
    rw [sepConj_emp]
    refine sepExists_elim fun v => Entails.sepExists_right v ?_
    refine sepExists_elim fun σ' => Entails.sepExists_right σ' ?_
    refine sepExists_elim fun x' => Entails.sepExists_right x' ?_
    refine sepExists_elim fun φ' => Entails.sepExists_right φ' ?_
    refine sepExists_elim fun rt' => Entails.sepExists_right rt' ?_
    intro mm hmm
    rw [pure_sepConj] at hmm ⊢
    exact ⟨hmm.1.1, hmm.2⟩

end Forms

end ConLecheX86.Prove.F11
