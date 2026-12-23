import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.Hand.Prove.F7.KTailNext

variable [XHost] (V : KView)

/-- **A tail jump from a cut of a function in the knot form.** The caller `rmC V sig m n` was entered at `t` with the
ghost `a`; at the jump state `s` (the entry's `rsp`, callee-saved registers, DF; return cell `ra` on top) the
reduction state is `σ` with image `xi` and fuel `φ`, reached from the entry's (`hG`, `hX`, `hφ`, `hXpk`); the callee
meets `rmC V sig' m' n'` at `f`, its ghost is `KArgs.next V a xi σ φ b`, and its model run from `σ` is the caller's
from the entry (`hm`). Neither has argument buffers and both answer through the same return registers. Then the
jump reaches every `T` that the caller's outcomes reach. -/
theorem tail_exit_next {α α' β : Type} {sig : ConLecheX86.Prove.F7.KSig α β}
    {sig' : ConLecheX86.Prove.F7.KSig α' β}
    {m : α → EnvV → Bool → RM β} {m' : α' → EnvV → Bool → RM β} {n n' : Nat} {f : Int64}
    (hc : (rmC V sig' m' n').Meets 0 f) (a : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (b : α')
    {R : SepProp} {ra : Int64} {t s : MachineData} {M : DataMem → Prop} {T : MachineState → Prop}
    (hT : ∀ st, (rmC V sig m n).Outcome 0 a R ra t st → T st)
    (hM : ∀ mm, M mm → mm ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((KCells V a.S a.B xi ∗ ConLecheX86.Prove.F7.KnotWords a.S a.lim φ a.e ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
    (hrsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hdf : s.df = false) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hargs : (rmC V sig' m' n').args (KArgs.next V a xi σ φ b) s.noMem)
    (hacc : (rmC V sig' m' n').acc (KArgs.next V a xi σ φ b) s.noMem)
    (hm : m a.a a.fe a.e a.σ = m' b a.fe a.e σ)
    (hG : KGeom V a.x xi) (hX : a.σ.store.Ext σ.store) (hφ : φ ≤ a.φ)
    (hXpk : KPadsKept a.σ.store σ.store a.x.img xi.img)
    (hx0 : sig'.xcells b = emp) (hx1 : sig.xcells a.a = emp) (hres : sig'.res = sig.res) :
    ExitS (fun a s' => Runs a s' T) f s M := by
  intro mm hmm
  have hmem := hM mm hmm
  show Eventually (step1C Host.exe) T ⟨{ s with dmem := mm }, f⟩
  refine Contract.Meets.use hc (x := KArgs.next V a xi σ φ b) (R := R) (ra := ra) (t := { s with dmem := mm }) ?_
    hargs hacc ?_ ?_
  · refine ⟨hal, hdf, ?_⟩
    have h2 := sat_split_retCell hmem
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m2 h => ?_) h2
    refine sat_split_region (n := 0) (by decide) ?_
    rw [memRegion_zero, emp_sepConj]
    show m2 ⊨ (KCells V a.S a.B xi ∗ ConLecheX86.Prove.F7.KnotWords a.S a.lim φ a.e ∗ sig'.xcells b ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R
    rw [hx0, emp_sepConj]
    exact h
  · have harea := hacc.2.2
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)
  · intro st ho
    refine Eventually.done _ (hT st ?_)
    have hpost : (rmC V sig' m' n').post (KArgs.next V a xi σ φ b) ({ s with dmem := mm } : MachineData).noMem
        st.data.noMem ⊢ (rmC V sig m n).post a t.noMem st.data.noMem := by
      simp only [rmC]
      rw [hx0, hx1, hres, hrsp]
      refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' =>
        Entails.sepExists_elim fun φ' => Entails.pure_left fun hp => ?_
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
      exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
        (Entails.sepExists_right φ' (Entails.pure_right ⟨hm.trans h1, h2, h3, hG.trans h4, hX.trans h5,
          Nat.le_trans h6 hφ, KPadsKept.trans hX h5 hXpk h7⟩ (fun _ h => h)))))
    rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem'⟩, hk, -⟩ | ⟨he, hany⟩
    · refine Or.inl ⟨hpc, ⟨?_, h2, ?_, ?_⟩, Kept.intro, trivial⟩
      · rw [h1]; show s.regs.rsp.toBitVec + 8#64 = _; rw [hrsp]; rfl
      · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h3
        obtain ⟨c12, c22, c23, c24, c25, c26⟩ := hsaved
        exact ⟨b1.trans c12, b2.trans c22, b3.trans c23, b4.trans c24, b5.trans c25, b6.trans c26⟩
      · have e : ({ s with dmem := mm } : MachineData).regs.rsp.toBitVec = t.regs.rsp.toBitVec := by
          show s.regs.rsp.toBitVec = _; rw [hrsp]
        rw [← e]
        exact Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
            (fun _ hm2 => Satisfies.mono (sepConj_mono_left hpost) hm2) h) hmem'
    · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans he hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 Kept.intro, hany⟩

end ConLecheX86.Hand.Prove.F7.KTailNext
